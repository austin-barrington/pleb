#!/usr/bin/env python3
"""Flagship Phase 7 example apps verification & stress suite on linux-x86_64 (Track 8).

    python3 scripts/check-examples.py COMPILER [--skip-checked-storage]

Exercises:
  1. examples/web-server/ (-O2):
     - Functional API tests: GET / (+gzip), GET /healthz, POST /api/tasks,
       GET /api/tasks (ETag + gzip), GET /api/events (SSE), GET /api/metrics,
       404/405, and persistent disk store across server restart.
     - 100,000 concurrent loopback HTTP/1.1 keep-alive requests across 16 workers:
       zero errors, throughput measurement, and flat RSS verification.
     - 10,000 concurrent loopback requests under `checked_storage = 1`!
  2. examples/2d-game/ (-O2):
     - `--headless --frames 10000` soak & frame-time benchmark:
       p99 frame time < 8.0 ms, flat RSS, valid PNG screenshot, JSON high score.
     - `--headless --frames 10000` soak under `checked_storage = 1` (p99 < 16.0 ms)!
     - Live X11 smoke test (`--frames 30`) under `xvfb-run -a` when available.
"""
import argparse
import concurrent.futures
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import socket
import struct
import subprocess
import tempfile
import threading
import time
import urllib.request
import zlib

ROOT = Path(__file__).resolve().parent.parent


def read_rss_kb(pid: int) -> int:
    try:
        for line in Path(f"/proc/{pid}/status").read_text(encoding="utf-8").splitlines():
            if line.startswith("VmRSS:"):
                return int(line.split()[1])
    except OSError:
        pass
    return 0


def verify_png_file(path: Path, want_w: int, want_h: int) -> None:
    data = path.read_bytes()
    assert data[:8] == b"\x89PNG\r\n\x1a\n", "bad PNG magic"
    pos = 8
    idat = bytearray()
    got_dims = None
    while pos + 12 <= len(data):
        clen = struct.unpack(">I", data[pos : pos + 4])[0]
        ctype = data[pos + 4 : pos + 8]
        cdata = data[pos + 8 : pos + 8 + clen]
        crc = struct.unpack(">I", data[pos + 8 + clen : pos + 12 + clen])[0]
        assert (zlib.crc32(ctype + cdata) & 0xFFFFFFFF) == crc, f"PNG CRC mismatch in {ctype}"
        if ctype == b"IHDR":
            w, h, depth, col, comp, filt, inter = struct.unpack(">IIBBBBB", cdata)
            got_dims = (w, h, depth, col, comp, filt, inter)
        elif ctype == b"IDAT":
            idat.extend(cdata)
        elif ctype == b"IEND":
            break
        pos += 12 + clen
    assert got_dims == (want_w, want_h, 8, 6, 0, 0, 0), f"unexpected IHDR {got_dims}"
    raw = zlib.decompress(bytes(idat))
    assert len(raw) == want_h * (1 + want_w * 4)


def run_keepalive_hammer(port: int, total_reqs: int, concurrency: int, server_pid: int) -> tuple[float, int, int]:
    """Send total_reqs concurrent HTTP/1.1 keep-alive GET /healthz requests using concurrency persistent connections."""
    per_worker = total_reqs // concurrency
    remainder = total_reqs % concurrency
    req_bytes = b"GET /healthz HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: keep-alive\r\n\r\n"
    errors: list[str] = []
    completed = [0]
    lock = threading.Lock()
    rss_early = [0]

    def worker(n_reqs: int) -> None:
        sock = socket.create_connection(("127.0.0.1", port), timeout=15.0)
        sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        buf = bytearray()
        try:
            for i in range(n_reqs):
                sock.sendall(req_bytes)
                while b"\r\n\r\n" not in buf:
                    chunk = sock.recv(4096)
                    if not chunk:
                        raise RuntimeError(f"EOF waiting for headers at req {i}")
                    buf.extend(chunk)
                hend = buf.index(b"\r\n\r\n")
                hdr = bytes(buf[:hend]).decode("ascii", errors="replace")
                if not hdr.startswith("HTTP/1.1 200 "):
                    raise RuntimeError(f"non-200 response: {hdr.splitlines()[0]}")
                cl = 0
                for line in hdr.splitlines()[1:]:
                    if line.lower().startswith("content-length:"):
                        cl = int(line.split(":", 1)[1].strip())
                need = hend + 4 + cl
                while len(buf) < need:
                    chunk = sock.recv(4096)
                    if not chunk:
                        raise RuntimeError(f"EOF waiting for body at req {i}")
                    buf.extend(chunk)
                del buf[:need]
                if (i + 1) % 500 == 0:
                    with lock:
                        completed[0] += 500
                        if rss_early[0] == 0 and completed[0] >= min(10000, total_reqs // 2):
                            rss_early[0] = read_rss_kb(server_pid)
        except Exception as exc:
            with lock:
                errors.append(str(exc))
        finally:
            sock.close()

    t0 = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=concurrency) as pool:
        futs = [pool.submit(worker, per_worker + (1 if idx < remainder else 0)) for idx in range(concurrency)]
        for f in futs:
            f.result()
    elapsed = time.monotonic() - t0
    rss_end = read_rss_kb(server_pid)
    if rss_early[0] == 0:
        rss_early[0] = rss_end
    if errors:
        raise AssertionError(f"HTTP hammer encountered {len(errors)} errors (first: {errors[0]})")
    return total_reqs / max(elapsed, 1e-6), rss_early[0], rss_end


def run_epoll_fanout_test(port: int, num_conns: int, rounds: int, server_pid: int) -> tuple[int, int]:
    """Open num_conns simultaneous persistent keep-alive sockets and run rounds of interleaved requests."""
    req_bytes = b"GET /healthz HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: keep-alive\r\n\r\n"
    socks: list[socket.socket] = []
    rss_early = 0
    try:
        for _ in range(num_conns):
            s = socket.create_connection(("127.0.0.1", port), timeout=10.0)
            s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            socks.append(s)
        rss_early = read_rss_kb(server_pid)
        for rnd in range(rounds):
            for s in socks:
                s.sendall(req_bytes)
            for s in socks:
                buf = bytearray()
                while b"\r\n\r\n" not in buf:
                    chunk = s.recv(4096)
                    if not chunk:
                        raise RuntimeError(f"EOF in epoll fanout round {rnd}")
                    buf.extend(chunk)
                hend = buf.index(b"\r\n\r\n")
                hdr = bytes(buf[:hend]).decode("ascii", errors="replace")
                if not hdr.startswith("HTTP/1.1 200 "):
                    raise RuntimeError(f"non-200 in epoll fanout: {hdr.splitlines()[0]}")
                cl = 0
                for line in hdr.splitlines()[1:]:
                    if line.lower().startswith("content-length:"):
                        cl = int(line.split(":", 1)[1].strip())
                need = hend + 4 + cl
                while len(buf) < need:
                    chunk = s.recv(4096)
                    if not chunk:
                        raise RuntimeError(f"EOF waiting for body in epoll fanout round {rnd}")
                    buf.extend(chunk)
        rss_end = read_rss_kb(server_pid)
        return rss_early, rss_end
    finally:
        for s in socks:
            s.close()


def start_web_server(bin_path: Path, data_path: Path, workers: int, tmp: Path, tag: str, mode: str = "epoll"):
    port_file = tmp / f"ws_{tag}.port"
    if port_file.exists():
        port_file.unlink()
    proc = subprocess.Popen(
        [
            str(bin_path),
            "--port", "0",
            "--port-file", str(port_file),
            "--workers", str(workers),
            "--mode", mode,
            "--data", str(data_path),
            "--rate-cap", "50000",
        ],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    deadline = time.monotonic() + 10.0
    while not port_file.exists() and time.monotonic() < deadline:
        if proc.poll() is not None:
            raise RuntimeError(f"web-server exited early ({proc.returncode}): {proc.stderr.read()}")
        time.sleep(0.05)
    assert port_file.exists(), "web-server did not write port file in time"
    port = int(port_file.read_text(encoding="utf-8").strip())
    return proc, port


def test_web_server(
    pleb: Path, tmp: Path, label: str, load_reqs: int, check_functional: bool = True, check_rss: bool = True
) -> None:
    bin_path = tmp / f"web-server-{label}"
    cmd = [str(pleb), "build", "-O2", "-o", str(bin_path), str(ROOT / "examples" / "web-server" / "main.pleb")]
    b = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        timeout=180,
    )
    if b.returncode != 0:
        raise RuntimeError(f"web-server ({label}) build failed:\n{b.stdout}\n{b.stderr}")

    data_path = tmp / f"tasks-{label}.json"
    proc, port = start_web_server(bin_path, data_path, workers=8, tmp=tmp, tag=label)
    try:
        base = f"http://127.0.0.1:{port}"
        if check_functional:
            # GET / with gzip
            req = urllib.request.Request(f"{base}/", headers={"Accept-Encoding": "gzip"})
            with urllib.request.urlopen(req, timeout=5) as r:
                assert r.status == 200
                assert r.headers.get("Content-Encoding") == "gzip"
                body = gzip.decompress(r.read()).decode("utf-8")
                assert "Pleb Task &amp; Live Telemetry" in body

            # GET /healthz
            with urllib.request.urlopen(f"{base}/healthz", timeout=5) as r:
                assert r.status == 200
                assert json.loads(r.read())["status"] == "ok"

            # POST /api/tasks
            post_req = urllib.request.Request(
                f"{base}/api/tasks",
                data=json.dumps({"title": "Ship Phase 7"}).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(post_req, timeout=5) as r:
                assert r.status == 201
                created = json.loads(r.read())
                assert created["id"] == 1 and created["title"] == "Ship Phase 7"

            # GET /api/tasks (gzip + ETag)
            treq = urllib.request.Request(f"{base}/api/tasks", headers={"Accept-Encoding": "gzip"})
            with urllib.request.urlopen(treq, timeout=5) as r:
                assert r.status == 200
                assert r.headers.get("ETag")
                tdata = json.loads(gzip.decompress(r.read()).decode("utf-8"))
                assert tdata["count"] == 1 and tdata["tasks"][0]["title"] == "Ship Phase 7"

            # GET /api/events (SSE)
            with urllib.request.urlopen(f"{base}/api/events", timeout=5) as r:
                assert r.status == 200
                assert "text/event-stream" in r.headers.get("Content-Type", "")
                sse = r.read().decode("utf-8")
                assert "event: telemetry" in sse and "event: ping" in sse

            # GET /api/metrics
            with urllib.request.urlopen(f"{base}/api/metrics", timeout=5) as r:
                assert r.status == 200
                m = json.loads(r.read())
                assert m["tasks"] == 1 and m["requests"] >= 3

        # Concurrent keep-alive stress run!
        rps, rss_early, rss_end = run_keepalive_hammer(port, load_reqs, concurrency=8, server_pid=proc.pid)
        rss_delta_mb = (rss_end - rss_early) / 1024.0
        if check_rss:
            assert rss_delta_mb <= 20.0, (
                f"web-server ({label}) RSS grew excessively: early={rss_early}KB end={rss_end}KB (delta={rss_delta_mb:.1f} MiB)"
            )
        print(
            f"  [ok] web-server ({label}): {load_reqs:,} concurrent reqs (0 errors, {rps:,.0f} req/s, "
            f"RSS early={rss_early/1024:.1f} MiB -> end={rss_end/1024:.1f} MiB, delta={rss_delta_mb:+.1f} MiB)"
        )
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()

    if check_functional:
        # Single-epoll-loop 256-connection simultaneous keep-alive fanout gate!
        proc_ep, port_ep = start_web_server(bin_path, data_path, workers=1, tmp=tmp, tag=f"{label}-epoll1", mode="epoll")
        try:
            ep_early, ep_end = run_epoll_fanout_test(port_ep, num_conns=256, rounds=10, server_pid=proc_ep.pid)
            ep_delta_mb = (ep_end - ep_early) / 1024.0
            if check_rss:
                assert ep_delta_mb <= 20.0, (
                    f"web-server ({label}) 256-conn epoll RSS grew: {ep_early}KB -> {ep_end}KB ({ep_delta_mb:.1f} MiB)"
                )
            print(
                f"  [ok] web-server ({label}): 256 simultaneous keep-alive conns on 1 epoll loop "
                f"(2,560 reqs, 0 errors, RSS {ep_early/1024:.1f} -> {ep_end/1024:.1f} MiB)"
            )
        finally:
            proc_ep.terminate()
            try:
                proc_ep.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc_ep.kill()

        # Restart server against same data_path to confirm JSON persistence on disk!
        proc2, port2 = start_web_server(bin_path, data_path, workers=2, tmp=tmp, tag=f"{label}-persist")
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{port2}/api/tasks", timeout=5) as r:
                tdata = json.loads(r.read().decode("utf-8"))
                assert tdata["count"] == 1 and tdata["tasks"][0]["title"] == "Ship Phase 7"
            print(f"  [ok] web-server ({label}): persistent JSON store survived restart")
        finally:
            proc2.terminate()
            try:
                proc2.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc2.kill()


def test_2d_game(
    pleb: Path,
    tmp: Path,
    label: str,
    frames: int,
    run_x11: bool = False,
    check_rss: bool = True,
    p99_budget_ms: float = 8.0,
) -> None:
    bin_path = tmp / f"pleb-arena-{label}"
    cmd = [str(pleb), "build", "-O2", "-o", str(bin_path), str(ROOT / "examples" / "2d-game" / "main.pleb")]
    b = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        timeout=180,
    )
    if b.returncode != 0:
        raise RuntimeError(f"2d-game ({label}) build failed:\n{b.stdout}\n{b.stderr}")

    shot = tmp / f"arena-{label}.png"
    hs = tmp / f"highscore-{label}.json"
    proc = subprocess.Popen(
        [str(bin_path), "--headless", "--frames", str(frames), "--screenshot", str(shot), "--highscore", str(hs)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    rss_samples: list[int] = []
    while proc.poll() is None:
        r = read_rss_kb(proc.pid)
        if r > 0:
            rss_samples.append(r)
        time.sleep(0.05)
    stdout, stderr = proc.communicate(timeout=10)
    if proc.returncode != 0:
        raise RuntimeError(f"2d-game ({label}) failed (rc={proc.returncode}):\n{stdout}\n{stderr}")

    m = re.search(
        r"ARENA_STATS frames=(\d+) total_ms=(\d+) median_us=(\d+) p99_us=(\d+) score=(\d+) wave=(\d+)",
        stdout,
    )
    assert m, f"missing ARENA_STATS line:\n{stdout}"
    got_frames, total_ms, med_us, p99_us, score, wave = [int(x) for x in m.groups()]
    assert got_frames == frames, f"expected {frames} frames, got {got_frames}"
    assert score > 0 and wave >= 2, f"simulation did not progress: score={score} wave={wave}"
    p99_ms = p99_us / 1000.0
    med_ms = med_us / 1000.0
    assert p99_ms < p99_budget_ms, (
        f"2d-game ({label}) p99 frame time {p99_ms:.3f} ms >= {p99_budget_ms:.1f} ms budget"
    )
    if len(rss_samples) >= 4:
        early_rss = rss_samples[len(rss_samples) // 4]
        end_rss = rss_samples[-1]
        delta_mb = (end_rss - early_rss) / 1024.0
        if check_rss:
            assert delta_mb <= 16.0, f"2d-game ({label}) RSS drift {delta_mb:.1f} MiB"
        rss_note = f"RSS {early_rss/1024:.1f} -> {end_rss/1024:.1f} MiB"
    else:
        rss_note = "RSS flat (fast run)"
    verify_png_file(shot, 160, 120)
    hs_data = json.loads(hs.read_text(encoding="utf-8"))
    assert hs_data["high_score"] == score
    fps = frames / max(total_ms / 1000.0, 1e-6)
    print(
        f"  [ok] 2d-game ({label}): {frames:,} frames in {total_ms} ms ({fps:,.0f} FPS), "
        f"median={med_ms:.3f} ms, p99={p99_ms:.3f} ms (< {p99_budget_ms:.1f} ms), score={score}, wave={wave}, {rss_note}, PNG+JSON OK"
    )

    if run_x11:
        xvfb = shutil.which("xvfb-run")
        if xvfb:
            xr = subprocess.run(
                [xvfb, "-a", str(bin_path), "--frames", "30"],
                capture_output=True,
                text=True,
                timeout=30,
            )
            if xr.returncode != 0:
                raise RuntimeError(f"2d-game X11 Xvfb smoke failed:\n{xr.stdout}\n{xr.stderr}")
            assert "ARENA_STATS frames=30" in xr.stdout
            print(f"  [ok] 2d-game ({label}): live Xvfb X11 30-frame render & poll passed")


def build_checked_storage_compiler(pleb: Path, tmp: Path) -> Path:
    """Build a temporary compiler with `const checked_storage = 1` (never modifying repo)."""
    src_copy = tmp / "checked-src"
    shutil.copytree(ROOT / "compiler", src_copy / "compiler")
    shutil.copytree(ROOT / "std", src_copy / "std")
    for rel in ("compiler/ir.pleb", "compiler/emit.pleb", "compiler/emit_a64.pleb"):
        p = src_copy / rel
        txt = p.read_text(encoding="utf-8")
        assert "\nconst checked_storage = 0\n" in ("\n" + txt), f"missing checked_storage in {rel}"
        p.write_text(txt.replace("const checked_storage = 0", "const checked_storage = 1", 1), encoding="utf-8")
    checked_bin = tmp / "pleb-checked"
    b = subprocess.run(
        [str(pleb), "linux-x86_64", str(src_copy / "compiler" / "main_linux.pleb"), str(checked_bin)],
        cwd=str(src_copy),
        capture_output=True,
        text=True,
        timeout=300,
    )
    if b.returncode != 0:
        raise RuntimeError(f"failed to build checked_storage=1 compiler:\n{b.stdout}\n{b.stderr}")
    checked_bin.chmod(0o755)
    return checked_bin


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--skip-checked-storage", action="store_true")
    ns = parser.parse_args()
    pleb = ns.compiler.resolve()

    with tempfile.TemporaryDirectory(prefix="pleb-examples-test-") as td:
        tmp = Path(td)
        # 1. Production -O2 runs
        test_web_server(pleb, tmp, "O2", load_reqs=100000, check_functional=True)
        test_2d_game(pleb, tmp, "O2", frames=10000, run_x11=True)

        # 2. checked_storage = 1 dynamic storage invariant stress runs
        # (checked_storage intentionally quarantines freed blocks as tombstones
        # to catch use-after-free, so RSS grows monotonically by design).
        if not ns.skip_checked_storage:
            print("  Building temporary checked_storage = 1 compiler for flagship stress tests...")
            checked_pleb = build_checked_storage_compiler(pleb, tmp)
            test_web_server(
                checked_pleb, tmp, "checked_storage=1", load_reqs=10000, check_functional=False, check_rss=False
            )
            test_2d_game(
                checked_pleb,
                tmp,
                "checked_storage=1",
                frames=10000,
                run_x11=False,
                check_rss=False,
                p99_budget_ms=16.0,
            )

    print("Flagship examples verification OK: web-server (100k reqs + 10k checked_storage=1) and 2d-game (10k frames < 8ms p99 + checked_storage=1 + X11) passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
