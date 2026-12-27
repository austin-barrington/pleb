#!/usr/bin/env python3
"""End-to-end verification suite for Pleb's Go-style package manager (Track 10).

    python3 scripts/check-pkg-manager.py COMPILER

Verifies on linux-x86_64:
  1. Compiles and launches the pure-Pleb reference `tools/pleb-proxy/main.pleb`
     HTTP proxy server over loopback.
  2. Diamond dependency graph served via proxy (`/@v/list`, `.info`, `.mod`, `.zip`):
       app -> example.com/acme/alpha@v1.0.0 -> example.com/acme/core@v1.0.0
       app -> example.com/acme/beta@v1.0.0  -> example.com/acme/core@v1.2.0
       (where alpha contains a verified `law` checked by `laws:<sha256>`)
  3. `pleb init example.com/acme/app` creates pleb.toml v2.
  4. `pleb get` fetches via pure-Pleb HTTP, extracts DEFLATE zip into cache,
     applies deterministic MVS (upgrading core v1.0.0 -> v1.2.0), and writes
     `pleb.sum` with `h1:` tree hashes, `/pleb.toml h1:`, and `laws:` digests.
  5. `pleb build` & execution confirms runtime sees MVS-selected `core@v1.2.0`.
  6. `pleb mod graph` and `pleb mod why example.com/acme/core` report exact edges/chain.
  7. `pleb mod verify` passes on intact cache, FAILS LOUD when a cached file is
     tampered with, and passes again after restoration.
  8. `pleb mod vendor` copies exact MVS build list into `vendor/`; shutting down
     the proxy, setting `PLEB_PROXY=off`, and deleting the global cache still
     builds cleanly 100% offline!
  9. `[replace]` local path override takes effect cleanly.
 10. `pleb mod tidy` prunes unused dependencies and updates `pleb.toml` + `pleb.sum`.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent


def run_pleb(pleb: Path, args: list[str], cwd: Path, env: dict[str, str], check: bool = True) -> subprocess.CompletedProcess:
    res = subprocess.run(
        [str(pleb), *args],
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if check and res.returncode != 0:
        raise RuntimeError(
            f"pleb {' '.join(args)} failed (rc={res.returncode}):\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    return res


def populate_repo(repo: Path) -> None:
    # example.com/acme/core@v1.0.0
    c10 = repo / "example.com" / "acme" / "core@v1.0.0"
    c10.mkdir(parents=True)
    (c10 / "pleb.toml").write_text(
        '[package]\nmodule = "example.com/acme/core"\npleb = "1.0"\n\n[deps]\n',
        encoding="utf-8",
    )
    (c10 / "lib.pleb").write_text(
        'func version_tag() str { return "core-v1.0.0" }\n'
        'func bump(x: int) int { return x + 1 }\n',
        encoding="utf-8",
    )

    # example.com/acme/core@v1.2.0 (MVS upgrade target!)
    c12 = repo / "example.com" / "acme" / "core@v1.2.0"
    c12.mkdir(parents=True)
    (c12 / "pleb.toml").write_text(
        '[package]\nmodule = "example.com/acme/core"\npleb = "1.0"\n\n[deps]\n',
        encoding="utf-8",
    )
    (c12 / "lib.pleb").write_text(
        'func version_tag() str { return "core-v1.2.0" }\n'
        'func bump(x: int) int { return x + 10 }\n',
        encoding="utf-8",
    )

    # example.com/acme/alpha@v1.0.0 (depends on core@v1.0.0 + has verified law!)
    a10 = repo / "example.com" / "acme" / "alpha@v1.0.0"
    a10.mkdir(parents=True)
    (a10 / "pleb.toml").write_text(
        '[package]\nmodule = "example.com/acme/alpha"\npleb = "1.0"\n\n[deps]\n'
        '"example.com/acme/core" = "v1.0.0"\n',
        encoding="utf-8",
    )
    (a10 / "lib.pleb").write_text(
        'import core\n\n'
        'func double_val(x: int) int { return x + x }\n\n'
        'func describe(x: int) str {\n'
        '    return "alpha(" + core::version_tag() + "," + core::bump(x).to_str() + ")"\n'
        '}\n\n'
        'law double_val_zero {\n'
        '    double_val(0) == 0 && double_val(5) == 10\n'
        '}\n'
        'proof {\n'
        '    done\n'
        '}\n',
        encoding="utf-8",
    )

    # example.com/acme/beta@v1.0.0 (depends on core@v1.2.0)
    b10 = repo / "example.com" / "acme" / "beta@v1.0.0"
    b10.mkdir(parents=True)
    (b10 / "pleb.toml").write_text(
        '[package]\nmodule = "example.com/acme/beta"\npleb = "1.0"\n\n[deps]\n'
        '"example.com/acme/core" = "v1.2.0"\n',
        encoding="utf-8",
    )
    (b10 / "lib.pleb").write_text(
        'import core\n\n'
        'func tag() str { return "beta(" + core::version_tag() + ")" }\n',
        encoding="utf-8",
    )

    # example.com/acme/unused@v0.1.0 (for testing `pleb mod tidy` pruning)
    u01 = repo / "example.com" / "acme" / "unused@v0.1.0"
    u01.mkdir(parents=True)
    (u01 / "pleb.toml").write_text(
        '[package]\nmodule = "example.com/acme/unused"\npleb = "1.0"\n\n[deps]\n',
        encoding="utf-8",
    )
    (u01 / "lib.pleb").write_text(
        'func noop() int { return 0 }\n',
        encoding="utf-8",
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    ns = parser.parse_args()
    pleb = ns.compiler.resolve()

    with tempfile.TemporaryDirectory(prefix="pleb-pkg-test-") as td:
        tmp = Path(td)
        repo = tmp / "repo"
        cache_dir = tmp / "pkg-cache"
        app = tmp / "app"
        app.mkdir()
        populate_repo(repo)

        # 1. Build and launch pure-Pleb reference proxy server
        proxy_bin = tmp / "pleb-proxy"
        run_pleb(
            pleb,
            ["build", "-O1", "--no-cache", "-o", str(proxy_bin), str(ROOT / "tools" / "pleb-proxy" / "main.pleb")],
            cwd=ROOT,
            env=dict(os.environ),
        )
        port_file = tmp / "proxy.port"
        proxy_proc = subprocess.Popen(
            [str(proxy_bin), "--root", str(repo), "--port", "0", "--port-file", str(port_file)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            deadline = time.monotonic() + 10.0
            while not port_file.exists() and time.monotonic() < deadline:
                time.sleep(0.05)
            assert port_file.exists(), f"pleb-proxy failed to start: {proxy_proc.stderr.read() if proxy_proc.poll() is not None else 'timeout'}"
            port = int(port_file.read_text(encoding="utf-8").strip())
            proxy_url = f"http://127.0.0.1:{port}"

            env = {
                "PATH": os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin"),
                "HOME": str(tmp),
                "PLEB_PROXY": proxy_url,
                "PLEB_PKG_CACHE": str(cache_dir),
            }

            # 2. `pleb init example.com/acme/app`
            r_init = run_pleb(pleb, ["init", "example.com/acme/app"], cwd=app, env=env)
            assert "example.com/acme/app" in r_init.stdout
            toml_text = (app / "pleb.toml").read_text(encoding="utf-8")
            assert 'module = "example.com/acme/app"' in toml_text
            print("  [ok] pleb init <module-path> (pleb.toml v2)")

            # 3. `pleb get` diamond dependencies via pure-Pleb HTTP proxy + MVS
            r_g1 = run_pleb(pleb, ["get", "example.com/acme/alpha@v1.0.0"], cwd=app, env=env)
            assert "v1.0.0" in r_g1.stdout
            r_g2 = run_pleb(pleb, ["get", "example.com/acme/beta@latest"], cwd=app, env=env)
            assert "v1.0.0" in r_g2.stdout
            r_g3 = run_pleb(pleb, ["get", "example.com/acme/unused@v0.1.0"], cwd=app, env=env)
            assert "v0.1.0" in r_g3.stdout

            toml_text = (app / "pleb.toml").read_text(encoding="utf-8")
            assert '"example.com/acme/core" = "v1.2.0"' in toml_text, f"MVS failed to upgrade core:\n{toml_text}"
            sum_text = (app / "pleb.sum").read_text(encoding="utf-8")
            assert "example.com/acme/alpha v1.0.0 h1:" in sum_text
            assert "example.com/acme/alpha v1.0.0 laws:" in sum_text
            assert "example.com/acme/alpha v1.0.0 laws:none" not in sum_text, f"expected non-empty law digest:\n{sum_text}"
            assert "example.com/acme/core v1.2.0 h1:" in sum_text
            print("  [ok] pleb get + pure-Pleb HTTP proxy + MVS upgrade (core v1.0.0 -> v1.2.0) + h1/laws pleb.sum")

            # 4. Write main.pleb importing alpha + beta and build/run
            (app / "main.pleb").write_text(
                'import std/io\nimport alpha\nimport beta\n\n'
                'func main() err {\n'
                '    return io::print(alpha::describe(5) + " " + beta::tag())\n'
                '}\n',
                encoding="utf-8",
            )
            app_bin = app / "demo"
            run_pleb(pleb, ["build", "--no-cache", "-o", str(app_bin), "main.pleb"], cwd=app, env=env)
            out = subprocess.run([str(app_bin)], capture_output=True, text=True, check=True).stdout.strip()
            assert out == "alpha(core-v1.2.0,15) beta(core-v1.2.0)", f"unexpected MVS runtime output: {out!r}"
            print(f"  [ok] MVS-resolved build & execution: {out}")

            # 5. `pleb mod graph` & `pleb mod why`
            r_graph = run_pleb(pleb, ["mod", "graph"], cwd=app, env=env)
            assert "example.com/acme/alpha@v1.0.0 example.com/acme/core@v1.0.0" in r_graph.stdout
            assert "example.com/acme/beta@v1.0.0 example.com/acme/core@v1.2.0" in r_graph.stdout
            r_why = run_pleb(pleb, ["mod", "why", "example.com/acme/core"], cwd=app, env=env)
            assert "example.com/acme/app" in r_why.stdout and "example.com/acme/core" in r_why.stdout
            print("  [ok] pleb mod graph & pleb mod why")

            # 6. `pleb mod verify` pass + tamper detection
            r_ver = run_pleb(pleb, ["mod", "verify"], cwd=app, env=env)
            assert "all modules verified" in r_ver.stdout
            cached_core = cache_dir / "example.com" / "acme" / "core@v1.2.0" / "lib.pleb"
            orig_bytes = cached_core.read_bytes()
            cached_core.write_bytes(orig_bytes + b"# tampered\n")
            r_bad = run_pleb(pleb, ["mod", "verify"], cwd=app, env=env, check=False)
            assert r_bad.returncode != 0 and "mismatch" in (r_bad.stderr + r_bad.stdout), (
                f"tamper not detected: rc={r_bad.returncode} out={r_bad.stdout} err={r_bad.stderr}"
            )
            cached_core.write_bytes(orig_bytes)
            run_pleb(pleb, ["mod", "verify"], cwd=app, env=env)
            print("  [ok] pleb mod verify (h1 + laws pass & tamper rejection)")

            # 7. `pleb mod tidy` prunes `example.com/acme/unused`
            run_pleb(pleb, ["mod", "tidy"], cwd=app, env=env)
            toml_tidy = (app / "pleb.toml").read_text(encoding="utf-8")
            sum_tidy = (app / "pleb.sum").read_text(encoding="utf-8")
            assert "example.com/acme/unused" not in toml_tidy
            assert "example.com/acme/unused" not in sum_tidy
            assert '"example.com/acme/core" = "v1.2.0"' in toml_tidy
            print("  [ok] pleb mod tidy (pruned unused dep, preserved MVS graph)")

            # 8. `pleb mod vendor` -> kill proxy + nuke cache -> offline build!
            run_pleb(pleb, ["mod", "vendor"], cwd=app, env=env)
            assert (app / "vendor" / "modules.txt").exists()
            assert (app / "vendor" / "example.com" / "acme" / "core" / "lib.pleb").exists()
        finally:
            proxy_proc.terminate()
            try:
                proxy_proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proxy_proc.kill()

        shutil.rmtree(cache_dir)
        offline_env = {
            "PATH": os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin"),
            "HOME": str(tmp),
            "PLEB_PROXY": "off",
            "PLEB_PKG_CACHE": str(cache_dir),
        }
        offline_bin = app / "demo-offline"
        run_pleb(pleb, ["build", "--no-cache", "-o", str(offline_bin), "main.pleb"], cwd=app, env=offline_env)
        out_off = subprocess.run([str(offline_bin)], capture_output=True, text=True, check=True).stdout.strip()
        assert out_off == "alpha(core-v1.2.0,15) beta(core-v1.2.0)"
        print("  [ok] pleb mod vendor + 100% air-gapped offline build (proxy stopped, cache deleted)")

        # 9. `[replace]` local path override
        local_core = tmp / "local-core"
        local_core.mkdir()
        (local_core / "pleb.toml").write_text(
            '[package]\nmodule = "example.com/acme/core"\npleb = "1.0"\n\n[deps]\n',
            encoding="utf-8",
        )
        (local_core / "lib.pleb").write_text(
            'func version_tag() str { return "core-local-replace" }\n'
            'func bump(x: int) int { return x + 100 }\n',
            encoding="utf-8",
        )
        cur_toml = (app / "pleb.toml").read_text(encoding="utf-8")
        (app / "pleb.toml").write_text(
            cur_toml + '\n[replace]\n"example.com/acme/core" = { path = "../local-core" }\n',
            encoding="utf-8",
        )
        rep_bin = app / "demo-replace"
        run_pleb(pleb, ["build", "--no-cache", "-o", str(rep_bin), "main.pleb"], cwd=app, env=offline_env)
        out_rep = subprocess.run([str(rep_bin)], capture_output=True, text=True, check=True).stdout.strip()
        assert out_rep == "alpha(core-local-replace,105) beta(core-local-replace)", f"replace failed: {out_rep!r}"
        print(f"  [ok] [replace] local path override: {out_rep}")

    print("Package manager verification OK: pleb.toml v2, pleb.sum (h1 + laws), MVS, pure-Pleb proxy, vendor, replace, tidy/verify/graph/why all passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
