#!/usr/bin/env python3
"""Automated end-to-end LSP integration test suite for `pleb lsp`.

    python3 scripts/check-lsp.py /path/to/pleb

Exercises every required LSP method over JSON-RPC 2.0 stdio:
  - initialize / initialized
  - textDocument/didOpen, didChange, didSave -> publishDiagnostics
  - textDocument/hover (declared/inferred type, # doc comment, verified law badge, imported symbol)
  - textDocument/definition (same-file and imported module symbol)
  - textDocument/documentSymbol
  - textDocument/formatting (backed by canonical pleb fmt)
  - textDocument/codeAction quick-fixes for E005, E038, E302 (applies edit & verifies `pleb check`)
  - shutdown / exit
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile


def uri_of(path: Path) -> str:
    return path.resolve().as_uri()


def apply_text_edits(text: str, edits: list[dict]) -> str:
    """Apply LSP TextEdits (line/character ranges) to a string."""
    def pos_to_offset(src: str, line: int, char: int) -> int:
        lines = src.splitlines(keepends=True)
        if line >= len(lines):
            return len(src)
        off = sum(len(l) for l in lines[:line])
        return min(off + char, len(src))

    # Sort descending so earlier offsets remain valid.
    ordered = sorted(
        edits,
        key=lambda e: (e["range"]["start"]["line"], e["range"]["start"]["character"]),
        reverse=True,
    )
    out = text
    for e in ordered:
        s = pos_to_offset(out, e["range"]["start"]["line"], e["range"]["start"]["character"])
        t = pos_to_offset(out, e["range"]["end"]["line"], e["range"]["end"]["character"])
        out = out[:s] + e["newText"] + out[t:]
    return out


class LspClient:
    def __init__(self, pleb: Path) -> None:
        self.proc = subprocess.Popen(
            [str(pleb), "lsp"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self.next_id = 1
        self.notifications: list[dict] = []

    def send(self, payload: dict) -> None:
        raw = json.dumps(payload).encode("utf-8")
        hdr = f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii")
        assert self.proc.stdin is not None
        self.proc.stdin.write(hdr + raw)
        self.proc.stdin.flush()

    def read_msg(self) -> dict:
        assert self.proc.stdout is not None
        headers: dict[str, str] = {}
        while True:
            line = self.proc.stdout.readline()
            if not line:
                stderr = self.proc.stderr.read().decode("utf-8", errors="replace") if self.proc.stderr else ""
                raise RuntimeError(f"LSP closed unexpectedly; stderr={stderr}")
            text = line.decode("ascii").strip()
            if not text:
                break
            if ":" in text:
                k, v = text.split(":", 1)
                headers[k.strip().lower()] = v.strip()
        length = int(headers["content-length"])
        body = self.proc.stdout.read(length)
        return json.loads(body.decode("utf-8"))

    def request(self, method: str, params: dict | None = None) -> dict:
        rid = self.next_id
        self.next_id += 1
        msg = {"jsonrpc": "2.0", "id": rid, "method": method}
        if params is not None:
            msg["params"] = params
        self.send(msg)
        while True:
            resp = self.read_msg()
            if resp.get("id") == rid:
                return resp
            self.notifications.append(resp)

    def notify(self, method: str, params: dict | None = None) -> None:
        msg = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            msg["params"] = params
        self.send(msg)

    def wait_diagnostics(self, uri: str) -> dict:
        for i, n in enumerate(self.notifications):
            if n.get("method") == "textDocument/publishDiagnostics" and n["params"]["uri"] == uri:
                return self.notifications.pop(i)["params"]
        while True:
            msg = self.read_msg()
            if msg.get("method") == "textDocument/publishDiagnostics" and msg["params"]["uri"] == uri:
                return msg["params"]
            self.notifications.append(msg)

    def close(self) -> int:
        r = self.request("shutdown")
        assert r["result"] is None, r
        self.notify("exit")
        return self.proc.wait(timeout=10)


def check_quickfix_passes(pleb: Path, tmp: Path, name: str, action: dict, orig_src: str, uri: str) -> None:
    changes = action["edit"]["changes"][uri]
    fixed = apply_text_edits(orig_src, changes)
    out = tmp / f"fixed_{name}.pleb"
    out.write_text(fixed, encoding="utf-8")
    r = subprocess.run([str(pleb), "check", str(out)], capture_output=True, text=True, timeout=30)
    assert r.returncode == 0, f"{name} quickfix did not pass pleb check:\n--- FIXED ---\n{fixed}\n--- STDERR ---\n{r.stderr}"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    ns = parser.parse_args()
    pleb = ns.compiler.resolve()

    with tempfile.TemporaryDirectory(prefix="pleb-lsp-test-") as td:
        tmp = Path(td)
        helper = tmp / "helper.pleb"
        helper.write_text(
            "# Adds two integers.\n"
            "func add_pair(a: int, b: int) int {\n"
            "    return a + b\n"
            "}\n",
            encoding="utf-8",
        )
        main_file = tmp / "main.pleb"
        main_src = (
            "import helper\n"
            "import std/io\n\n"
            "# Doubles an integer.\n"
            "func double(x: int) int {\n"
            "    return x + x\n"
            "}\n\n"
            "# Proved idempotence invariant.\n"
            "law double_eq_self_sum(x: int) {\n"
            "    double(x) == x + x\n"
            "}\n\n"
            "func main() err {\n"
            "    total := helper::add_pair(2, 3)\n"
            "    doubled := double(total)\n"
            '    return io::print("sum=" + doubled.to_str())\n'
            "}\n"
        )
        main_file.write_text(main_src, encoding="utf-8")
        main_uri = uri_of(main_file)

        client = LspClient(pleb)
        try:
            init = client.request("initialize", {"processId": None, "rootUri": uri_of(tmp), "capabilities": {}})
            caps = init["result"]["capabilities"]
            assert caps["hoverProvider"] is True
            assert caps["definitionProvider"] is True
            assert caps["documentSymbolProvider"] is True
            assert caps["documentFormattingProvider"] is True
            assert "codeActionProvider" in caps
            client.notify("initialized", {})
            print("  [ok] initialize / initialized")

            # didOpen -> empty diagnostics
            client.notify("textDocument/didOpen", {
                "textDocument": {"uri": main_uri, "languageId": "pleb", "version": 1, "text": main_src}
            })
            diags = client.wait_diagnostics(main_uri)
            assert diags["diagnostics"] == [], f"expected clean diagnostics, got {diags}"
            print("  [ok] didOpen -> publishDiagnostics (clean)")

            # documentSymbol
            ds = client.request("textDocument/documentSymbol", {"textDocument": {"uri": main_uri}})
            names = [s["name"] for s in ds["result"]]
            for expected_sym in ("double", "double_eq_self_sum", "main"):
                assert expected_sym in names, f"missing {expected_sym} in {names}"
            print(f"  [ok] documentSymbol ({names})")

            # hover on function with # doc comment
            h1 = client.request("textDocument/hover", {
                "textDocument": {"uri": main_uri},
                "position": {"line": 4, "character": 6},
            })
            hv1 = h1["result"]["contents"]["value"]
            assert "func double(x: int) int" in hv1 and "Doubles an integer." in hv1, hv1
            print("  [ok] hover (func signature + # doc comment)")

            # hover on verified law
            h2 = client.request("textDocument/hover", {
                "textDocument": {"uri": main_uri},
                "position": {"line": 9, "character": 6},
            })
            hv2 = h2["result"]["contents"]["value"]
            assert "Verified law" in hv2, hv2
            print("  [ok] hover (verified law badge)")

            # hover on imported module symbol
            h3 = client.request("textDocument/hover", {
                "textDocument": {"uri": main_uri},
                "position": {"line": 14, "character": 22},
            })
            hv3 = h3["result"]["contents"]["value"]
            assert "add_pair" in hv3 and "Adds two integers." in hv3, hv3
            print("  [ok] hover (imported module symbol)")

            # hover on local inferred variable
            h4 = client.request("textDocument/hover", {
                "textDocument": {"uri": main_uri},
                "position": {"line": 15, "character": 22},
            })
            hv4 = h4["result"]["contents"]["value"]
            assert "total" in hv4, hv4
            print("  [ok] hover (local variable)")

            # definition (same-file)
            d1 = client.request("textDocument/definition", {
                "textDocument": {"uri": main_uri},
                "position": {"line": 15, "character": 16},
            })
            assert d1["result"]["uri"] == main_uri and d1["result"]["range"]["start"]["line"] == 4, d1
            print("  [ok] definition (same-file)")

            # definition (imported module)
            d2 = client.request("textDocument/definition", {
                "textDocument": {"uri": main_uri},
                "position": {"line": 14, "character": 22},
            })
            assert d2["result"]["uri"] == uri_of(helper) and d2["result"]["range"]["start"]["line"] == 1, d2
            print("  [ok] definition (imported module)")

            # didChange -> broken diagnostic + formatting
            messy_src = 'import std/io\nfunc main() err{return io::print("hi")}\n'
            client.notify("textDocument/didChange", {
                "textDocument": {"uri": main_uri, "version": 2},
                "contentChanges": [{"text": messy_src}],
            })
            d_messy = client.wait_diagnostics(main_uri)
            assert d_messy["diagnostics"] == [], d_messy
            fmt_r = client.request("textDocument/formatting", {"textDocument": {"uri": main_uri}, "options": {}})
            formatted = apply_text_edits(messy_src, fmt_r["result"])
            assert "func main() err {" in formatted, formatted
            print("  [ok] didChange + formatting")

            # didSave with error
            bad_e005 = 'import std/io\n\nfunc main() err {\n    e := io::print("hi")\n    return noerr\n}\n'
            e005_file = tmp / "e005.pleb"
            e005_uri = uri_of(e005_file)
            client.notify("textDocument/didSave", {"textDocument": {"uri": e005_uri}, "text": bad_e005})
            d_e005 = client.wait_diagnostics(e005_uri)
            assert d_e005["diagnostics"][0]["code"] == "E005", d_e005
            ca_e005 = client.request("textDocument/codeAction", {
                "textDocument": {"uri": e005_uri},
                "range": d_e005["diagnostics"][0]["range"],
                "context": {"diagnostics": d_e005["diagnostics"]},
            })
            assert len(ca_e005["result"]) >= 1, ca_e005
            check_quickfix_passes(pleb, tmp, "E005", ca_e005["result"][0], bad_e005, e005_uri)
            print("  [ok] didSave + codeAction quickfix (E005 -> passes pleb check)")

            # codeAction E038
            bad_e038 = 'func take(s: str) {}\n\nfunc main() err {\n    x := "hi"\n    take(x)\n    take(x)\n    return noerr\n}\n'
            e038_file = tmp / "e038.pleb"
            e038_uri = uri_of(e038_file)
            client.notify("textDocument/didOpen", {
                "textDocument": {"uri": e038_uri, "languageId": "pleb", "version": 1, "text": bad_e038}
            })
            d_e038 = client.wait_diagnostics(e038_uri)
            assert d_e038["diagnostics"][0]["code"] == "E038", d_e038
            ca_e038 = client.request("textDocument/codeAction", {
                "textDocument": {"uri": e038_uri},
                "range": d_e038["diagnostics"][0]["range"],
                "context": {"diagnostics": d_e038["diagnostics"]},
            })
            assert len(ca_e038["result"]) >= 1, ca_e038
            check_quickfix_passes(pleb, tmp, "E038", ca_e038["result"][0], bad_e038, e038_uri)
            print("  [ok] codeAction quickfix (E038 -> passes pleb check)")

            # codeAction E302
            bad_e302 = 'func main() err {\n    s := "a\\qb"\n    return noerr\n}\n'
            e302_file = tmp / "e302.pleb"
            e302_uri = uri_of(e302_file)
            client.notify("textDocument/didOpen", {
                "textDocument": {"uri": e302_uri, "languageId": "pleb", "version": 1, "text": bad_e302}
            })
            d_e302 = client.wait_diagnostics(e302_uri)
            assert d_e302["diagnostics"][0]["code"] == "E302", d_e302
            ca_e302 = client.request("textDocument/codeAction", {
                "textDocument": {"uri": e302_uri},
                "range": d_e302["diagnostics"][0]["range"],
                "context": {"diagnostics": d_e302["diagnostics"]},
            })
            assert len(ca_e302["result"]) >= 1, ca_e302
            check_quickfix_passes(pleb, tmp, "E302", ca_e302["result"][0], bad_e302, e302_uri)
            print("  [ok] codeAction quickfix (E302 -> passes pleb check)")

            exit_code = client.close()
            assert exit_code == 0, f"expected exit 0 after shutdown+exit, got {exit_code}"
            print("  [ok] shutdown / exit (status 0)")
        finally:
            if client.proc.poll() is None:
                client.proc.kill()
    print("LSP integration test suite OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
