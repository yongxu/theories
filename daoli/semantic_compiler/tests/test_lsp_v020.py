"""`PRC9 v7a` tests for `daoli/lsp.py` 0.2.0 and `tools/vscode-daoli/`.

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO bare `assert` statements, ZERO
`float` literals; JSON parsed with `parse_float=Fraction`). Covers:
  1. `SERVER_VERSION == "0.2.0"`, 13 `__all__` exports, `initializationOptions.school`
     normalization (`daodejing` -> `daoist`, `zhidao` -> `cgg`, etc.), and
     `DAOLI_SCHOOL` environment fallback.
  2. `workspace/didChangeConfiguration` dynamic school switching and immediate
     `textDocument/publishDiagnostics` re-emission across all open documents.
  3. Enhanced `textDocument/hover` showing active normalized school (+ raw alias),
     `当`/`常` disambiguation notes, `Op 13` verb schema unfolding summary
     (`UnfoldingMode`, preconditions/effects, role contraction), and `Op 14`
     unfolding theorem summary slot.
  4. `daoli/verifyKernel` live kernel verification at cursor (`S1` Op 12/Op 13
     with SHA-256 + `dcert_len` + `lean4`, `S3`+anchor `REJECTED_FW2`,
     `UNMAPPED_YET` `UNDECIDED_UNMAPPED_YET`, document-local `VerbRegistry`).
  5. VS Code extension syntax (`node --check`), `package.json` schema/command
     validation, and code hygiene (`0` bare `assert`, `0` `float` literals).
"""
from __future__ import annotations

import ast
import io
import json
import os
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any
from unittest.mock import patch

import daoli.lsp as daoli_lsp
from daoli.lsp import (
    SERVER_NAME,
    SERVER_VERSION,
    DaoliLspServer,
    TextDocument,
    analyze_document,
    render_hover_markdown,
)
from daoli.semantic_compiler.algebra import OVERALL_CERTIFICATION

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
_TOOLS_DAOLI: Path = _REPO_ROOT / "tools" / "daoli.py"
_VSCODE_DIR: Path = _REPO_ROOT / "tools" / "vscode-daoli"
_PACKAGE_JSON: Path = _VSCODE_DIR / "package.json"
_EXTENSION_JS: Path = _VSCODE_DIR / "extension.js"
_PINNED_NODE: Path = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
_TIMEOUT_SECONDS: int = 120


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def _loads_exact(raw: str | bytes) -> Any:
    if isinstance(raw, bytes):
        raw = raw.decode("utf-8")
    return json.loads(raw, parse_float=Fraction, parse_constant=_reject_nonfinite)


def _frame(payload: dict[str, Any]) -> bytes:
    body = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body


def _req(msg_id: int, method: str, params: dict[str, Any] | None = None) -> bytes:
    msg: dict[str, Any] = {"jsonrpc": "2.0", "id": msg_id, "method": method}
    if params is not None:
        msg["params"] = params
    return _frame(msg)


def _notif(method: str, params: dict[str, Any] | None = None) -> bytes:
    msg: dict[str, Any] = {"jsonrpc": "2.0", "method": method}
    if params is not None:
        msg["params"] = params
    return _frame(msg)


def _parse_frames(raw: bytes) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    pos = 0
    while pos < len(raw):
        sep = raw.find(b"\r\n\r\n", pos)
        if sep < 0:
            raise ValueError(f"Missing header terminator at {pos}")
        length: int | None = None
        for line in raw[pos:sep].decode("ascii").split("\r\n"):
            k, _, v = line.partition(":")
            if k.strip().lower() == "content-length":
                length = int(v.strip())
        if length is None:
            raise ValueError("Missing Content-Length")
        start = sep + 4
        body = raw[start:start + length]
        if len(body) != length:
            raise ValueError("Truncated LSP frame body")
        out.append(_loads_exact(body))
        pos = start + length
    return out


def _run_session(stream: bytes, *, env_override: dict[str, str] | None = None) -> tuple[DaoliLspServer, list[dict[str, Any]]]:
    outstream = io.BytesIO()
    if env_override is None:
        server = DaoliLspServer(io.BytesIO(stream), outstream)
        code = server.serve()
    else:
        with patch.dict(os.environ, env_override, clear=False):
            server = DaoliLspServer(io.BytesIO(stream), outstream)
            code = server.serve()
    if code != 0:
        raise RuntimeError(f"LSP session exited with non-zero code {code}")
    return server, _parse_frames(outstream.getvalue())


def _responses_by_id(messages: list[dict[str, Any]]) -> dict[Any, dict[str, Any]]:
    return {
        m["id"]: m
        for m in messages
        if "method" not in m and m.get("id") is not None
    }


def _published_diags(messages: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return [
        m["params"]
        for m in messages
        if m.get("method") == "textDocument/publishDiagnostics"
    ]


class TestLspV020SchoolAndConfig(unittest.TestCase):
    """LSP 0.2.0 version, school normalization, DAOLI_SCHOOL fallback, and dynamic config."""

    def test_version_and_exports_preserved(self) -> None:
        self.assertEqual(SERVER_NAME, "daoli-lsp")
        self.assertEqual(SERVER_VERSION, "0.2.0")
        expected_exports = [
            "DaoliLspServer",
            "DocumentAnalysis",
            "LspProtocolError",
            "Position",
            "Range",
            "SentenceAnalysis",
            "TextDocument",
            "analyze_document",
            "read_lsp_message",
            "render_hover_markdown",
            "run_lsp_stdio",
            "split_sentences",
            "write_lsp_message",
        ]
        self.assertEqual(daoli_lsp.__all__, expected_exports)

    def test_initialization_options_school_aliases(self) -> None:
        cases = (
            ("daodejing", "daoist"),
            ("zhidao", "cgg"),
            ("mohist", "mozi"),
            ("shengsheng", "cgg"),
            ("", "neutral"),
            ("legalist", "legalist"),
            ("zuozhuan", "zuozhuan"),
        )
        for raw, expected in cases:
            with self.subTest(raw=raw, expected=expected):
                stream = b"".join([
                    _req(1, "initialize", {"capabilities": {}, "initializationOptions": {"school": raw}}),
                    _notif("initialized", {}),
                    _req(2, "shutdown"),
                    _notif("exit"),
                ])
                server, msgs = _run_session(stream, env_override={"DAOLI_SCHOOL": ""})
                self.assertEqual(server.school, expected)
                by_id = _responses_by_id(msgs)
                init_res = by_id[1]["result"]
                self.assertEqual(init_res["serverInfo"]["name"], "daoli-lsp")
                self.assertEqual(init_res["serverInfo"]["version"], "0.2.0")
                caps = init_res["capabilities"]
                self.assertIs(caps["hoverProvider"], True)
                self.assertIs(caps["documentSymbolProvider"], True)
                self.assertEqual(caps["positionEncoding"], "utf-16")
                self.assertEqual(caps["textDocumentSync"], 1)

    def test_daoli_school_env_fallback(self) -> None:
        stream = b"".join([
            _req(1, "initialize", {"capabilities": {}, "initializationOptions": {"school": ""}}),
            _notif("initialized", {}),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": "file:///tmp/env.zh", "languageId": "daoli", "version": 1, "text": "循。"},
            }),
            _req(2, "textDocument/hover", {
                "textDocument": {"uri": "file:///tmp/env.zh"},
                "position": {"line": 0, "character": 0},
            }),
            _req(3, "shutdown"),
            _notif("exit"),
        ])
        server, msgs = _run_session(stream, env_override={"DAOLI_SCHOOL": "zhidao"})
        self.assertEqual(server.school, "cgg")
        hover_md = _responses_by_id(msgs)[2]["result"]["contents"]["value"]
        self.assertIn("Active school: `cgg` (requested `zhidao`)", hover_md)
        self.assertIn("OperatorKind.VERB_ACTION", hover_md)

    def test_did_change_configuration_dynamic_school_switch_and_reemit(self) -> None:
        uri_a = "file:///tmp/doc-a.zh"
        uri_b = "file:///tmp/doc-b.zh"
        stream = b"".join([
            _req(1, "initialize", {"capabilities": {}, "initializationOptions": {"school": "zhidao"}}),
            _notif("initialized", {}),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": uri_a, "languageId": "daoli", "version": 1, "text": "循。"},
            }),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": uri_b, "languageId": "daoli", "version": 1, "text": "当。\n鲲。"},
            }),
            _req(2, "textDocument/hover", {
                "textDocument": {"uri": uri_a},
                "position": {"line": 0, "character": 0},
            }),
            _notif("workspace/didChangeConfiguration", {
                "settings": {"daoli": {"school": "legalist"}},
            }),
            _req(3, "textDocument/hover", {
                "textDocument": {"uri": uri_a},
                "position": {"line": 0, "character": 0},
            }),
            _notif("workspace/didChangeConfiguration", {
                "settings": {"school": "daodejing"},
            }),
            _req(4, "shutdown"),
            _notif("exit"),
        ])
        server, msgs = _run_session(stream, env_override={"DAOLI_SCHOOL": ""})
        self.assertEqual(server.school, "daoist")

        by_id = _responses_by_id(msgs)
        hover_before = by_id[2]["result"]["contents"]["value"]
        hover_after = by_id[3]["result"]["contents"]["value"]
        self.assertIn("Active school: `cgg` (requested `zhidao`)", hover_before)
        self.assertIn("OperatorKind.VERB_ACTION", hover_before)
        self.assertIn("Active school: `legalist`", hover_after)
        self.assertIn("OperatorKind.OBSERVE", hover_after)

        diags = _published_diags(msgs)
        # 2 initial didOpen + 2 after first didChangeConfiguration + 2 after second didChangeConfiguration = 6
        self.assertEqual(len(diags), 6, diags)
        self.assertEqual([d["uri"] for d in diags[2:4]], [uri_a, uri_b])
        self.assertEqual([d["uri"] for d in diags[4:6]], [uri_a, uri_b])
        self.assertTrue(any(d["code"] == "OPEN-LOCUS-MULTI-FIBER" and d["severity"] != 1 for d in diags[3]["diagnostics"]))
        self.assertTrue(any(d["code"] == "RULE2-UNMAPPED-YET" for d in diags[3]["diagnostics"]))


class TestLspV020HoverAndVerifyKernel(unittest.TestCase):
    """Enhanced hover summaries and live `daoli/verifyKernel` cursor verification."""

    def test_hover_op13_unfolding_mode_role_contraction_disambiguation_and_op14_slot(self) -> None:
        uri = "file:///tmp/hover-v020.zh"
        text = "甲抓乙。\n当。\n常@频。\n"
        stream = b"".join([
            _req(1, "initialize", {"capabilities": {}, "initializationOptions": {"school": "daodejing"}}),
            _notif("initialized", {}),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": uri, "languageId": "daoli", "version": 1, "text": text},
            }),
            _req(2, "textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": 0, "character": 1}}),
            _req(3, "textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": 1, "character": 0}}),
            _req(4, "textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": 2, "character": 0}}),
            _req(5, "shutdown"),
            _notif("exit"),
        ])
        _, msgs = _run_session(stream)
        by_id = _responses_by_id(msgs)

        md_zhua = by_id[2]["result"]["contents"]["value"]
        self.assertIn("Active school: `daoist` (requested `daodejing`)", md_zhua)
        self.assertIn("Op 13 `UnfoldingMode`: `halting_closing`", md_zhua)
        self.assertIn("Op 13 unfolding summary:", md_zhua)
        self.assertIn("Op 13 role contraction:", md_zhua)
        self.assertIn("`agent`→`agent`→`Witness`", md_zhua)
        self.assertIn("`target`→`patient`→`Value`", md_zhua)
        self.assertIn("**5 · Op 14 unfolding theorems**", md_zhua)
        self.assertIn("thm_open_future_or_capture", md_zhua)

        md_dang = by_id[3]["result"]["contents"]["value"]
        self.assertIn("`当` 3-way FW2 split", md_dang)
        self.assertIn("当@即", md_dang)

        md_chang = by_id[4]["result"]["contents"]["value"]
        self.assertIn("`常` 3-way FW1/FW2 split", md_chang)
        self.assertIn("常@频", md_chang)

    def test_hover_renders_live_op14_summary_when_present(self) -> None:
        doc = TextDocument("file:///tmp/op14.zh", "甲抓乙。")
        analysis = analyze_document(doc.text, context_school="zhidao")
        sent = analysis.sentences[0]
        sent.op14_summary = {
            "status": "FINITE_MODEL_PROPERTY_PROVED",
            "sha256": "a" * 64,
            "dcert_len": 4096,
            "thm_unfolding_step": "proved",
            "thm_open_future_or_capture": "OpenFuture",
        }
        md = render_hover_markdown(analysis, sent, sent.result.expr, doc)
        self.assertIn("Op 14 status: `FINITE_MODEL_PROPERTY_PROVED`", md)
        self.assertIn("`thm_open_future_or_capture`: `OpenFuture`", md)

    def test_verify_kernel_s1_op12_and_op13_local_registry(self) -> None:
        uri = "file:///tmp/verify-s1.zh"
        doc_text = "外推则坠。\n遮者，使彼以为开而实闭也。\n若甲遮彼，则彼以为开而实闭。\n"
        stream = b"".join([
            _req(1, "initialize", {"capabilities": {}, "initializationOptions": {"school": "zhidao"}}),
            _notif("initialized", {}),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": uri, "languageId": "daoli", "version": 1, "text": doc_text},
            }),
            # Line 0 char 0 ("外"): Op 12 sentence verification
            _req(2, "daoli/verifyKernel", {
                "textDocument": {"uri": uri},
                "position": {"line": 0, "character": 0},
            }),
            # Line 1 char 0 ("遮" in X者，Y也 definition): Op 13 schema verification
            _req(3, "daoli/verifyKernel", {
                "textDocument": {"uri": uri},
                "position": {"line": 1, "character": 0},
            }),
            # Line 2 char 2 ("遮" in claim using document-local VerbRegistry): Op 13 + Op 12
            _req(4, "daoli/verifyKernel", {
                "textDocument": {"uri": uri},
                "position": {"line": 2, "character": 2},
            }),
            _req(5, "shutdown"),
            _notif("exit"),
        ])
        _, msgs = _run_session(stream)
        by_id = _responses_by_id(msgs)

        v12 = by_id[2]["result"]
        self.assertIs(v12["ok"], True, v12)
        self.assertEqual(v12["status"], "SHAPE_AND_TAINT_CHECKED")
        self.assertIs(v12["kernel_verified"], True)
        self.assertEqual(v12["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(v12["op"], 12)
        self.assertEqual(v12["school"], "cgg")
        self.assertEqual(v12["sentence"], "外推则坠。")
        self.assertRegex(v12["sha256"], r"^[0-9a-f]{64}$")
        self.assertGreater(v12["dcert_len"], 0)
        # Op 12 lowers via effect-polymorphic combinators (eff_params > 0), so
        # daoli-kernel v1.1's clean-S1 Lean 4 export gate emits TaintDrop.
        self.assertIsNone(v12["lean4"])
        self.assertEqual(v12["op12"].get("lean4_error"), "TaintDrop")

        v13_def = by_id[3]["result"]
        self.assertIs(v13_def["ok"], True, v13_def)
        self.assertEqual(v13_def["status"], "SHAPE_AND_TAINT_CHECKED")
        self.assertIs(v13_def["kernel_verified"], True)
        self.assertEqual(v13_def["op"], 13)
        self.assertEqual(v13_def["verb"], "遮")
        self.assertRegex(v13_def["sha256"], r"^[0-9a-f]{64}$")
        self.assertGreater(v13_def["dcert_len"], 0)
        self.assertIn("DaoliKernelExport", v13_def["lean4"])

        v13_claim = by_id[4]["result"]
        self.assertIs(v13_claim["ok"], True, v13_claim)
        self.assertEqual(v13_claim["status"], "SHAPE_AND_TAINT_CHECKED")
        self.assertIs(v13_claim["kernel_verified"], True)
        self.assertEqual(v13_claim["op"], 13)
        self.assertEqual(v13_claim["verb"], "遮")
        self.assertIsNotNone(v13_claim["op12"])
        self.assertEqual(v13_claim["op12"]["status"], "SHAPE_AND_TAINT_CHECKED")
        self.assertRegex(v13_claim["sha256"], r"^[0-9a-f]{64}$")

    def test_verify_kernel_fw2_s3_anchor_and_rule2_undecided(self) -> None:
        uri = "file:///tmp/verify-walls.zh"
        doc_text = "律推义。\n甲指乙。\n如。\n鲲。\n"
        stream = b"".join([
            _req(1, "initialize", {"capabilities": {}, "initializationOptions": {"school": "mozi"}}),
            _notif("initialized", {}),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": uri, "languageId": "daoli", "version": 1, "text": doc_text},
            }),
            # Line 0: S1 -> S3 FW2 smuggling -> REJECTED_FW2
            _req(2, "daoli/verifyKernel", {
                "textDocument": {"uri": uri},
                "position": {"line": 0, "character": 0},
            }),
            # Line 1 char 1 ("指" has lean_anchors) forced at S3 -> REJECTED_FW2
            _req(3, "daoli/verifyKernel", {
                "textDocument": {"uri": uri},
                "position": {"line": 1, "character": 1},
                "stratum": "S3",
            }),
            # Line 2: Rule 2 UNMAPPED_YET (`如`) -> UNDECIDED_UNMAPPED_YET
            _req(4, "daoli/verifyKernel", {
                "textDocument": {"uri": uri},
                "position": {"line": 2, "character": 0},
            }),
            # Inline text + range override
            _req(5, "daoli/verifyKernel", {
                "text": "鲲。",
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}},
            }),
            _req(6, "shutdown"),
            _notif("exit"),
        ])
        _, msgs = _run_session(stream)
        by_id = _responses_by_id(msgs)

        fw2_smuggle = by_id[2]["result"]
        self.assertIs(fw2_smuggle["ok"], False)
        self.assertEqual(fw2_smuggle["status"], "REJECTED_FW2")
        self.assertIs(fw2_smuggle["kernel_verified"], False)
        self.assertEqual(fw2_smuggle["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(fw2_smuggle["school"], "mozi")

        fw2_s3_anchor = by_id[3]["result"]
        self.assertIs(fw2_s3_anchor["ok"], False)
        self.assertEqual(fw2_s3_anchor["status"], "REJECTED_FW2")
        self.assertIs(fw2_s3_anchor["kernel_verified"], False)
        self.assertEqual(fw2_s3_anchor["op"], 13)

        rule2_ru = by_id[4]["result"]
        self.assertIs(rule2_ru["ok"], True)
        self.assertEqual(rule2_ru["status"], "UNDECIDED_UNMAPPED_YET")
        self.assertIs(rule2_ru["kernel_verified"], False)
        self.assertEqual(rule2_ru["overall_certification"], OVERALL_CERTIFICATION)
        self.assertIn("如", rule2_ru["unmapped_glyphs"])

        rule2_kun = by_id[5]["result"]
        self.assertIs(rule2_kun["ok"], True)
        self.assertEqual(rule2_kun["status"], "UNDECIDED_UNMAPPED_YET")
        self.assertIs(rule2_kun["kernel_verified"], False)
        self.assertIn("鲲", rule2_kun["unmapped_glyphs"])

    def test_verify_kernel_no_s3_downgrade_and_definition_rule2_fw2_guards(self) -> None:
        stream = b"".join([
            _req(1, "initialize", {"capabilities": {}}),
            _notif("initialized", {}),
            # Bug 1 regression: `"生者，生生也。"` at `生` (`S3`, empty lean_anchors) must preserve `S3` in Op 13
            _req(2, "daoli/verifyKernel", {
                "text": "生者，生生也。",
                "position": {"line": 0, "character": 0},
            }),
            # Bug 1 regression: `"甲应指乙。"` at `指` (`S3` node + anchored VerbSchema `指`) must hit REJECTED_FW2
            _req(3, "daoli/verifyKernel", {
                "text": "甲应指乙。",
                "position": {"line": 0, "character": 2},
            }),
            # Bug 2 regression: `"遮者，使彼以为鲲也。"` (`defined_schema="遮"`, body has `鲲` UNMAPPED_YET)
            _req(4, "daoli/verifyKernel", {
                "text": "遮者，使彼以为鲲也。",
                "position": {"line": 0, "character": 0},
            }),
            # Bug 2 regression: FW2-violating `X者，Y也` definitions (`律者，推义也。`, `遮者，使彼以为开而当@应也。`)
            _req(5, "daoli/verifyKernel", {
                "text": "律者，推义也。",
                "position": {"line": 0, "character": 0},
            }),
            _req(6, "daoli/verifyKernel", {
                "text": "遮者，使彼以为开而当@应也。",
                "position": {"line": 0, "character": 0},
            }),
            _req(7, "shutdown"),
            _notif("exit"),
        ])
        _, msgs = _run_session(stream)
        by_id = _responses_by_id(msgs)

        sheng_res = by_id[2]["result"]
        self.assertEqual(sheng_res["op"], 13)
        self.assertIsNotNone(sheng_res["op13"])
        self.assertEqual(sheng_res["op13"]["stratum"], "S3", sheng_res)
        self.assertEqual(sheng_res["op13"]["kernel_stratum"], "S3", sheng_res)

        zhi_s3_res = by_id[3]["result"]
        self.assertIs(zhi_s3_res["ok"], False, zhi_s3_res)
        self.assertEqual(zhi_s3_res["status"], "REJECTED_FW2")
        self.assertIs(zhi_s3_res["kernel_verified"], False)
        self.assertEqual(zhi_s3_res["op"], 13)

        def_unmapped = by_id[4]["result"]
        self.assertIs(def_unmapped["ok"], True, def_unmapped)
        self.assertEqual(def_unmapped["status"], "UNDECIDED_UNMAPPED_YET")
        self.assertIs(def_unmapped["kernel_verified"], False)
        self.assertEqual(def_unmapped["verb"], "遮")
        self.assertEqual(def_unmapped["unmapped_glyphs"], ["鲲"])
        self.assertIsNone(def_unmapped["op13"])

        for req_id in (5, 6):
            fw2_def = by_id[req_id]["result"]
            self.assertIs(fw2_def["ok"], False, fw2_def)
            self.assertEqual(fw2_def["status"], "REJECTED_FW2")
            self.assertIs(fw2_def["kernel_verified"], False)

        # Direct Case 1 FW2 guard when defined_schema is present alongside an E-FW2-* diagnostic
        srv = DaoliLspServer(io.BytesIO(b""), io.BytesIO())
        srv.initialized = True
        uri = "file:///tmp/def-fw2-guard.zh"
        srv._did_open({
            "textDocument": {
                "uri": uri,
                "languageId": "daoli",
                "version": 1,
                "text": "遮者，使彼以为开而实闭也。",
            }
        })
        sent = srv.analyses[uri].sentences[0]
        sent.diagnostics.append(
            daoli_lsp.LocalDiagnostic(0, len(sent.text), daoli_lsp.SEVERITY_ERROR, "E-FW2-SMUGGLE", "synthetic fw2")
        )
        guarded = srv._verify_kernel({"textDocument": {"uri": uri}, "position": {"line": 0, "character": 0}})
        self.assertIs(guarded["ok"], False)
        self.assertEqual(guarded["status"], "REJECTED_FW2")
        self.assertIs(guarded["kernel_verified"], False)
        self.assertIn("E-FW2-SMUGGLE", guarded["error_codes"])
        self.assertIsNone(guarded["op13"])

    def test_stdio_daoli_lsp_v020_roundtrip(self) -> None:
        stream = b"".join([
            _req(1, "initialize", {"capabilities": {}, "initializationOptions": {"school": "daodejing"}}),
            _notif("initialized", {}),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": "file:///tmp/stdio.zh", "languageId": "daoli", "version": 1, "text": "外推则坠。"},
            }),
            _req(2, "daoli/verifyKernel", {
                "textDocument": {"uri": "file:///tmp/stdio.zh"},
                "position": {"line": 0, "character": 0},
            }),
            _req(3, "shutdown"),
            _notif("exit"),
        ])
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(_TOOLS_DAOLI), "lsp", "--stdio"],
            cwd=str(_REPO_ROOT),
            input=stream,
            capture_output=True,
            timeout=_TIMEOUT_SECONDS,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", "replace"))
        msgs = _parse_frames(proc.stdout)
        by_id = _responses_by_id(msgs)
        self.assertEqual(by_id[1]["result"]["serverInfo"]["version"], "0.2.0")
        self.assertEqual(by_id[2]["result"]["status"], "SHAPE_AND_TAINT_CHECKED")
        self.assertEqual(by_id[2]["result"]["school"], "daoist")


class TestLspFormalWenRouting(unittest.TestCase):
    """Formal `.wen` routing: no false `RULE2-UNMAPPED-YET`, elab routing, prose preserved."""

    def test_formal_wen_declarations_do_not_spam_rule2_and_route_to_elab(self) -> None:
        uri = "file:///tmp/formal-sample.wen"
        wen_text = (
            "-- formal comment mentioning 鲲 and 东西\n"
            "引入序;\n"
            "型 MyNat : Type := zero | succ MyNat;\n"
            "定 id_nat (x : DNat) : DNat := x;\n"
            "定理 u : 凡 (x : DNat), DEq DNat x x := 以证 {\n"
            "  引入 x;\n"
            "  同反\n"
            "};\n"
        )
        seen_elab_sources: list[str] = []

        def fake_elab(source: str) -> dict[str, Any]:
            seen_elab_sources.append(source)
            return {"ok": True, "verdict": "ELAB_OK"}

        with patch.object(daoli_lsp, "_route_formal_wen_to_elab", side_effect=fake_elab):
            stream = b"".join([
                _req(1, "initialize", {"capabilities": {}}),
                _notif("initialized", {}),
                _notif("textDocument/didOpen", {
                    "textDocument": {"uri": uri, "languageId": "daoli", "version": 1, "text": wen_text},
                }),
                _req(2, "textDocument/hover", {
                    "textDocument": {"uri": uri},
                    "position": {"line": 4, "character": 0},
                }),
                _req(3, "textDocument/documentSymbol", {
                    "textDocument": {"uri": uri},
                }),
                _req(4, "shutdown"),
                _notif("exit"),
            ])
            _, msgs = _run_session(stream)

        diags = _published_diags(msgs)
        self.assertEqual(len(diags), 1)
        rule2_diags = [d for d in diags[0]["diagnostics"] if d["code"] == "RULE2-UNMAPPED-YET"]
        self.assertEqual(rule2_diags, [], diags)
        self.assertEqual(diags[0]["diagnostics"], [])
        self.assertEqual(len(seen_elab_sources), 1)
        self.assertIn("定理 u", seen_elab_sources[0])

        by_id = _responses_by_id(msgs)
        hover_md = by_id[2]["result"]["contents"]["value"]
        self.assertIn("formal `文` declaration", hover_md)
        self.assertIn("ELAB_OK", hover_md)
        symbols = by_id[3]["result"]
        self.assertTrue(any("定理 u" in s["name"] for s in symbols), symbols)

    def test_mixed_wen_and_prose_keeps_rule2_on_prose_and_clears_full_map(self) -> None:
        mixed = "序;\n[理×本] 归图 Entropy {\n  native := [\"Entropy\", \"熵\"];\n  taint := S1;\n};\n鲲。\n"
        analysis = analyze_document(mixed, uri="file:///tmp/mixed.wen")
        rule2 = [d for d in analysis.diagnostics() if d.code == "RULE2-UNMAPPED-YET"]
        self.assertEqual(len(rule2), 1, analysis.diagnostics())
        self.assertIn("鲲", rule2[0].message)

        full_map = (_REPO_ROOT / "theories" / "becoming" / "daoli" / "DAOLI-WEN-FULL-MAP.wen").read_text(
            encoding="utf-8"
        )
        full_analysis = analyze_document(full_map, uri="file:///tmp/DAOLI-WEN-FULL-MAP.wen")
        full_rule2 = [d for d in full_analysis.diagnostics() if d.code == "RULE2-UNMAPPED-YET"]
        self.assertEqual(full_rule2, [], f"False RULE2-UNMAPPED-YET on DAOLI-WEN-FULL-MAP.wen: {full_rule2[:5]}")

    def test_wen_compiler_seven_files_zero_exceptions_zero_false_rule2(self) -> None:
        wen_dir = _REPO_ROOT / "daoli-wasm" / "wen-compiler"
        names = (
            "lexer.wen",
            "main.wen",
            "parser.wen",
            "runtime.wen",
            "syntax.wen",
            "taint_anf.wen",
            "wasm_emit.wen",
        )
        for fname in names:
            with self.subTest(file=fname):
                path = wen_dir / fname
                text = path.read_text(encoding="utf-8")
                analysis = analyze_document(text, uri=path.resolve().as_uri())
                rule2 = [d for d in analysis.diagnostics() if d.code == "RULE2-UNMAPPED-YET"]
                self.assertEqual(rule2, [], f"False RULE2-UNMAPPED-YET on {fname}: {rule2[:5]}")


class TestVsCodeExtensionAndHygiene(unittest.TestCase):
    """VS Code extension syntax/manifest validation and Python -B -O hygiene."""

    def test_node_check_extension_js_and_dynamic_handlers(self) -> None:
        node_bin = str(_PINNED_NODE) if _PINNED_NODE.is_file() else "node"
        proc = subprocess.run(
            [node_bin, "--check", str(_EXTENSION_JS)],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=_TIMEOUT_SECONDS,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)

        js_src = _EXTENSION_JS.read_text(encoding="utf-8")
        self.assertIn("daoli.verifyKernel", js_src)
        self.assertIn("daoli/verifyKernel", js_src)
        self.assertIn("workspace/didChangeConfiguration", js_src)

    def test_package_json_commands_and_schools(self) -> None:
        pkg = _loads_exact(_PACKAGE_JSON.read_text(encoding="utf-8"))
        cmds = {c["command"]: c for c in pkg["contributes"]["commands"]}
        self.assertIn("daoli.restartLsp", cmds)
        self.assertIn("daoli.verifyKernel", cmds)

        school_cfg = pkg["contributes"]["configuration"]["properties"]["daoli.school"]
        school_enum = set(school_cfg["enum"])
        for required in (
            "",
            "daodejing",
            "mozi",
            "zhidao",
            "daoist",
            "mohist",
            "cgg",
            "legalist",
            "zuozhuan",
            "neutral",
        ):
            self.assertIn(required, school_enum)

    def test_zero_assert_and_zero_float_literals(self) -> None:
        for path in (_REPO_ROOT / "daoli" / "lsp.py", Path(__file__).resolve()):
            with self.subTest(path=path.name):
                tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                floats = [
                    n.lineno
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, float)
                ]
                self.assertEqual(asserts, [])
                self.assertEqual(floats, [])


if __name__ == "__main__":
    unittest.main()
