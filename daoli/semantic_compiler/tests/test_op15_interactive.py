"""PRC11 tests for Op 15 interactive overlay, honest disambiguation pin, Wen round-trip, and LSP codeAction.

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO bare `assert` statements, ZERO
`float` literals; JSON parsed with `parse_float=Fraction`).
"""
from __future__ import annotations

import ast
import io
import json
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

import daoli.lsp as daoli_lsp
from daoli.lsp import (
    SERVER_NAME,
    SERVER_VERSION,
    SEVERITY_ERROR,
    SEVERITY_INFORMATION,
    DaoliLspServer,
    Position,
    TextDocument,
)
from daoli.semantic_compiler.algebra import FirewallError, Stratum
from daoli.semantic_compiler.interactive import (
    OverlayEntry,
    apply_overlay,
    materialize_overlay_to_wen,
    overlay_to_wire_dict,
    parse_wen_prelude_line,
)
from daoli.semantic_compiler.parser import compile_chinese_sentence

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]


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


def _run_session(stream: bytes) -> tuple[DaoliLspServer, list[dict[str, Any]]]:
    outstream = io.BytesIO()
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


def _apply_lsp_edits(text: str, edits: list[dict[str, Any]]) -> str:
    doc = TextDocument("file:///tmp/apply.zh", text)
    ordered = sorted(
        edits,
        key=lambda e: (
            int(e["range"]["start"]["line"]),
            int(e["range"]["start"]["character"]),
        ),
        reverse=True,
    )
    out = text
    for ed in ordered:
        s = doc.position_to_offset(
            Position(int(ed["range"]["start"]["line"]), int(ed["range"]["start"]["character"]))
        )
        e = doc.position_to_offset(
            Position(int(ed["range"]["end"]["line"]), int(ed["range"]["end"]["character"]))
        )
        out = out[:s] + str(ed["newText"]) + out[e:]
    return out


class TestOverlayEntryAndStratumSafety(unittest.TestCase):
    """Stratum-safe OverlayEntry validation, S2 default, S3/U FW2 lock, and wire serialization."""

    def test_default_stratum_is_s2_and_never_s1(self) -> None:
        entry = OverlayEntry(glyph="鲲", category="CARRIER")
        self.assertEqual(entry.stratum, "S2")
        self.assertEqual(entry.provenance, "interactive_overlay")
        self.assertIs(entry.triggers_projected, False)

        wire = overlay_to_wire_dict([entry])
        self.assertEqual(len(wire["custom_entries"]), 1)
        self.assertEqual(wire["custom_entries"][0]["stratum"], "S2")

        res = apply_overlay("甲观鲲。", [entry])
        self.assertTrue(res.ok, res.diagnostics)
        self.assertIs(res.has_open_locus, False)
        self.assertEqual(res.unmapped_glyphs, ())
        self.assertIsNotNone(res.expr)
        self.assertEqual(res.expr.taint.stratum, Stratum.S2)

    def test_explicit_s1_preserved(self) -> None:
        entry = OverlayEntry(glyph="鲲", category="CARRIER", stratum="S1")
        res = apply_overlay("甲观鲲。", [entry])
        self.assertTrue(res.ok, res.diagnostics)
        self.assertIsNotNone(res.expr)
        self.assertEqual(res.expr.taint.stratum, Stratum.S1)

    def test_invalid_strata_and_s3_u_lean_anchors_rejected(self) -> None:
        for bad_stratum in ("S4", "s1", "", "X"):
            with self.subTest(bad_stratum=bad_stratum):
                with self.assertRaises(ValueError):
                    OverlayEntry(glyph="鲲", category="CARRIER", stratum=bad_stratum)

        for locked_stratum in ("S3", "U"):
            with self.subTest(locked_stratum=locked_stratum):
                with self.assertRaises(FirewallError):
                    OverlayEntry(
                        glyph="仁",
                        category="CARRIER",
                        stratum=locked_stratum,
                        lean_anchors=("Becoming.Fake",),
                    )

        with self.assertRaises(ValueError):
            OverlayEntry(glyph="鲲", category="CARRIER", provenance="unknown_source")

    def test_s3_fw2_lock_and_u_reading_isolation(self) -> None:
        s3_entry = OverlayEntry(glyph="仁", category="CARRIER", stratum="S3", offer_tag="fw2:仁爱")
        wire = overlay_to_wire_dict([s3_entry])
        self.assertEqual(wire["custom_entries"][0]["offer_tag"], "fw2:仁爱")

        r_iso = apply_overlay("仁。", [s3_entry])
        self.assertTrue(r_iso.ok, r_iso.diagnostics)
        self.assertIsNotNone(r_iso.expr)
        self.assertEqual(r_iso.expr.taint.stratum, Stratum.S3)
        self.assertIn("fw2:仁爱", r_iso.expr.taint.offers)
        self.assertEqual(r_iso.expr.lean_anchors, ())

        r_smuggle = apply_overlay("律推仁。", [s3_entry])
        self.assertFalse(r_smuggle.ok)
        self.assertEqual(r_smuggle.status, "REJECTED_FW2")
        self.assertTrue(any(d.code == "E-FW2-SMUGGLE" for d in r_smuggle.diagnostics))

        u_entry = OverlayEntry(glyph="鲲", category="CARRIER", stratum="U")
        r_u = apply_overlay("甲观鲲。", [u_entry])
        self.assertFalse(r_u.ok)
        self.assertEqual(r_u.status, "REJECTED_READING_U")
        self.assertTrue(any(d.code == "E-READ-IMPORT" for d in r_u.diagnostics))

    def test_triggers_projected_custom_entry(self) -> None:
        entry = OverlayEntry(glyph="鲲", category="CARRIER", stratum="S2", triggers_projected=True)
        res = apply_overlay("甲观鲲。", [entry])
        self.assertTrue(res.ok, res.diagnostics)
        self.assertIs(res.projected_triggered, True)

    def test_audit_130_fw2_static_s3_downgrade_blocked_in_python_and_wasm(self) -> None:
        # 1. Python OverlayEntry rejects downgrading static S3/normative glyphs below S3.
        for g in ("义", "愿", "应", "宜", "勿", "欲", "敢", "向", "生生", "应当", "当@应", "常@纲"):
            with self.subTest(glyph=g):
                with self.assertRaises(ValueError):
                    OverlayEntry(glyph=g, category="CARRIER", stratum="S1")
                with self.assertRaises(ValueError):
                    OverlayEntry(glyph=g, category="CARRIER", stratum="S2")
                with self.assertRaises(ValueError):
                    OverlayEntry(glyph=g, category="CARRIER")  # default S2 < S3
                # Preserving S3 succeeds.
                kept = OverlayEntry(glyph=g, category="CARRIER", stratum="S3")
                self.assertEqual(kept.stratum, "S3")

        # 2. Exact #130 Op 15 triggers via compile_chinese_sentence ALL reject with REJECTED_FW2 + E-FW2-SMUGGLE.
        r_raw_s1 = compile_chinese_sentence(
            "律推义",
            lexicon_overlay={"custom_entries": [{"glyph": "义", "stratum": "S1"}]},
        )
        r_raw_omit = compile_chinese_sentence(
            "律推义",
            lexicon_overlay={"custom_entries": [{"glyph": "义"}]},
        )
        r_wen_yi = compile_chinese_sentence("[S1 CARRIER] 义者，物也。\n律推义。")
        r_wen_ss = compile_chinese_sentence("[S1 CARRIER] 生生者，物也。\n律推生生。")
        r_def_yi = compile_chinese_sentence("义者，愿也。\n律推义。")

        for label, res in (
            ("raw_s1", r_raw_s1),
            ("raw_omit", r_raw_omit),
            ("wen_yi", r_wen_yi),
            ("wen_ss", r_wen_ss),
            ("def_yi", r_def_yi),
        ):
            with self.subTest(trigger=label):
                self.assertFalse(res.ok, res.diagnostics)
                self.assertEqual(res.status, "REJECTED_FW2")
                self.assertIs(res.kernel_admissible, False)
                self.assertTrue(
                    any(d.code == "E-FW2-SMUGGLE" for d in res.diagnostics),
                    res.diagnostics,
                )

    def test_audit_130_unmapped_yet_wen_prelude_and_unknown_header_token(self) -> None:
        # [P1-3] `[S2 UNMAPPED_YET]` Wen prelude MUST preserve open locus!
        r_unmapped = compile_chinese_sentence("[S2 UNMAPPED_YET] 鲲者，物也。\n甲观鲲。")
        self.assertIs(r_unmapped.has_open_locus, True)
        self.assertEqual(r_unmapped.status, "UNDECIDED_UNMAPPED_YET")
        self.assertIn("鲲", r_unmapped.unmapped_glyphs)
        self.assertIs(r_unmapped.kernel_admissible, False)

        # [P2-6] Unknown Wen prelude header tokens rejected in both Python parser and Rust Op 15.
        self.assertIsNone(parse_wen_prelude_line("[S2 VERB_ACTION BOGUS] 鲲者，物也。"))
        self.assertIsNone(parse_wen_prelude_line("[S2:BOGUS] 鲲者，物也。"))
        r_bad_hdr = compile_chinese_sentence("[S2 VERB_ACTION BOGUS] 鲲者，物也。\n甲观鲲。")
        self.assertFalse(r_bad_hdr.ok)
        self.assertIs(r_bad_hdr.kernel_admissible, False)


class TestOpenLocusPromptsWenRoundtripAndDisambiguationPin(unittest.TestCase):
    """Open-locus prompts, materialize_overlay_to_wen round-trip, and honest disambiguation pin."""

    def test_open_locus_prompts_emitted_deterministically(self) -> None:
        res = compile_chinese_sentence("甲观鲲。")
        self.assertTrue(res.ok)
        self.assertEqual(res.status, "UNDECIDED_UNMAPPED_YET")
        self.assertIs(res.has_open_locus, True)
        self.assertEqual(res.unmapped_glyphs, ("鲲",))
        self.assertEqual(len(res.open_locus_prompts), 1)
        prompt = res.open_locus_prompts[0]
        self.assertEqual(prompt["glyph"], "鲲")
        self.assertEqual(prompt["default_stratum"], "S2")
        self.assertEqual(
            prompt["suggested_categories"],
            ["CARRIER", "PRED", "VERB_ACTION", "DO_INTERVENE", "OBSERVE", "PROPERTY"],
        )
        self.assertEqual(prompt["allowed_strata"], ["S1", "S2", "S3", "U"])
        self.assertEqual(prompt["wen_template"], "鲲者，……也")

    def test_apply_overlay_materialize_to_wen_roundtrip(self) -> None:
        # 1. S2 Carrier round-trip
        e_carrier = OverlayEntry(glyph="鲲", category="CARRIER", stratum="S2")
        r_ov = apply_overlay("甲观鲲。", [e_carrier])
        wen = materialize_overlay_to_wen([e_carrier])
        self.assertIn("鲲者，", wen)
        self.assertIn("也", wen)
        parsed_back = parse_wen_prelude_line(wen)
        self.assertIsNotNone(parsed_back)
        self.assertEqual(parsed_back.glyph, "鲲")
        self.assertEqual(parsed_back.stratum, "S2")
        self.assertEqual(parsed_back.category, "CARRIER")

        r_wen = compile_chinese_sentence(f"{wen}\n甲观鲲。")
        self.assertTrue(r_wen.ok, r_wen.diagnostics)
        self.assertIs(r_wen.has_open_locus, False)
        self.assertEqual(r_wen.unmapped_glyphs, ())
        self.assertEqual(r_wen.expr.taint.stratum, r_ov.expr.taint.stratum)
        self.assertEqual(r_wen.expr.taint.stratum, Stratum.S2)

        # 2. S2 Action round-trip
        e_verb = OverlayEntry(glyph="鲲", category="VERB_ACTION", stratum="S2")
        wen_v = materialize_overlay_to_wen([e_verb])
        r_wen_v = compile_chinese_sentence(f"{wen_v}\n甲鲲乙。")
        self.assertTrue(r_wen_v.ok, r_wen_v.diagnostics)
        self.assertIs(r_wen_v.has_open_locus, False)
        self.assertEqual(r_wen_v.unmapped_glyphs, ())
        self.assertEqual(r_wen_v.expr.taint.stratum, Stratum.S2)

        # 3. S3 Normative Offer round-trip + FW2 smuggling still blocked
        e_s3 = OverlayEntry(glyph="仁", category="CARRIER", stratum="S3", offer_tag="fw2:仁爱")
        wen_s3 = materialize_overlay_to_wen([e_s3])
        r_wen_s3 = compile_chinese_sentence(f"{wen_s3}\n仁。")
        self.assertTrue(r_wen_s3.ok, r_wen_s3.diagnostics)
        self.assertIs(r_wen_s3.has_open_locus, False)
        self.assertEqual(r_wen_s3.expr.taint.stratum, Stratum.S3)
        self.assertIn("fw2:仁爱", r_wen_s3.expr.taint.offers)
        self.assertEqual(r_wen_s3.expr.lean_anchors, ())

        r_wen_s3_smuggle = compile_chinese_sentence(f"{wen_s3}\n律推仁。")
        self.assertFalse(r_wen_s3_smuggle.ok)
        self.assertEqual(r_wen_s3_smuggle.status, "REJECTED_FW2")

    def test_honest_disambiguation_pin_and_pin_not_found(self) -> None:
        base = compile_chinese_sentence("甲观乙与彼")
        self.assertTrue(base.ok)
        self.assertEqual(base.status, "AMBIGUOUS_MULTI_PARSE")
        self.assertGreaterEqual(base.parse_count, 2)
        self.assertEqual(len(base.ambiguities), 2)
        self.assertIsNone(base.pinned_ast_hash)

        h0 = base.ambiguities[0]["ast_hash"]
        h1 = base.ambiguities[1]["ast_hash"]
        self.assertRegex(h0, r"^[0-9a-f]{16}$")
        self.assertRegex(h1, r"^[0-9a-f]{16}$")
        self.assertNotEqual(h0, h1)

        pinned = compile_chinese_sentence("甲观乙与彼", disambiguation_pin=h1)
        self.assertTrue(pinned.ok, pinned.diagnostics)
        self.assertEqual(pinned.pinned_ast_hash, h1)
        # Zero silent collapse: status, parse_count, and full alternatives remain intact!
        self.assertEqual(pinned.status, "AMBIGUOUS_MULTI_PARSE")
        self.assertGreaterEqual(pinned.parse_count, 2)
        self.assertEqual(len(pinned.ambiguities), 2)
        self.assertEqual(pinned.clause_structure, base.ambiguities[1]["clause_structure"])
        self.assertNotEqual(pinned.clause_structure, base.ambiguities[0]["clause_structure"])

        missing = compile_chinese_sentence("甲观乙与彼", disambiguation_pin="00000000deadbeef")
        self.assertIsNone(missing.pinned_ast_hash)
        self.assertTrue(
            any(d.code == "E-PIN-NOT-FOUND" for d in missing.diagnostics),
            missing.diagnostics,
        )
        self.assertEqual(missing.status, "AMBIGUOUS_MULTI_PARSE")


class TestLspCodeActionQuickFixes(unittest.TestCase):
    """LSP `textDocument/codeAction` quick-fixes for OPEN_LOCUS and AMBIGUOUS_MULTI_PARSE."""

    def test_code_action_open_locus_quickfix_and_apply_roundtrip(self) -> None:
        uri = "file:///tmp/open-locus-fix.zh"
        initial_text = "甲观鲲。\n"
        stream = b"".join([
            _req(1, "initialize", {"capabilities": {}}),
            _notif("initialized", {}),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": uri, "languageId": "daoli", "version": 1, "text": initial_text},
            }),
            _req(2, "textDocument/codeAction", {
                "textDocument": {"uri": uri},
                "range": {"start": {"line": 0, "character": 2}, "end": {"line": 0, "character": 3}},
                "context": {
                    "diagnostics": [
                        {
                            "range": {"start": {"line": 0, "character": 2}, "end": {"line": 0, "character": 3}},
                            "severity": SEVERITY_INFORMATION,
                            "code": "RULE2-UNMAPPED-YET",
                            "message": "Rule 2 依然未知 (鲲)",
                        }
                    ]
                },
            }),
            _req(3, "shutdown"),
            _notif("exit"),
        ])
        _, msgs = _run_session(stream)
        by_id = _responses_by_id(msgs)

        # Preserve LSP 0.2.0 version & exact 13 exports while advertising codeActionProvider
        init_res = by_id[1]["result"]
        self.assertEqual(SERVER_NAME, "daoli-lsp")
        self.assertEqual(SERVER_VERSION, "0.2.0")
        self.assertIs(init_res["capabilities"]["codeActionProvider"], True)
        self.assertEqual(len(daoli_lsp.__all__), 13)

        actions = by_id[2]["result"]
        self.assertEqual(len(actions), 3, actions)
        titles = [a["title"] for a in actions]
        self.assertTrue(any("S2 Carrier" in t for t in titles), titles)
        self.assertTrue(any("S2 Action" in t for t in titles), titles)
        self.assertTrue(any("S3 Normative Offer" in t for t in titles), titles)

        for action in actions:
            self.assertEqual(action["kind"], "quickfix")
            self.assertIn(uri, action["edit"]["changes"])

        # Apply the S2 Carrier quick-fix and verify RULE2-UNMAPPED-YET clears!
        s2_carrier_action = next(a for a in actions if "S2 Carrier" in a["title"])
        patched_text = _apply_lsp_edits(initial_text, s2_carrier_action["edit"]["changes"][uri])
        self.assertIn("[S2 CARRIER] 鲲者，物也。", patched_text)

        stream2 = b"".join([
            _req(1, "initialize", {"capabilities": {}}),
            _notif("initialized", {}),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": uri, "languageId": "daoli", "version": 2, "text": patched_text},
            }),
            _req(2, "shutdown"),
            _notif("exit"),
        ])
        _, msgs2 = _run_session(stream2)
        diags2 = _published_diags(msgs2)[0]["diagnostics"]
        self.assertEqual(diags2, [], diags2)

        # Apply S3 Normative Offer quick-fix on `律推鲲。` -> FW2 catches S1->S3 smuggling!
        s3_action = next(a for a in actions if "S3 Normative Offer" in a["title"])
        smuggle_text = _apply_lsp_edits("律推鲲。\n", s3_action["edit"]["changes"][uri])
        stream3 = b"".join([
            _req(1, "initialize", {"capabilities": {}}),
            _notif("initialized", {}),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": uri, "languageId": "daoli", "version": 3, "text": smuggle_text},
            }),
            _req(2, "shutdown"),
            _notif("exit"),
        ])
        _, msgs3 = _run_session(stream3)
        diags3 = _published_diags(msgs3)[0]["diagnostics"]
        self.assertTrue(
            any(d["code"] == "E-FW2-SMUGGLE" and d["severity"] == SEVERITY_ERROR for d in diags3),
            diags3,
        )

    def test_code_action_ambiguous_multi_parse_pins(self) -> None:
        uri = "file:///tmp/ambig.zh"
        stream = b"".join([
            _req(1, "initialize", {"capabilities": {}}),
            _notif("initialized", {}),
            _notif("textDocument/didOpen", {
                "textDocument": {"uri": uri, "languageId": "daoli", "version": 1, "text": "甲观乙与彼。\n"},
            }),
            _req(2, "textDocument/codeAction", {
                "textDocument": {"uri": uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 5}},
                "context": {"diagnostics": []},
            }),
            _req(3, "shutdown"),
            _notif("exit"),
        ])
        _, msgs = _run_session(stream)
        diags = _published_diags(msgs)[0]["diagnostics"]
        self.assertTrue(
            any(d["code"] == "AMBIGUOUS_MULTI_PARSE" for d in diags),
            diags,
        )
        actions = _responses_by_id(msgs)[2]["result"]
        self.assertEqual(len(actions), 2, actions)
        hashes = [a["data"]["ast_hash"] for a in actions]
        self.assertEqual(len(set(hashes)), 2)
        for a in actions:
            self.assertEqual(a["kind"], "quickfix")
            self.assertEqual(a["data"]["kind"], "disambiguation_pin")
            self.assertRegex(a["data"]["ast_hash"], r"^[0-9a-f]{16}$")
            self.assertEqual(a["command"]["command"], "daoli.pinDisambiguation")


class TestInteractiveCodeHygiene(unittest.TestCase):
    """Ensure zero bare `assert` and zero `float` literals in all touched Python files."""

    def test_zero_assert_and_zero_float_literals(self) -> None:
        targets = (
            _REPO_ROOT / "daoli" / "semantic_compiler" / "interactive.py",
            _REPO_ROOT / "daoli" / "semantic_compiler" / "parser.py",
            _REPO_ROOT / "daoli" / "lsp.py",
            Path(__file__).resolve(),
        )
        for path in targets:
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
