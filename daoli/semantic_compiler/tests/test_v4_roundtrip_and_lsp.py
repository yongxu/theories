"""`PRC8 v4` tests: `daoli-cgg` WASM Op 12 kernel roundtrip and the `daoli lsp` server.

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO `assert` statements, ZERO `float`
literals; every JSON payload this file reads is parsed with
`parse_float=Fraction`). Covers:
  1. `TestV4CggWasmOp12Roundtrip`: `SemExpr` -> `cgg-wall3-v1` wire ->
     `daoli_cgg_wasm.wasm` Op 12 (Rust Firewall 2 re-check, Rule 2, `[U]`
     isolation, `daoli-kernel` DCERT) through `verify_expr_via_cgg_wasm` and
     the Python/Rust `differential_check_cgg_wasm`, plus
     `tools/daoli.py zh-compile --verify-kernel` exit codes (0 verified, 4 FW2).
  1b. `TestV5VerbSchemaWasmOp13Roundtrip`: `VerbSchema` -> `cgg-wall3-v1` spec
     -> `daoli_cgg_wasm.wasm` Op 13 (neutral `抓`/`推`, live `X者，Y也` `遮`/`夺`,
     exact `"p/q"` `DeltaAttr`, anchored `S3`/`U` Firewall 2 rejection, `[U]`
     isolation, Rule 2 open slots) through `verify_verb_schema_via_cgg_wasm` and
     `differential_check_verb_schema_wasm`, and Op 12's intermediate
     `cgg_checker` passing on valid `S1` sentences (`若开，则流。`, `外推则坠。`).
  2. `TestV4DaoliLspJsonRpc`: the JSON-RPC 2.0 lifecycle of `DaoliLspServer`
     in memory and over `tools/daoli.py lsp --stdio`: `-32002` before
     `initialize`, capabilities, diagnostics (FW2 Error, Rule 2 `依然未知`
     Information, document-local `X者，Y也` definitions not flagged), hover,
     document symbols, `didChange` / `didClose`, `-32601`, `-32700`,
     `shutdown` + `exit`.
  3. `TestV4CodeHygiene`: zero `assert` / zero `float` literals across the v4
     modules and this file; `evaluator.py` keeps zero non-docstring CJK
     literals and no `_collect_text`.
"""
from __future__ import annotations

import ast
import io
import json
import re
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

from daoli.lsp import (
    METHOD_NOT_FOUND,
    PARSE_ERROR,
    SERVER_NOT_INITIALIZED,
    SEVERITY_ERROR,
    SEVERITY_INFORMATION,
    SEVERITY_WARNING,
    SYMBOL_KIND_FUNCTION,
    SYMBOL_KIND_VARIABLE,
    DaoliLspServer,
    Position,
    TextDocument,
    analyze_document,
    split_sentences,
)
from daoli.semantic_compiler import differential_check_cgg_wasm, verify_expr_via_cgg_wasm
from daoli.semantic_compiler.algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    make_carrier,
    make_implies,
    make_meta_quote,
)
from daoli.semantic_compiler.bridge_cgg import (
    collect_verb_schema_unmapped_slots,
    differential_check_verb_schema_wasm,
    verb_schema_to_cgg_spec,
    verify_verb_schema_via_cgg_wasm,
)
from daoli.semantic_compiler.evaluator import define_verb_from_chinese
from daoli.semantic_compiler.parser import compile_chinese_sentence
from daoli.semantic_compiler.verb_schemas import (
    AddEdge,
    DeltaAttr,
    Precondition,
    VerbSchema,
    get_verb_schema,
)

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
_TOOLS_DAOLI: Path = _REPO_ROOT / "tools" / "daoli.py"
_PKG_ROOT: Path = _REPO_ROOT / "daoli" / "semantic_compiler"
_CJK_RE = re.compile(r"[一-鿿]")
_SUBPROCESS_TIMEOUT_SECONDS: int = 600

_ENVIRONMENT_STATUSES: frozenset[str] = frozenset({"WASM_UNAVAILABLE", "BRIDGE_ERROR"})


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def _loads_exact(text: str | bytes) -> Any:
    """`json.loads` with exact rationals (`Fraction`) and non-finite constants rejected."""
    if isinstance(text, bytes):
        text = text.decode("utf-8")
    return json.loads(text, parse_float=Fraction, parse_constant=_reject_nonfinite)


# ---------------------------------------------------------------------------
# 1. `daoli-cgg` WASM Op 12 roundtrip
# ---------------------------------------------------------------------------


class TestV4CggWasmOp12Roundtrip(unittest.TestCase):
    """`SemExpr` wire through `daoli_cgg_wasm.wasm` Op 12, diffed against the Python verdict."""

    def _diff(self, expr: SemExpr) -> dict[str, Any]:
        diff = differential_check_cgg_wasm(expr)
        wasm = diff["wasm_result"]
        self.assertTrue(
            diff["wasm_available"],
            f"daoli-cgg WASM unavailable (environment, not a verdict): {wasm.get('error')}",
        )
        self.assertEqual(diff["mismatches"], [], diff)
        self.assertIs(diff["agree"], True, diff)
        self.assertEqual(diff["overall_certification"], OVERALL_CERTIFICATION)
        return diff

    def _verify(self, expr: SemExpr) -> dict[str, Any]:
        res = verify_expr_via_cgg_wasm(expr)
        self.assertNotIn(res.get("status"), _ENVIRONMENT_STATUSES, res.get("error"))
        self.assertEqual(res["engine"], "daoli-cgg-wasm op 12")
        self.assertEqual(res["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        return res

    def test_clean_s1_sentence_kernel_verified(self) -> None:
        compiled = compile_chinese_sentence("外推则坠。")
        self.assertTrue(compiled.ok, compiled.diagnostics)
        self.assertIs(compiled.expr.taint.stratum, Stratum.S1)
        self.assertEqual(tuple(compiled.unmapped_glyphs), ())

        res = self._verify(compiled.expr)
        self.assertEqual(res["status"], "SHAPE_AND_TAINT_CHECKED", res)
        self.assertIs(res["kernel_verified"], True)
        self.assertIs(res["ok"], True)
        self.assertIs(res["python_wire_ok"], True)
        self.assertEqual(res["error_codes"], [])
        self.assertIsInstance(res["dcert_len"], int)
        self.assertGreater(res["dcert_len"], 0)
        self.assertIsInstance(res["const_ids"], list)
        self.assertGreater(len(res["const_ids"]), 0)
        for const_id in res["const_ids"]:
            with self.subTest(const_id=const_id):
                self.assertIsInstance(const_id, int)
                self.assertGreaterEqual(const_id, 1)
                self.assertLessEqual(const_id, 23)
        self.assertEqual(res["stratum"], "S1")

        diff = self._diff(compiled.expr)
        self.assertEqual(diff["python_verdict"]["status"], "KERNEL_ADMISSIBLE")
        self.assertEqual(diff["wasm_result"]["status"], "SHAPE_AND_TAINT_CHECKED")

    def test_clean_s2_window_kernel_verified(self) -> None:
        compiled = compile_chinese_sentence("道可道，非常道。")
        self.assertTrue(compiled.ok, compiled.diagnostics)
        self.assertIs(compiled.expr.kind, OperatorKind.FW1_WINDOW)

        res = self._verify(compiled.expr)
        self.assertEqual(res["status"], "SHAPE_AND_TAINT_CHECKED", res)
        self.assertIs(res["kernel_verified"], True)
        self.assertGreater(res["dcert_len"], 0)

        diff = self._diff(compiled.expr)
        self.assertEqual(diff["wasm_result"]["status"], "SHAPE_AND_TAINT_CHECKED")

    def test_clean_s3_negative_denial(self) -> None:
        denial = SemExpr(
            OperatorKind.NOT,
            "deny",
            taint=Taint(stratum=Stratum.S3),
            args=(SemExpr(OperatorKind.PRED, "law", taint=Taint.clean_s1()),),
            meta=(("is_denial", True),),
        )
        self.assertEqual(denial.lean_anchors, ())
        diff = self._diff(denial)
        py = diff["python_verdict"]
        wasm = diff["wasm_result"]
        self.assertTrue(py["ok"], py)
        self.assertEqual(wasm["status"], py["expected_wasm_status"])
        if py["status"] == "KERNEL_ADMISSIBLE":
            self.assertEqual(wasm["status"], "SHAPE_AND_TAINT_CHECKED")
            self.assertIs(wasm["kernel_verified"], True)
        self.assertEqual(wasm["stratum"], "S3")
        self.assertEqual(wasm["lean_anchors"], [])

    def test_fw2_s1_to_s3_smuggle_rejected(self) -> None:
        law = make_carrier("律", taint=Taint.clean_s1())
        ought = make_carrier("义", taint=Taint.s3("ought"))
        joined_smuggle = make_implies(law, ought)
        s1_smuggle = SemExpr(
            kind=OperatorKind.IMPLIES,
            label="s1_smuggle",
            args=(law, ought),
            roles=(("antecedent", law), ("consequent", ought)),
            taint=Taint.clean_s1(),
        )
        for name, expr in (("joined", joined_smuggle), ("inside_s1", s1_smuggle)):
            with self.subTest(case=name):
                res = self._verify(expr)
                self.assertIs(res["ok"], False)
                self.assertEqual(res["status"], "REJECTED_FW2")
                self.assertIs(res["kernel_verified"], False)
                self.assertEqual(res["error"]["code"], "E-CGG-FW2-TAINT")
                self.assertIn("E-CGG-FW2-TAINT", res["error_codes"])
                self.assertIs(res["python_wire_ok"], False)

                diff = self._diff(expr)
                self.assertEqual(diff["python_verdict"]["status"], "REJECTED_FW2")

    def test_reading_u_root_and_u_import_rejected(self) -> None:
        quote = make_meta_quote("道可道")
        res_u = self._verify(quote)
        self.assertEqual(res_u["status"], "REJECTED_READING_U")
        self.assertIs(res_u["ok"], False)
        self.assertIs(res_u["kernel_verified"], False)
        self.assertEqual(res_u["error_codes"], ["E-CGG-FW2-TAINT"])
        diff_u = self._diff(quote)
        self.assertEqual(diff_u["python_verdict"]["status"], "REJECTED_READING_U")

        leaked = SemExpr(
            kind=OperatorKind.AND,
            label="u_leak",
            args=(make_carrier("律"), make_meta_quote("q")),
            taint=Taint.clean_s1(),
        )
        res_leak = self._verify(leaked)
        self.assertEqual(res_leak["status"], "REJECTED_FW2")
        self.assertIs(res_leak["ok"], False)
        self.assertIs(res_leak["kernel_verified"], False)
        self.assertIn("E-CGG-FW2-TAINT", res_leak["error_codes"])
        diff_leak = self._diff(leaked)
        self.assertEqual(diff_leak["python_verdict"]["status"], "REJECTED_FW2")
        self.assertIn(
            "E-READ-IMPORT",
            {e["python_code"] for e in diff_leak["python_verdict"]["errors"]},
        )

    def test_rule2_unmapped_yet_stays_undecided(self) -> None:
        for sentence in ("如。", "如是观之。"):
            with self.subTest(sentence=sentence):
                compiled = compile_chinese_sentence(sentence)
                self.assertTrue(compiled.ok, compiled.diagnostics)
                self.assertIn("如", compiled.unmapped_glyphs)

                res = self._verify(compiled.expr)
                self.assertEqual(res["status"], "UNDECIDED_UNMAPPED_YET", res)
                self.assertIs(res["kernel_verified"], False)
                self.assertIs(res["ok"], True)
                self.assertIn("如", res["unmapped_glyphs"])
                self.assertNotIn("dcert_len", res)
                self.assertIn("依然未知", res["rule2"])

                diff = self._diff(compiled.expr)
                self.assertEqual(diff["python_verdict"]["status"], "UNDECIDED_UNMAPPED_YET")
                self.assertIn("如", diff["python_verdict"]["unmapped_glyphs"])

    def _run_tool(self, args: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, "-B", "-O", str(_TOOLS_DAOLI), *args],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=_SUBPROCESS_TIMEOUT_SECONDS,
            check=False,
        )

    def test_tools_daoli_zh_compile_verify_kernel(self) -> None:
        ok_proc = self._run_tool(["zh-compile", "外推则坠。", "--verify-kernel", "--json"])
        self.assertEqual(ok_proc.returncode, 0, ok_proc.stderr)
        payload = _loads_exact(ok_proc.stdout)
        self.assertEqual(payload["exit_code"], 0)
        self.assertEqual(payload["verdict"], "COMPILED_OK")
        kv = payload["kernel_verification"]
        self.assertEqual(kv["status"], "SHAPE_AND_TAINT_CHECKED", kv)
        self.assertIs(kv["kernel_verified"], True)
        self.assertIs(kv["python_agree"], True)
        self.assertEqual(kv["differential_mismatches"], [])
        self.assertEqual(kv["overall_certification"], OVERALL_CERTIFICATION)

        fw2_proc = self._run_tool(["zh-compile", "律推义。", "--verify-kernel", "--json"])
        self.assertEqual(fw2_proc.returncode, 4, fw2_proc.stderr)
        fw2_payload = _loads_exact(fw2_proc.stdout)
        self.assertEqual(fw2_payload["exit_code"], 4)
        self.assertIs(fw2_payload["ok"], False)
        self.assertEqual(fw2_payload["verdict"], "FIREWALL_BLOCKED")
        self.assertIn("kernel_verification", fw2_payload)
        self.assertIs(fw2_payload["kernel_verification"]["ok"], False)
        self.assertIs(fw2_payload["kernel_verification"]["kernel_verified"], False)


# ---------------------------------------------------------------------------
# 1b. `daoli-cgg` WASM Op 13: `VerbSchema` spec roundtrip
# ---------------------------------------------------------------------------

_ZHE_LINE = "遮者，使彼以为开而实闭也。"
_DUO_LINE = "夺者，使彼失其物也。"


class TestV5VerbSchemaWasmOp13Roundtrip(unittest.TestCase):
    """`VerbSchema` specs through `daoli_cgg_wasm.wasm` Op 13, diffed against the Python verdict."""

    def _verify(self, schema_or_spec: Any, **kwargs: Any) -> dict[str, Any]:
        res = verify_verb_schema_via_cgg_wasm(schema_or_spec, **kwargs)
        self.assertNotIn(res.get("status"), _ENVIRONMENT_STATUSES, res.get("error"))
        self.assertEqual(res["engine"], "daoli-cgg-wasm op 13")
        self.assertEqual(res["overall_certification"], OVERALL_CERTIFICATION)
        return res

    def _diff(self, schema: VerbSchema, **kwargs: Any) -> dict[str, Any]:
        diff = differential_check_verb_schema_wasm(schema, **kwargs)
        self.assertTrue(
            diff["wasm_available"],
            f"daoli-cgg WASM unavailable (environment, not a verdict): {diff['wasm_result'].get('error')}",
        )
        self.assertEqual(diff["mismatches"], [], diff)
        self.assertIs(diff["agree"], True, diff)
        self.assertEqual(diff["overall_certification"], OVERALL_CERTIFICATION)
        return diff

    def _assert_verified(self, res: dict[str, Any], schema: VerbSchema, stratum: str = "S1") -> None:
        self.assertEqual(res["status"], "SHAPE_AND_TAINT_CHECKED", res)
        self.assertIs(res["ok"], True)
        self.assertIs(res["kernel_verified"], True)
        self.assertEqual(res["schema_version"], "cgg-wall3-v1")
        self.assertEqual(res["verb"], schema.name)
        self.assertEqual(res["stratum"], stratum)
        self.assertEqual(res["kernel_stratum"], stratum)
        self.assertEqual(res["effect_count"], len(schema.effects))
        self.assertEqual(res["precondition_count"], len(schema.preconditions))
        self.assertEqual(res["root_id"], 34)
        self.assertIsInstance(res["dcert_len"], int)
        self.assertGreater(res["dcert_len"], 6)
        self.assertRegex(res["sha256"], r"^[0-9a-f]{64}$")
        self.assertIs(res["cgg_checker"]["ok"], True, res)
        self.assertEqual(res["cgg_checker"]["error_codes"], [])
        self.assertEqual(res["error_codes"], [])

    def test_neutral_builtin_schemas_kernel_verified(self) -> None:
        for name in ("抓", "推"):
            with self.subTest(verb=name):
                schema = get_verb_schema(name)
                self.assertIsNotNone(schema)
                self.assertEqual(schema.lean_anchors, ())
                res = self._verify(schema)
                self._assert_verified(res, schema)
                self.assertEqual(res["operator_kind"], "VERB_ACTION")
                self.assertEqual(res["const_id"], 4)
                diff = self._diff(schema)
                self.assertEqual(diff["python_verdict"]["status"], "KERNEL_ADMISSIBLE")

        zhua = get_verb_schema("抓")
        spec = verb_schema_to_cgg_spec(zhua)
        self.assertEqual(spec["verb"], "抓")
        raw = self._verify(spec)
        wrapped = self._verify({"spec": spec})
        self.assertEqual(raw["status"], "SHAPE_AND_TAINT_CHECKED", raw)
        self.assertEqual(raw["sha256"], wrapped["sha256"])
        lean = self._verify(zhua, export_lean=True)
        self.assertEqual(lean["status"], "SHAPE_AND_TAINT_CHECKED", lean)
        self.assertTrue("lean4" in lean or "lean4_error" in lean, lean)

    def test_live_definition_schemas_kernel_verified(self) -> None:
        for line, name in ((_ZHE_LINE, "遮"), (_DUO_LINE, "夺")):
            schema, registry = define_verb_from_chinese(line)
            self.assertEqual(schema.name, name)
            self.assertEqual(schema.source, "definition")
            self.assertEqual(schema.lean_anchors, ())
            self.assertTrue(schema.effects, schema)
            self.assertIn(name, registry)
            for stratum in (Stratum.S1, Stratum.S2, Stratum.S3):
                with self.subTest(verb=name, stratum=stratum.value):
                    res = self._verify(schema, stratum=stratum)
                    self._assert_verified(res, schema, stratum.value)
                    self._diff(schema, stratum=stratum)

    def test_exact_rational_delta_attr(self) -> None:
        schema = VerbSchema(
            name="挪",
            roles=("agent", "target"),
            preconditions=(Precondition("attr", "$target", "pos", Fraction(7, 3)),),
            effects=(
                DeltaAttr("$target", "pos", delta=Fraction(1, 2)),
                AddEdge("acted_on", "$agent", "$target"),
            ),
            summary_zh="exact rational displacement",
            source="test",
        )
        spec = verb_schema_to_cgg_spec(schema)
        self.assertEqual(spec["effects"][0]["delta"], "1/2")
        self.assertEqual(spec["preconditions"][0]["target_or_value"], "7/3")
        res = self._verify(schema)
        self._assert_verified(res, schema)
        self._diff(schema)

        # A hand-built mapping carrying an exact `Fraction` is normalized to "p/q".
        hand = dict(spec)
        hand["effects"] = [dict(spec["effects"][0], delta=Fraction(-7, 3)), spec["effects"][1]]
        self.assertEqual(self._verify(hand)["status"], "SHAPE_AND_TAINT_CHECKED")

        # Invalid rationals are wire syntax errors in Rust (never coerced to a float).
        for bad in ("1/0", "0.5", "1/2/3", "x/2"):
            with self.subTest(delta=bad):
                broken = dict(spec)
                broken["effects"] = [dict(spec["effects"][0], delta=bad)]
                res_bad = self._verify(broken)
                self.assertEqual(res_bad["status"], "WIRE_ERROR", res_bad)
                self.assertIs(res_bad["ok"], False)
                self.assertIs(res_bad["kernel_verified"], False)
                self.assertEqual(res_bad["error_codes"], ["E-CGG-SYNTAX"])

    def test_anchored_s3_and_u_rejected_by_firewall2(self) -> None:
        zhi = get_verb_schema("指")
        self.assertTrue(zhi.lean_anchors)
        for stratum in (Stratum.S3, Stratum.U):
            with self.subTest(stratum=stratum.value):
                with self.assertRaises(FirewallError) as ctx:
                    verb_schema_to_cgg_spec(zhi, stratum=stratum)
                self.assertEqual(ctx.exception.code, "E-FW2-SMUGGLE")

                res = self._verify(zhi, stratum=stratum)
                self.assertEqual(res["status"], "REJECTED_FW2", res)
                self.assertIs(res["ok"], False)
                self.assertIs(res["kernel_verified"], False)
                self.assertEqual(res["error_codes"], ["E-CGG-FW2-TAINT"])
                self.assertEqual(res["errors"][0]["python_code"], "E-FW2-SMUGGLE")
                self.assertEqual(
                    res["errors"][0]["message"],
                    f"E-FW2-SMUGGLE: Stratum {stratum.value} VerbSchema '指' cannot declare lean_anchors",
                )
                self.assertNotIn("dcert_len", res)
                diff = self._diff(zhi, stratum=stratum)
                self.assertEqual(diff["python_verdict"]["status"], "REJECTED_FW2")

        # The same anchors on an S1 observation are admissible: OBSERVE -> K4.ContextEq.
        res_s1 = self._verify(zhi)
        self._assert_verified(res_s1, zhi)
        self.assertEqual(res_s1["operator_kind"], "OBSERVE")
        self.assertEqual(res_s1["const_id"], 13)
        self.assertEqual(res_s1["lean_anchors"], list(zhi.lean_anchors))

    def test_reading_u_schema_rejected(self) -> None:
        zhua = get_verb_schema("抓")
        self.assertFalse(verb_schema_to_cgg_spec(zhua, stratum=Stratum.U)["kernel_admissible"])
        zhe, _ = define_verb_from_chinese(_ZHE_LINE)
        for schema in (zhua, zhe):
            with self.subTest(verb=schema.name):
                res = self._verify(schema, stratum=Stratum.U)
                self.assertEqual(res["status"], "REJECTED_READING_U", res)
                self.assertIs(res["ok"], False)
                self.assertIs(res["kernel_verified"], False)
                self.assertEqual(res["error_codes"], ["E-CGG-FW2-TAINT"])
                self.assertNotIn("dcert_len", res)
                diff = self._diff(schema, stratum=Stratum.U)
                self.assertEqual(diff["python_verdict"]["status"], "REJECTED_READING_U")

    def test_rule2_unmapped_slots_stay_undecided(self) -> None:
        schema = VerbSchema(
            name="攫",
            roles=("agent", "依然未知"),
            preconditions=(),
            effects=(AddEdge("held_by", "依然未知", "$agent"),),
            source="test",
        )
        expected = ["roles[1]", "effects[0].src"]
        self.assertEqual(collect_verb_schema_unmapped_slots(verb_schema_to_cgg_spec(schema)), expected)
        res = self._verify(schema)
        self.assertEqual(res["status"], "UNDECIDED_UNMAPPED_YET", res)
        self.assertIs(res["ok"], True)
        self.assertIs(res["kernel_verified"], False)
        self.assertEqual(res["unmapped_slots"], expected)
        self.assertIn("依然未知", res["rule2"])
        self.assertNotIn("dcert_len", res)
        diff = self._diff(schema)
        self.assertEqual(diff["python_verdict"]["status"], "UNDECIDED_UNMAPPED_YET")
        self.assertEqual(diff["python_verdict"]["unmapped_slots"], expected)

    def test_op12_cgg_checker_ok_on_valid_s1_s2_sentences(self) -> None:
        for sentence in ("若开，则流。", "外推则坠。"):
            with self.subTest(sentence=sentence):
                compiled = compile_chinese_sentence(sentence)
                self.assertTrue(compiled.ok, compiled.diagnostics)
                self.assertIn(compiled.expr.taint.stratum, (Stratum.S1, Stratum.S2))
                res = verify_expr_via_cgg_wasm(compiled.expr)
                self.assertNotIn(res.get("status"), _ENVIRONMENT_STATUSES, res.get("error"))
                self.assertEqual(res["status"], "SHAPE_AND_TAINT_CHECKED", res)
                self.assertIs(res["kernel_verified"], True)
                self.assertIs(res["cgg_checker"]["ok"], True, res)
                self.assertEqual(res["cgg_checker"]["error_codes"], [])


# ---------------------------------------------------------------------------
# 2. `daoli lsp`: JSON-RPC 2.0 over LSP framing
# ---------------------------------------------------------------------------

_URI = "file:///tmp/prc8-v4-lsp-doc.zh"
_DEF_LINE = "遮者，使彼以为开而实闭也。"
_CLAIM_LINE = "若甲遮彼，则彼以为开而实闭。"
_DOC_TEXT = f"{_DEF_LINE}\n{_CLAIM_LINE}\n当。\n鲲。\n"
_CHANGED_TEXT = f"{_DEF_LINE}\n{_CLAIM_LINE}\n鲲。\n"
_MALFORMED_FRAME = b"Content-Length: abc\r\n\r\n"

# Request ids
_ID_PRE_INIT = 1
_ID_INIT = 2
_ID_HOVER_CLAIM = 3
_ID_HOVER_CLAIM_VERB = 4
_ID_HOVER_DEF = 5
_ID_SYMBOLS = 6
_ID_UNKNOWN = 7
_ID_SHUTDOWN = 8
_ID_AFTER_SHUTDOWN = 9


def _frame(payload: dict[str, Any]) -> bytes:
    body = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body


def _request(msg_id: int, method: str, params: dict[str, Any] | None = None) -> bytes:
    payload: dict[str, Any] = {"jsonrpc": "2.0", "id": msg_id, "method": method}
    if params is not None:
        payload["params"] = params
    return _frame(payload)


def _notification(method: str, params: dict[str, Any] | None = None) -> bytes:
    payload: dict[str, Any] = {"jsonrpc": "2.0", "method": method}
    if params is not None:
        payload["params"] = params
    return _frame(payload)


def _parse_frames(raw: bytes) -> list[dict[str, Any]]:
    """Split a server output stream into decoded JSON-RPC messages (exact rationals)."""
    out: list[dict[str, Any]] = []
    pos = 0
    while pos < len(raw):
        sep = raw.find(b"\r\n\r\n", pos)
        if sep < 0:
            raise ValueError(f"Trailing bytes without a header terminator at {pos}")
        length: int | None = None
        for line in raw[pos:sep].decode("ascii").split("\r\n"):
            name, _, value = line.partition(":")
            if name.strip().lower() == "content-length":
                length = int(value.strip())
        if length is None:
            raise ValueError("Server frame without Content-Length")
        start = sep + 4
        body = raw[start:start + length]
        if len(body) != length:
            raise ValueError("Server frame body shorter than its Content-Length")
        msg = _loads_exact(body)
        if not isinstance(msg, dict):
            raise ValueError("Server frame is not a JSON object")
        out.append(msg)
        pos = start + length
    return out


def _session_input() -> bytes:
    """The full client side of one LSP session, ending in `shutdown` + `exit`."""
    claim_end = len(_CLAIM_LINE) - 1
    claim_verb = _CLAIM_LINE.index("遮")
    td = {"uri": _URI}
    return b"".join([
        _request(_ID_PRE_INIT, "textDocument/hover", {
            "textDocument": td,
            "position": {"line": 1, "character": 0},
        }),
        _request(_ID_INIT, "initialize", {"processId": None, "rootUri": None, "capabilities": {}}),
        _notification("initialized", {}),
        _notification("textDocument/didOpen", {
            "textDocument": {"uri": _URI, "languageId": "zh", "version": 1, "text": _DOC_TEXT},
        }),
        _request(_ID_HOVER_CLAIM, "textDocument/hover", {
            "textDocument": td,
            "position": {"line": 1, "character": claim_end},
        }),
        _request(_ID_HOVER_CLAIM_VERB, "textDocument/hover", {
            "textDocument": td,
            "position": {"line": 1, "character": claim_verb},
        }),
        _request(_ID_HOVER_DEF, "textDocument/hover", {
            "textDocument": td,
            "position": {"line": 0, "character": 0},
        }),
        _request(_ID_SYMBOLS, "textDocument/documentSymbol", {"textDocument": td}),
        _request(_ID_UNKNOWN, "textDocument/noSuchMethod", {"textDocument": td}),
        _MALFORMED_FRAME,
        _notification("textDocument/didChange", {
            "textDocument": {"uri": _URI, "version": 2},
            "contentChanges": [{"text": _CHANGED_TEXT}],
        }),
        _notification("textDocument/didClose", {"textDocument": td}),
        _request(_ID_SHUTDOWN, "shutdown"),
        _request(_ID_AFTER_SHUTDOWN, "textDocument/documentSymbol", {"textDocument": td}),
        _notification("exit"),
    ])


class TestV4DaoliLspJsonRpc(unittest.TestCase):
    """`DaoliLspServer` lifecycle, diagnostics, hover, symbols, and error codes."""

    def _responses(self, messages: list[dict[str, Any]]) -> dict[Any, dict[str, Any]]:
        by_id: dict[Any, dict[str, Any]] = {}
        for msg in messages:
            self.assertEqual(msg.get("jsonrpc"), "2.0", msg)
            if "method" not in msg and msg.get("id") is not None:
                self.assertNotIn(msg["id"], by_id, f"duplicate response id {msg['id']}")
                by_id[msg["id"]] = msg
        return by_id

    def _published(self, messages: list[dict[str, Any]]) -> list[dict[str, Any]]:
        return [
            msg["params"]
            for msg in messages
            if msg.get("method") == "textDocument/publishDiagnostics"
        ]

    def _check_session(self, messages: list[dict[str, Any]]) -> None:
        by_id = self._responses(messages)

        # Lifecycle: a request before `initialize` is refused with -32002
        self.assertEqual(by_id[_ID_PRE_INIT]["error"]["code"], SERVER_NOT_INITIALIZED)
        self.assertEqual(SERVER_NOT_INITIALIZED, -32002)

        init = by_id[_ID_INIT]["result"]
        caps = init["capabilities"]
        self.assertIs(caps["hoverProvider"], True)
        self.assertIs(caps["documentSymbolProvider"], True)
        self.assertEqual(caps["positionEncoding"], "utf-16")
        self.assertEqual(caps["textDocumentSync"], 1)
        self.assertEqual(init["serverInfo"]["name"], "daoli-lsp")

        published = self._published(messages)
        self.assertEqual(len(published), 3, published)
        opened, changed, closed = published

        # didOpen diagnostics
        self.assertEqual(opened["uri"], _URI)
        self.assertEqual(opened["version"], 1)
        diags = opened["diagnostics"]
        for diag in diags:
            self.assertEqual(diag["source"], "daoli")
        dual = [d for d in diags if d["code"] == "OPEN-LOCUS-MULTI-FIBER"]
        self.assertEqual(len(dual), 1, diags)
        self.assertIn(dual[0]["severity"], (SEVERITY_WARNING, SEVERITY_INFORMATION))
        self.assertNotEqual(dual[0]["severity"], SEVERITY_ERROR)
        self.assertEqual(dual[0]["range"]["start"]["line"], 2)
        self.assertIn("当@即", dual[0]["message"])

        # True FW2 smuggling still emits Error severity 1
        smuggle_analysis = analyze_document("律推义。\n")
        smuggle_diags = smuggle_analysis.sentences[0].diagnostics
        self.assertTrue(
            any(d.code == "E-FW2-SMUGGLE" and d.severity == SEVERITY_ERROR for d in smuggle_diags),
            smuggle_diags,
        )

        rule2 = [d for d in diags if d["code"] == "RULE2-UNMAPPED-YET"]
        kun = [d for d in rule2 if "鲲" in d["message"]]
        self.assertEqual(len(kun), 1, diags)
        self.assertEqual(kun[0]["severity"], SEVERITY_INFORMATION)
        self.assertEqual(kun[0]["severity"], 3)
        self.assertEqual(kun[0]["range"]["start"], {"line": 3, "character": 0})
        self.assertEqual(kun[0]["range"]["end"], {"line": 3, "character": 1})
        self.assertIn("依然未知", kun[0]["message"])
        self.assertIn("Rule 2", kun[0]["message"])
        self.assertNotIn("deadwood", kun[0]["message"])

        # `遮` is defined in the same document: never flagged as unknown
        self.assertEqual([d for d in diags if "遮" in d["message"]], [])
        self.assertEqual(
            [d for d in diags if d["range"]["start"]["line"] in (0, 1) and d["severity"] == SEVERITY_ERROR],
            [],
        )

        # Hover on the S1 claim (sentence-level)
        hover_claim = by_id[_ID_HOVER_CLAIM]["result"]
        self.assertEqual(hover_claim["contents"]["kind"], "markdown")
        md_claim = hover_claim["contents"]["value"]
        self.assertIn(_CLAIM_LINE, md_claim)
        self.assertIn("Sentence stratum: `S1`", md_claim)
        self.assertIn("`OperatorKind.", md_claim)
        self.assertIn("ConstId", md_claim)
        self.assertIn("**3 · Verb schema**", md_claim)
        self.assertIn("**4 · Rule 2 & gloss**", md_claim)
        self.assertIn("依然未知", md_claim)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", md_claim)
        self.assertEqual(hover_claim["range"]["start"]["line"], 1)

        # Hover on the document-defined verb inside the claim
        hover_verb = by_id[_ID_HOVER_CLAIM_VERB]["result"]
        md_verb = hover_verb["contents"]["value"]
        self.assertIn("`OperatorKind.", md_verb)
        self.assertIn("ConstId", md_verb)
        self.assertIn("definition `X者，Y也` at line 1", md_verb)
        self.assertIn("- Effects:", md_verb)
        self.assertIn("**4 · Rule 2 & gloss**", md_verb)
        self.assertEqual(
            hover_verb["range"],
            {
                "start": {"line": 1, "character": _CLAIM_LINE.index("遮")},
                "end": {"line": 1, "character": _CLAIM_LINE.index("遮") + 1},
            },
        )

        # Hover on the definition itself
        md_def = by_id[_ID_HOVER_DEF]["result"]["contents"]["value"]
        self.assertIn(_DEF_LINE, md_def)
        self.assertIn("**1 · Register & stratum**", md_def)
        self.assertIn("**3 · Verb schema**", md_def)
        self.assertIn("`OperatorKind.", md_def)

        # Document symbols: Function (12) for `X者，Y也`, Variable (13) for claims
        symbols = by_id[_ID_SYMBOLS]["result"]
        self.assertEqual([s["kind"] for s in symbols], [12, 13, 13, 13], symbols)
        self.assertEqual(symbols[0]["kind"], SYMBOL_KIND_FUNCTION)
        self.assertEqual(symbols[0]["name"], "遮")
        self.assertIn("VerbSchema", symbols[0]["detail"])
        self.assertEqual(symbols[0]["selectionRange"]["start"], {"line": 0, "character": 0})
        self.assertEqual(symbols[1]["kind"], SYMBOL_KIND_VARIABLE)
        self.assertEqual(symbols[1]["name"], _CLAIM_LINE)
        self.assertIn("[S1]", symbols[1]["detail"])
        self.assertEqual(symbols[2]["name"], "当。")
        self.assertEqual(symbols[3]["name"], "鲲。")

        # Unknown method and malformed framing
        self.assertEqual(by_id[_ID_UNKNOWN]["error"]["code"], METHOD_NOT_FOUND)
        self.assertEqual(METHOD_NOT_FOUND, -32601)
        parse_errors = [
            msg for msg in messages
            if msg.get("id") is None and "error" in msg and "method" not in msg
        ]
        self.assertEqual(len(parse_errors), 1, parse_errors)
        self.assertEqual(parse_errors[0]["error"]["code"], PARSE_ERROR)
        self.assertEqual(PARSE_ERROR, -32700)
        self.assertIn("Content-Length", parse_errors[0]["error"]["message"])

        # didChange re-publishes: `当` removed, `鲲` (now line 2) still 依然未知
        self.assertEqual(changed["uri"], _URI)
        self.assertEqual(changed["version"], 2)
        changed_diags = changed["diagnostics"]
        self.assertEqual([d for d in changed_diags if d["code"] == "OPEN-LOCUS-MULTI-FIBER"], [])
        changed_kun = [
            d for d in changed_diags
            if d["code"] == "RULE2-UNMAPPED-YET" and "鲲" in d["message"]
        ]
        self.assertEqual(len(changed_kun), 1, changed_diags)
        self.assertEqual(changed_kun[0]["range"]["start"]["line"], 2)

        # didClose clears
        self.assertEqual(closed, {"uri": _URI, "diagnostics": []})

        # shutdown answers null; later requests are refused
        self.assertIn("result", by_id[_ID_SHUTDOWN])
        self.assertIsNone(by_id[_ID_SHUTDOWN]["result"])
        self.assertEqual(by_id[_ID_AFTER_SHUTDOWN]["error"]["code"], -32600)

    def test_in_memory_session(self) -> None:
        outstream = io.BytesIO()
        server = DaoliLspServer(io.BytesIO(_session_input()), outstream)
        code = server.serve()
        self.assertEqual(code, 0)
        self.assertIs(server.exited, True)
        self.assertIs(server.shutdown_requested, True)
        self.assertEqual(server.documents, {})
        self._check_session(_parse_frames(outstream.getvalue()))

    def test_in_memory_without_shutdown_exits_nonzero(self) -> None:
        stream = b"".join([
            _request(_ID_INIT, "initialize", {"capabilities": {}}),
            _notification("initialized", {}),
            _notification("exit"),
        ])
        server = DaoliLspServer(io.BytesIO(stream), io.BytesIO())
        self.assertEqual(server.serve(), 1)

    def test_stdio_subprocess_session(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(_TOOLS_DAOLI), "lsp", "--stdio"],
            cwd=str(_REPO_ROOT),
            input=_session_input(),
            capture_output=True,
            timeout=_SUBPROCESS_TIMEOUT_SECONDS,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", "replace"))
        self._check_session(_parse_frames(proc.stdout))

    def test_utf16_positions_and_sentence_split(self) -> None:
        # U+20000 is outside the BMP: two UTF-16 code units, one Python character
        doc = TextDocument(_URI, "\U00020000鲲。\n当。")
        self.assertEqual(doc.offset_to_position(1), Position(0, 2))
        self.assertEqual(doc.position_to_offset(Position(0, 2)), 1)
        self.assertEqual(doc.offset_to_position(4), Position(1, 0))
        spans = split_sentences(_DOC_TEXT)
        self.assertEqual([_DOC_TEXT[s:e] for s, e in spans], [_DEF_LINE, _CLAIM_LINE, "当。", "鲲。"])


# ---------------------------------------------------------------------------
# 3. Code hygiene for the v4 surface
# ---------------------------------------------------------------------------


def _docstring_node_ids(tree: ast.AST) -> set[int]:
    doc_ids: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.body:
                first = node.body[0]
                if (
                    isinstance(first, ast.Expr)
                    and isinstance(first.value, ast.Constant)
                    and isinstance(first.value.value, str)
                ):
                    doc_ids.add(id(first.value))
    return doc_ids


class TestV4CodeHygiene(unittest.TestCase):
    """Zero `assert`, zero `float` literals, and a CJK-free executable `evaluator.py`."""

    def test_zero_assert_and_float_literals(self) -> None:
        paths = (
            _REPO_ROOT / "daoli" / "lsp.py",
            _PKG_ROOT / "bridge_cgg.py",
            _PKG_ROOT / "cli.py",
            _PKG_ROOT / "evaluator.py",
            Path(__file__).resolve(),
        )
        for path in paths:
            with self.subTest(path=path.name):
                self.assertTrue(path.is_file(), str(path))
                tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                floats = [
                    n.lineno
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, float)
                ]
                self.assertEqual(asserts, [], f"{path.name}: assert statements at {asserts}")
                self.assertEqual(floats, [], f"{path.name}: float literals at {floats}")

    def test_evaluator_no_cjk_literals_and_no_collect_text(self) -> None:
        path = _PKG_ROOT / "evaluator.py"
        src = path.read_text(encoding="utf-8")
        self.assertEqual(src.count("_collect_text"), 0)
        tree = ast.parse(src, filename=str(path))
        doc_ids = _docstring_node_ids(tree)
        cjk = [
            node.lineno
            for node in ast.walk(tree)
            if isinstance(node, ast.Constant)
            and isinstance(node.value, str)
            and id(node) not in doc_ids
            and _CJK_RE.search(node.value)
        ]
        self.assertEqual(cjk, [])


if __name__ == "__main__":
    unittest.main()
