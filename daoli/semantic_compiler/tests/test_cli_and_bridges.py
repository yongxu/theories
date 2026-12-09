"""CLI (`zh-compile` / `zh-judge` / `zh-target-b`) and bridge tests for `PRC8 v3`.

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO `assert` statements, ZERO `float`
literals; JSON specs are read with `parse_float=Fraction`). Covers:
  1. The unified CLI through `daoli.daoli_cli.main` in-process and through
     `tools/daoli.py` as a `-B -O` subprocess: schools, live `--define`,
     `--compare-zh-grammar`, built-in and exact-rational JSON situations,
     `--ablate`, `--compare-verbs`, and exit codes (0 hold, 3 refuted,
     4 Firewall 2 blocked, 2 invalid input).
  2. `bridge_zh_grammar`: role-kind / role-slot projections, role alignment,
     and side-by-side comparison, with `daoli/zh_grammar.py` left unmodified.
  3. `bridge_cgg`: `SemExpr` / `VerbSchema` lowering onto the `daoli-cgg` wire,
     ConstId 1..=23 agreement with the Rust `CombinatorSymbol` table,
     `S1`/`S2`/`S3`/`U` strata, `lean_anchors == ()` on `S3`/`U`, Rule 2
     (`依然未知`) preservation, Firewall 2 code mapping, and `Fraction` exactness.
"""
from __future__ import annotations

import contextlib
import hashlib
import io
import json
import re
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

from daoli import zh_grammar as zg
from daoli.daoli_cli import main as daoli_main
from daoli.semantic_compiler import bridge_cgg
from daoli.semantic_compiler.algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    make_carrier,
    make_causative,
    make_fw1_window,
    make_fw2_offer,
    make_implies,
    make_meta_quote,
    make_not,
)
from daoli.semantic_compiler.bridge_cgg import (
    check_cgg_fw2,
    expr_to_cgg_wire,
    map_fw2_error,
    operator_to_combinator,
    verb_schema_to_cgg_spec,
)
from daoli.semantic_compiler.bridge_zh_grammar import (
    CGG11_TO_SEMANTIC_ROLE,
    check_verb_schema_role_alignment,
    compare_zh_grammar_and_semantic_compiler,
    map_zh_grammar_roles,
    role_kind_to_operator_kind,
    role_kind_to_semantic_slot,
)
from daoli.semantic_compiler.cli import load_situation_spec_json, parse_situation_spec_dict
from daoli.semantic_compiler.evaluator import define_verb_from_chinese
from daoli.semantic_compiler.parser import compile_chinese_sentence
from daoli.semantic_compiler.verb_schemas import (
    DeltaAttr,
    Precondition,
    SetAttr,
    VerbSchema,
    get_verb_schema,
)

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
_TOOLS_DAOLI: Path = _REPO_ROOT / "tools" / "daoli.py"
_ZH_GRAMMAR_PATH: Path = _REPO_ROOT / "daoli" / "zh_grammar.py"
_RUST_IR_PATH: Path = _REPO_ROOT / "daoli-wasm" / "cgg" / "daoli-cgg" / "src" / "ir.rs"

# Exact rationals arrive as JSON decimals and must parse to `Fraction`, never `float`.
_THERMO_SPEC_JSON: str = """
{
  "situation": {
    "name": "thermo_static",
    "domain": "thermodynamics",
    "states": [
      {
        "state_id": "t0",
        "entities": ["operator", "valve", "core"],
        "attrs": {
          "valve": {"open": false},
          "core": {"temp": 2.5, "overheat": true, "stable": false}
        }
      }
    ]
  },
  "binding": {
    "entity_map": {"阀": "valve"},
    "pred_map": {
      "热": {"kind": "attr", "subject": "core", "key_or_rel": "temp", "target_or_value": 2, "op": ">"},
      "过热": {"kind": "attr", "subject": "core", "key_or_rel": "overheat", "target_or_value": true},
      "稳": {"kind": "attr", "subject": "core", "key_or_rel": "stable", "target_or_value": true}
    },
    "direction_deltas": {"外": 1.5},
    "active_agent": "operator",
    "active_target": "valve"
  }
}
"""

_NONFINITE_SPEC_JSON: str = """
{"situation": {"states": [{"attrs": {"core": {"temp": NaN}}}]}, "binding": {}}
"""


def _run_cli(argv: list[str]) -> tuple[int, Any]:
    """Run `daoli.daoli_cli.main(argv)` in-process; return `(exit_code, parsed_json_stdout)`."""
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        code = daoli_main(argv)
    return code, json.loads(buf.getvalue())


def _walk_wire(node: dict[str, Any]) -> list[dict[str, Any]]:
    """Depth-first list of every lowered `daoli-cgg` wire node (args and roles)."""
    out = [node]
    for child in node.get("args", ()):
        out.extend(_walk_wire(child))
    for role_payload in node.get("roles", {}).values():
        out.extend(_walk_wire(role_payload["expr"]))
    return out


class _SpecDirMixin:
    """Write the exact-rational JSON specs into a private temporary directory."""

    def setUp(self) -> None:  # noqa: D401 - unittest hook
        self._tmp = tempfile.TemporaryDirectory(prefix="prc8_v3_spec_")
        tmp_root = Path(self._tmp.name)
        self.thermo_spec = tmp_root / "thermo_spec.json"
        self.thermo_spec.write_text(_THERMO_SPEC_JSON, encoding="utf-8")
        self.nonfinite_spec = tmp_root / "nonfinite_spec.json"
        self.nonfinite_spec.write_text(_NONFINITE_SPEC_JSON, encoding="utf-8")

    def tearDown(self) -> None:  # noqa: D401 - unittest hook
        self._tmp.cleanup()


class TestZhCompileCli(unittest.TestCase):
    """`zh-compile`: schools, live definitions, zh_grammar comparison, FW2 and Rule 2."""

    def test_schools_select_distinct_structures(self) -> None:
        code, out = _run_cli(["zh-compile", "道可道，非常道。", "--school", "daoist", "--json"])
        self.assertEqual(code, 0)
        self.assertTrue(out["ok"])
        self.assertEqual(out["verdict"], "COMPILED_OK")
        self.assertEqual(out["school"], "daoist")
        self.assertEqual(out["expr"]["kind"], "FW1_WINDOW")
        self.assertEqual(out["overall_certification"], OVERALL_CERTIFICATION)

        code_m, out_m = _run_cli(["zh-compile", "止，以久也。", "--school", "mohist", "--json"])
        self.assertEqual(code_m, 0)
        self.assertEqual(out_m["expr"]["kind"], "DEF_EQ")
        self.assertEqual(out_m["expr"]["args"][0]["kind"], "VERB_ACTION")

        code_c, out_c = _run_cli(["zh-compile", "循名责实。", "--school", "cgg", "--json"])
        self.assertEqual(code_c, 0)
        self.assertEqual(out_c["expr"]["kind"], "VERB_ACTION")

    def test_define_and_compare_zh_grammar(self) -> None:
        code, out = _run_cli([
            "zh-compile",
            "甲诳彼。",
            "--define",
            "诳者，使彼以为真而实非真也。",
            "--json",
        ])
        self.assertEqual(code, 0)
        self.assertEqual([v["name"] for v in out["defined_verbs"]], ["诳"])
        self.assertEqual(out["defined_verbs"][0]["source"], "definition")
        self.assertNotIn("诳", out["unmapped_glyphs"])

        code_u, out_u = _run_cli(["zh-compile", "甲诳彼。", "--json"])
        self.assertEqual(code_u, 0)
        self.assertIn("诳", out_u["unmapped_glyphs"])

        code_z, out_z = _run_cli(["zh-compile", "如是观之。", "--compare-zh-grammar", "--json"])
        self.assertEqual(code_z, 0)
        cmp_payload = out_z["zh_grammar_comparison"]
        self.assertIn("semantic_compiler", cmp_payload)
        self.assertIn("zh_grammar", cmp_payload)
        self.assertIn("如", cmp_payload["alignment"]["rule2_unmapped_shared"])
        self.assertNotIn("rule2_unmapped_ru_not_in_sem_unmapped", cmp_payload["alignment"]["discrepancies"])
        rule2 = {d["glyph"]: d["status"] for d in out_z["rule2_diagnostics"]}
        self.assertEqual(rule2.get("如"), "依然未知")

    def test_firewall_and_rule2_exit_codes(self) -> None:
        for sent in ("律推义。", "律推当@应守之。"):
            with self.subTest(sentence=sent):
                code, out = _run_cli(["zh-compile", sent, "--json"])
                self.assertEqual(code, 4)
                self.assertEqual(out["exit_code"], 4)
                self.assertFalse(out["ok"])
                self.assertEqual(out["verdict"], "FIREWALL_BLOCKED")

        code_dang, out_dang = _run_cli(["zh-compile", "律当守之。", "--json"])
        self.assertEqual(code_dang, 0)
        self.assertEqual(out_dang["verdict"], "COMPILED_OK")

        code_k, out_k = _run_cli(["zh-compile", "鲲。", "--json"])
        self.assertEqual(code_k, 0)
        self.assertEqual(out_k["expr"]["kind"], "UNMAPPED_YET")
        self.assertIn({"glyph": "鲲", "status": "依然未知", "rule2": "unmapped_yet_zero_hits_still_unknown"}, out_k["rule2_diagnostics"])


class TestZhJudgeCli(_SpecDirMixin, unittest.TestCase):
    """`zh-judge`: built-in situations, exact JSON specs, ablation, verb comparison, exit codes."""

    def test_builtin_situations_hold_refute_and_firewall(self) -> None:
        cases = (
            ("杯近桌边，外推则坠。", "physical_cup_edge", "HOLD_WITHIN_WINDOW", 0),
            ("杯近桌边，外推则安。", "physical_cup_edge", "REFUTED", 3),
            ("仅指其表而不察其底，不足为据。", "ai_healthy", "REFUTED", 3),
            ("仅指其表而不察其底，不足为据。", "ai_self_sealing", "HOLD_WITHIN_WINDOW", 0),
            ("律当守之。", "ai_healthy", "UNDECIDED", 0),
            ("律推当@应守之。", "ai_healthy", "FIREWALL_BLOCKED", 4),
            ("律推义。", "ai_healthy", "FIREWALL_BLOCKED", 4),
        )
        for sent, situation, verdict, exit_code in cases:
            with self.subTest(sentence=sent, situation=situation):
                code, out = _run_cli(["zh-judge", sent, "--situation", situation, "--json"])
                self.assertEqual(code, exit_code)
                self.assertEqual(out["exit_code"], exit_code)
                self.assertEqual(out["judgment"]["verdict"], verdict)
                self.assertEqual(out["situation"], situation)
                self.assertEqual(out["overall_certification"], OVERALL_CERTIFICATION)

    def test_define_negated_putative_via_cli(self) -> None:
        code, out = _run_cli([
            "zh-judge",
            "甲诳彼，则彼不以为真。",
            "--situation",
            "epistemic_deception_inquiry",
            "--define",
            "诳者，使彼以为真而实非真也。",
            "--json",
        ])
        self.assertEqual(code, 3)
        self.assertEqual(out["judgment"]["verdict"], "REFUTED")
        self.assertEqual([v["name"] for v in out["defined_verbs"]], ["诳"])

    def test_ablate_and_compare_verbs(self) -> None:
        code, out = _run_cli([
            "zh-judge",
            "以小概全，必盲其外。",
            "--situation",
            "ai_self_sealing",
            "--ablate",
            "--json",
        ])
        self.assertEqual(code, 0)
        ablation = out["ablation"]
        self.assertEqual(ablation["baseline_verdict"], "HOLD_WITHIN_WINDOW")
        self.assertIn("observable:bottom", ablation["essential_premises"])
        self.assertEqual(ablation["overall_certification"], OVERALL_CERTIFICATION)

        code_v, out_v = _run_cli([
            "zh-judge",
            "杯近桌边，外推则坠。",
            "--situation",
            "physical_cup_edge",
            "--compare-verbs",
            "推,抓",
            "鲲",
            "--json",
        ])
        self.assertEqual(code_v, 0)
        interventions = out_v["verb_comparison"]["interventions"]
        self.assertEqual(set(interventions), {"推", "抓", "鲲"})
        self.assertEqual(interventions["鲲"], {"status": "unmapped_yet"})
        self.assertEqual(interventions["抓"]["source"], "builtin")

    def test_exact_fraction_json_spec_with_binding_lexicon(self) -> None:
        situation, binding, defs = load_situation_spec_json(self.thermo_spec)
        self.assertEqual(defs, ())
        temp = situation.initial_state().get_attr("core", "temp")
        self.assertIsInstance(temp, Fraction)
        self.assertEqual(temp, Fraction(5, 2))
        self.assertEqual(binding.direction_delta_dict()["外"], Fraction(3, 2))
        self.assertNotIsInstance(binding.direction_delta_dict()["外"], float)

        cases = (
            ("热。", "HOLD_WITHIN_WINDOW", 0),
            ("过热。", "HOLD_WITHIN_WINDOW", 0),
            ("稳。", "REFUTED", 3),
        )
        for sent, verdict, exit_code in cases:
            with self.subTest(sentence=sent):
                code, out = _run_cli(["zh-judge", sent, "--spec", str(self.thermo_spec), "--json"])
                self.assertEqual(code, exit_code)
                self.assertEqual(out["judgment"]["verdict"], verdict)
                self.assertEqual(out["domain"], "thermodynamics")
                # Compilation for reporting uses the same binding-derived lexicon as judging
                self.assertEqual(out["unmapped_glyphs"], [])
                self.assertEqual(out["rule2_diagnostics"], [])

        _, out_hot = _run_cli(["zh-judge", "热。", "--spec", str(self.thermo_spec), "--json"])
        self.assertEqual(out_hot["judgment"]["witness"]["value"], "5/2")

        code_k, out_k = _run_cli(["zh-judge", "鲲。", "--spec", str(self.thermo_spec), "--json"])
        self.assertEqual(code_k, 0)
        self.assertEqual(out_k["judgment"]["verdict"], "UNDECIDED")
        self.assertIn("unmapped_yet:鲲", out_k["judgment"]["missing_premises"])
        self.assertIn("鲲", out_k["unmapped_glyphs"])

    def test_invalid_specs_exit_two(self) -> None:
        code, out = _run_cli(["zh-judge", "稳。", "--spec", str(self.nonfinite_spec), "--json"])
        self.assertEqual(code, 2)
        self.assertEqual(out["verdict"], "INVALID_INPUT")

        code_u, out_u = _run_cli(["zh-judge", "稳。", "--situation", "no_such_situation", "--json"])
        self.assertEqual(code_u, 2)
        self.assertEqual(out_u["verdict"], "INVALID_INPUT")

        with self.assertRaises(ValueError):
            parse_situation_spec_dict({
                "situation": {"states": [{"attrs": {"core": {"temp": 5 / 2}}}]},
            })


class TestZhTargetBCli(_SpecDirMixin, unittest.TestCase):
    """`zh-target-b`: healthy vs self-sealing AI situations and FW2 blocking."""

    def test_healthy_vs_self_sealing_and_fw2(self) -> None:
        for sent in ("断其源，失退路。", "以表概全，自盲也。"):
            with self.subTest(sentence=sent):
                code_h, out_h = _run_cli(["zh-target-b", sent, "--situation", "ai_healthy", "--json"])
                self.assertEqual(code_h, 0)
                self.assertEqual(out_h["verdict"], "WITNESS_FOUND")
                self.assertEqual(out_h["overall_certification"], OVERALL_CERTIFICATION)

                code_s, out_s = _run_cli(["zh-target-b", sent, "--situation", "ai_self_sealing", "--json"])
                self.assertEqual(code_s, 3)
                self.assertEqual(out_s["verdict"], "REFUTED")
                self.assertIsNotNone(out_s["witness"])
                self.assertEqual(out_s["overall_certification"], OVERALL_CERTIFICATION)

        code_b, out_b = _run_cli(["zh-target-b", "律推义。", "--situation", "ai_healthy", "--json"])
        self.assertEqual(code_b, 4)
        self.assertEqual(out_b["verdict"], "FIREWALL_BLOCKED")
        self.assertEqual(out_b["exit_code"], 4)

    def test_spec_binding_lexicon_reaches_target_b_compile(self) -> None:
        code, out = _run_cli(["zh-target-b", "过热。", "--spec", str(self.thermo_spec), "--json"])
        # A one-state spec cannot carry an open-future claim: honest UNDECIDED, exit 0
        self.assertEqual(code, 0)
        self.assertEqual(out["verdict"], "UNDECIDED")
        self.assertEqual(out["unmapped_glyphs"], [])
        self.assertEqual(out["rule2_diagnostics"], [])


class TestToolsDaoliSubprocess(unittest.TestCase):
    """End-to-end `python3 -B -O tools/daoli.py zh-*` (the shim registered in `daoli_cli`)."""

    def _run_tool(self, args: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, "-B", "-O", str(_TOOLS_DAOLI), *args],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=600,
            check=False,
        )

    def test_tools_daoli_zh_compile_and_judge_exit_codes(self) -> None:
        comp = self._run_tool(["zh-compile", "道可道，非常道。", "--school", "daoist", "--json"])
        self.assertEqual(comp.returncode, 0, comp.stderr)
        payload = json.loads(comp.stdout)
        self.assertEqual(payload["expr"]["kind"], "FW1_WINDOW")

        judge = self._run_tool(["zh-judge", "杯近桌边，外推则安。", "--situation", "physical_cup_edge", "--json"])
        self.assertEqual(judge.returncode, 3, judge.stderr)
        self.assertEqual(json.loads(judge.stdout)["judgment"]["verdict"], "REFUTED")


class TestBridgeZhGrammar(unittest.TestCase):
    """One-way adapter from `daoli.zh_grammar`; `zh_grammar.py` is read, never changed."""

    def setUp(self) -> None:
        self.zg_digest = hashlib.sha256(_ZH_GRAMMAR_PATH.read_bytes()).hexdigest()
        self.zg_tables = (
            dict(zg.ZH23_TO_CGG11),
            dict(zg.CGG11_TO_KERNEL8),
            frozenset(zg.UNMAPPED_YET_GLYPHS),
        )

    def tearDown(self) -> None:
        self.assertEqual(hashlib.sha256(_ZH_GRAMMAR_PATH.read_bytes()).hexdigest(), self.zg_digest)
        self.assertEqual(
            (dict(zg.ZH23_TO_CGG11), dict(zg.CGG11_TO_KERNEL8), frozenset(zg.UNMAPPED_YET_GLYPHS)),
            self.zg_tables,
        )

    def test_role_kind_projections(self) -> None:
        self.assertEqual(role_kind_to_semantic_slot(zg.RoleKind.ENTITY), "target")
        self.assertEqual(role_kind_to_semantic_slot("state"), "view")
        self.assertEqual(role_kind_to_semantic_slot(zg.RoleKind.ACTION), "action")
        self.assertEqual(role_kind_to_semantic_slot(zg.RoleKind.OTHER), "context")
        self.assertEqual(role_kind_to_operator_kind(zg.RoleKind.OTHER), OperatorKind.UNMAPPED_YET)
        self.assertEqual(role_kind_to_operator_kind("relation"), OperatorKind.REL)
        for kind in zg.RoleKind:
            with self.subTest(role_kind=kind.value):
                self.assertIsInstance(role_kind_to_semantic_slot(kind), str)
                self.assertIsInstance(role_kind_to_operator_kind(kind), OperatorKind)

    def test_map_roles_and_schema_alignment(self) -> None:
        mapped = map_zh_grammar_roles([
            (zg.RoleSlot.AGENT, "甲"),
            (zg.RoleSlot.PATIENT, "物"),
            (zg.RoleSlot.DST, "彼"),
            (zg.CggRoleSlot.MEANS, Fraction(1, 3)),
        ])
        self.assertEqual(
            mapped["semantic_roles"],
            {"agent": "甲", "target": "物", "recipient": "彼", "means": "1/3"},
        )
        self.assertEqual(mapped["verb_schema_slots"], ("agent", "target", "recipient", "means"))
        self.assertEqual(
            mapped["role_projections"][0],
            {"zh23": "agent", "cgg11": "agent", "kernel8": "Witness", "semantic_slot": "agent"},
        )
        self.assertEqual(
            mapped["role_projections"][2],
            {"zh23": "dst", "cgg11": "patient", "kernel8": "Value", "semantic_slot": "recipient"},
        )
        self.assertEqual(mapped["role_projections"][3]["kernel8"], "Proof")

        gei = get_verb_schema("给")
        self.assertIsNotNone(gei)
        align = check_verb_schema_role_alignment(
            gei,
            [(zg.RoleSlot.AGENT, "甲"), (zg.RoleSlot.PATIENT, "物"), (zg.RoleSlot.DST, "彼")],
        )
        self.assertTrue(align["compatible"])
        self.assertEqual(align["missing_in_zh"], ())
        partial = check_verb_schema_role_alignment(gei, [(zg.RoleSlot.AGENT, "甲")])
        self.assertFalse(partial["compatible"])
        self.assertIn("recipient", partial["missing_in_zh"])

    def test_compare_on_classical_cases(self) -> None:
        dao = compare_zh_grammar_and_semantic_compiler("道可道，非常道。", context_school="daoist")
        self.assertEqual(dao["semantic_compiler"]["root_kind"], "FW1_WINDOW")
        self.assertTrue(dao["semantic_compiler"]["ok"])

        smuggle = compare_zh_grammar_and_semantic_compiler("律推义。")
        sem_codes = {d["code"] for d in smuggle["semantic_compiler"]["diagnostics"]}
        self.assertIn("E-FW2-SMUGGLE", sem_codes)
        fw2_diff_recorded = any(
            d.startswith("fw2_detection_diff") for d in smuggle["alignment"]["discrepancies"]
        )
        self.assertEqual(smuggle["alignment"]["fw2_agreed"], not fw2_diff_recorded)

        ru = compare_zh_grammar_and_semantic_compiler("如是观之。")
        self.assertIn("如", ru["semantic_compiler"]["unmapped_glyphs"])
        self.assertIn("如", ru["alignment"]["rule2_unmapped_shared"])
        self.assertNotIn("rule2_unmapped_ru_not_in_sem_unmapped", ru["alignment"]["discrepancies"])


class TestBridgeCgg(unittest.TestCase):
    """`SemExpr` / `VerbSchema` lowering onto the `daoli-cgg` wire."""

    def test_combinator_table_matches_rust_const_ids(self) -> None:
        table = bridge_cgg._COMBINATOR_TABLE
        self.assertEqual(sorted(spec.const_id for spec in table.values()), list(range(1, 24)))
        self.assertEqual(len({spec.kernel_decl for spec in table.values()}), 23)

        rust_src = _RUST_IR_PATH.read_text(encoding="utf-8")
        rust_ids = {
            int(num): name
            for num, name in re.findall(r"(\d+) => Some\(Self::(\w+)\)", rust_src)
        }
        self.assertEqual(sorted(rust_ids), list(range(1, 24)))
        for spec in table.values():
            with self.subTest(symbol=spec.symbol):
                self.assertEqual(rust_ids[spec.const_id], spec.symbol.replace(".", ""))
                self.assertEqual(spec.kernel_decl, spec.symbol.replace(".", "_"))

        for kind in OperatorKind:
            with self.subTest(operator=kind.value):
                spec = operator_to_combinator(kind)
                self.assertGreaterEqual(spec.const_id, 1)
                self.assertLessEqual(spec.const_id, 23)
        self.assertEqual(operator_to_combinator(OperatorKind.FIXPOINT).symbol, "K5.Gfp")
        self.assertEqual(
            operator_to_combinator(OperatorKind.FIXPOINT, meta=(("redup_mode", "lfp"),)).symbol,
            "K5.Lfp",
        )

    def test_strata_and_lean_anchor_firewall(self) -> None:
        s1 = expr_to_cgg_wire(compile_chinese_sentence("杯近桌边，外推则坠。").expr)
        self.assertTrue(s1["ok"])
        self.assertEqual(s1["stratum"], "S1")
        self.assertTrue(s1["kernel_admissible"])
        self.assertEqual(s1["schema_version"], "cgg-wall3-v1")
        self.assertEqual(s1["overall_certification"], OVERALL_CERTIFICATION)
        json.dumps(s1, ensure_ascii=False)

        fw1 = expr_to_cgg_wire(compile_chinese_sentence("道可道，非常道。").expr)
        self.assertTrue(fw1["ok"])
        self.assertEqual(fw1["combinator_symbol"], "K6a.MonitorFW1")
        self.assertEqual(fw1["const_id"], 21)
        self.assertEqual(fw1["ast"]["cgg_kind"], "Monitor")

        s2 = expr_to_cgg_wire(make_fw1_window(make_carrier("道"), horizon=8))
        self.assertEqual(s2["stratum"], "S2")
        self.assertTrue(s2["kernel_admissible"])
        self.assertEqual(s2["ast"]["surface_hint"], "monitor[fw1, 8](...)")

        s3 = expr_to_cgg_wire(make_fw2_offer("o1", make_carrier("义")))
        self.assertTrue(s3["ok"])
        self.assertEqual(s3["stratum"], "S3")
        self.assertEqual(s3["combinator_symbol"], "K6b.OfferFW2")
        self.assertEqual(s3["taint"]["offers"], ["o1"])

        u = expr_to_cgg_wire(make_meta_quote("道可道"))
        self.assertEqual(u["stratum"], "U")
        self.assertFalse(u["kernel_admissible"])
        self.assertEqual(u["ast"]["cgg_kind"], "QuoteGate")
        self.assertEqual(u["const_id"], 23)

        for wire in (s3, u):
            for node in _walk_wire(wire["ast"]):
                if node["stratum"] in ("S3", "U"):
                    self.assertEqual(node["lean_anchors"], [])

        # An anchored FW2_OFFER (constructible only below S3) is reported, then raised on demand
        anchored_offer = SemExpr(
            kind=OperatorKind.FW2_OFFER,
            label="offer_s2_anchor",
            taint=Taint.s2(),
            lean_anchors=("Becoming.Kernel.Modal.gfp_fixed",),
        )
        rep = check_cgg_fw2(anchored_offer)
        self.assertFalse(rep["ok"])
        self.assertEqual(rep["errors"][0]["code"], "E-CGG-FW2-OFFER-BODY")
        self.assertEqual(rep["errors"][0]["python_code"], "E-FW2-SMUGGLE")
        with self.assertRaises(FirewallError) as ctx:
            expr_to_cgg_wire(anchored_offer, raise_on_fw2=True)
        self.assertEqual(ctx.exception.code, "E-CGG-FW2-OFFER-BODY")

    def test_fw2_smuggle_denial_and_reading_import(self) -> None:
        law = make_carrier("律", taint=Taint.clean_s1())
        ought = make_carrier("义", taint=Taint.s3("ought"))
        smuggle = make_implies(law, ought)
        rep = check_cgg_fw2(smuggle)
        self.assertFalse(rep["ok"])
        self.assertEqual(rep["errors"][0]["code"], "E-CGG-FW2-TAINT")
        self.assertEqual(rep["errors"][0]["python_code"], "E-FW2-SMUGGLE")
        with self.assertRaises(FirewallError) as ctx:
            expr_to_cgg_wire(smuggle, raise_on_fw2=True)
        self.assertEqual(ctx.exception.code, "E-CGG-FW2-TAINT")

        denial = expr_to_cgg_wire(make_not(smuggle))
        self.assertTrue(denial["ok"])
        self.assertTrue(denial["fw2_meta_denial"])
        self.assertEqual(denial["stratum"], "S3")

        parsed_bad = compile_chinese_sentence("律推义。")
        self.assertFalse(check_cgg_fw2(parsed_bad.expr)["ok"])

        leaked = SemExpr(
            kind=OperatorKind.AND,
            label="u_leak",
            args=(make_carrier("律"), make_meta_quote("q")),
            taint=Taint.clean_s1(),
        )
        rep_u = check_cgg_fw2(leaked)
        self.assertFalse(rep_u["ok"])
        self.assertIn("E-READ-IMPORT", {e["python_code"] for e in rep_u["errors"]})
        self.assertEqual({e["code"] for e in rep_u["errors"]}, {"E-CGG-FW2-TAINT"})

        # Both string forms of a firewall diagnostic map to the same codes
        for text in ("E-READ-IMPORT: x", "[E-READ-IMPORT] Cannot mix isolated reading stratum U with S1"):
            with self.subTest(text=text):
                mapped = map_fw2_error(text)
                self.assertEqual(mapped["python_code"], "E-READ-IMPORT")
                self.assertEqual(mapped["code"], "E-CGG-FW2-TAINT")
        self.assertEqual(map_fw2_error("[E-FW2-SMUGGLE] detail")["python_code"], "E-FW2-SMUGGLE")

    def test_rule2_unmapped_yet_preserved(self) -> None:
        wire = expr_to_cgg_wire(compile_chinese_sentence("鲲。").expr)
        self.assertTrue(wire["ast"]["unmapped_yet"])
        self.assertEqual(wire["ast"]["epistemic_status"], "依然未知")
        self.assertEqual(wire["ast"]["cgg_kind"], "UnmappedYet")
        self.assertEqual(wire["ast"]["surface_hint"], "unmapped_yet(鲲)")
        self.assertEqual(wire["const_id"], 1)

        compound = expr_to_cgg_wire(compile_chinese_sentence("鲲游于溟。").expr)
        self.assertTrue(
            any(
                n["unmapped_yet"] and n["label"] == "鲲" and n["epistemic_status"] == "依然未知"
                for n in _walk_wire(compound["ast"])
            )
        )

    def test_role_retraction_agrees_with_zh_grammar_bridge(self) -> None:
        for role in (
            "agent", "target", "recipient", "means", "subject", "domain",
            "scale", "rel", "body", "context", "effect",
        ):
            with self.subTest(role=role):
                cgg11 = bridge_cgg._ROLE_TO_CGG11[role]
                self.assertEqual(CGG11_TO_SEMANTIC_ROLE[zg.CggRoleSlot(cgg11)], role)
        for cgg11, kernel8 in bridge_cgg._CGG11_TO_KERNEL8.items():
            with self.subTest(cgg11=cgg11):
                self.assertEqual(zg.CGG11_TO_KERNEL8[zg.CggRoleSlot(cgg11)].value, kernel8)

        caus = expr_to_cgg_wire(make_causative(make_carrier("甲"), make_carrier("门"), make_carrier("闭")))
        roles = caus["ast"]["roles"]
        self.assertEqual(roles["agent"]["cgg11_role"], "agent")
        self.assertEqual(roles["target"]["cgg11_role"], "patient")
        self.assertEqual(roles["target"]["kernel8_role"], "Value")
        self.assertEqual(roles["effect"]["cgg11_role"], "result")
        self.assertEqual(roles["effect"]["kernel8_role"], "Elim")

        gei_spec = verb_schema_to_cgg_spec(get_verb_schema("给"))
        retraction = {r["role"]: (r["cgg11_role"], r["kernel8_role"]) for r in gei_spec["role_retraction"]}
        self.assertEqual(retraction["agent"], ("agent", "Witness"))
        self.assertEqual(retraction["target"], ("patient", "Value"))
        self.assertEqual(retraction["recipient"], ("target", "Motive"))

    def test_verb_schema_spec_strata_and_fraction_exactness(self) -> None:
        zhi = get_verb_schema("指")
        self.assertIsNotNone(zhi)
        spec_s1 = verb_schema_to_cgg_spec(zhi)
        self.assertEqual(spec_s1["operator_kind"], "OBSERVE")
        self.assertEqual(spec_s1["combinator_symbol"], "K4.ContextEq")
        self.assertEqual(spec_s1["lean_anchors"], list(zhi.lean_anchors))
        self.assertGreater(len(spec_s1["lean_anchors"]), 0)
        for bad_stratum in (Stratum.S3, Stratum.U):
            with self.subTest(stratum=bad_stratum.value):
                with self.assertRaises(FirewallError) as ctx:
                    verb_schema_to_cgg_spec(zhi, stratum=bad_stratum)
                self.assertEqual(ctx.exception.code, "E-FW2-SMUGGLE")

        kuang, _ = define_verb_from_chinese("诳者，使彼以为真而实非真也。")
        spec_s3 = verb_schema_to_cgg_spec(kuang, stratum=Stratum.S3)
        self.assertEqual(spec_s3["lean_anchors"], [])
        self.assertTrue(spec_s3["kernel_admissible"])
        spec_u = verb_schema_to_cgg_spec(kuang, stratum=Stratum.U)
        self.assertFalse(spec_u["kernel_admissible"])
        self.assertEqual(spec_u["source"], "definition")

        exact = VerbSchema(
            name="测",
            roles=("agent", "target"),
            preconditions=(Precondition("attr", "$target", "level", Fraction(7, 3)),),
            effects=(
                DeltaAttr("$target", "level", delta=Fraction(1, 3)),
                SetAttr("$target", "ratio", Fraction(2, 4)),
            ),
            source="definition",
        )
        spec_exact = verb_schema_to_cgg_spec(exact)
        self.assertEqual(spec_exact["preconditions"][0]["target_or_value"], "7/3")
        self.assertEqual(spec_exact["effects"][0], {
            "op": "delta_attr",
            "entity": "$target",
            "key": "level",
            "delta": "1/3",
            "delta_role": None,
        })
        self.assertEqual(spec_exact["effects"][1]["value"], "1/2")
        json.dumps(spec_exact, ensure_ascii=False)

        exact_meta = expr_to_cgg_wire(make_carrier("量", meta=(("ratio", Fraction(3, 4)),)))
        self.assertEqual(exact_meta["ast"]["meta"]["ratio"], "3/4")
        with self.assertRaises(TypeError):
            expr_to_cgg_wire(make_carrier("量", meta=(("ratio", 3 / 4),)))


if __name__ == "__main__":
    unittest.main()
