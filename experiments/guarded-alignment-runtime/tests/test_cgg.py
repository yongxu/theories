"""Differential & cross-engine verification for CGG v1.0.

Checks 100% parity across:
1. Pure Python reference (`cgg_reference.py`)
2. Pure `wasm32` WASM engine (`daoli_cgg_wasm.wasm` via Node 23)
3. Lean 4 0-axiom metatheory receipt (`cognitive-grammar-verification.json`)
"""
from __future__ import annotations

import json
import subprocess
import unittest
from pathlib import Path

from guarded_alignment.cgg_reference import (
    SurfaceLang,
    check_expr,
    compiler_bridge_manifest,
    evaluate_field_smt,
    execute_pragmatics,
    parse_surface,
    print_surface,
    resolve_ab_compound,
    revise_context,
    eval_wall3_roundtrip_case,
    CombinatorSymbol,
    COMBINATOR_CONST_ID,
    Wall3AST,
    encode_wall3_ast,
    decode_wall3_ast,
    lower_wall3_to_ucic,
    verify_wall3_padoa_independence,
    verify_daoli_grammar_receipt_parity,
    WALL3_PADOA_THEOREMS,
    WALL3_KERNEL_ROLES_8,
    WALL3_ROLE_SLOTS_11,
    WALL3_ROLE_SUB_TAGS,
    _CGG11_TO_KERNEL8,
    role_sub_tag_11,
    restore_role_slot_11,
    stratum_join_isolated_wall3,
    Stratum,
)

WORKTREE = Path(__file__).resolve().parents[3]
GOLDEN_PATH = (
    WORKTREE / "experiments/guarded-alignment-runtime/guarded_alignment/cgg_golden_v1.json"
)
LEAN_RECEIPT_PATH = (
    WORKTREE
    / "experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json"
)
NODE_BIN = "/opt/homebrew/Cellar/node/23.11.0/bin/node"


def _resolve_cgg_wasm_path() -> Path:
    roots = [WORKTREE]
    try:
        proc = subprocess.run(
            ["git", "-C", str(WORKTREE), "rev-parse", "--git-common-dir"],
            text=True,
            capture_output=True,
            check=True,
        )
        common_dir = Path(proc.stdout.strip())
        if not common_dir.is_absolute():
            common_dir = (WORKTREE / common_dir).resolve()
        common_root = common_dir.parent
        if common_root != WORKTREE:
            roots.append(common_root)
    except Exception:
        pass
    rel_candidates = (
        Path("daoli-wasm/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm"),
        Path("daoli-wasm/cgg/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm"),
    )
    for root in roots:
        for rel in rel_candidates:
            cand = root / rel
            if cand.is_file():
                return cand
    return WORKTREE / rel_candidates[1]


WASM_PATH = _resolve_cgg_wasm_path()

NODE_BATCH_RUNNER = r"""
const fs = require('node:fs');
const wasmPath = process.argv[1];
const requests = JSON.parse(fs.readFileSync(0, 'utf8'));
const mod = new WebAssembly.Module(fs.readFileSync(wasmPath));
const imports = WebAssembly.Module.imports(mod);
const inst = new WebAssembly.Instance(mod, {});
const { memory, daoli_alloc, daoli_reset, daoli_invoke } = inst.exports;
const enc = new TextEncoder();
const dec = new TextDecoder();

function callOp(op, obj) {
  daoli_reset();
  const bytes = enc.encode(JSON.stringify(obj));
  const ptr = daoli_alloc(bytes.length);
  new Uint8Array(memory.buffer, ptr, bytes.length).set(bytes);
  const packed = daoli_invoke(op, ptr, bytes.length);
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  const out = new Uint8Array(memory.buffer, outPtr, outLen);
  return JSON.parse(dec.decode(out));
}

const results = requests.map((req) => ({ id: req.id, res: callOp(req.op, req.payload) }));
process.stdout.write(JSON.stringify({ imports_count: imports.length, results }));
"""


class CGGDifferentialTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.golden = json.loads(GOLDEN_PATH.read_text(encoding="utf-8"))
        cls.cases = cls.golden["cases"]
        cls.assertTrue(WASM_PATH.exists(), f"Missing WASM binary: {WASM_PATH}")

        # Probe live WASM capability (v3.0 ops 1..8 vs v3.1 ops 1..9)
        probe_proc = subprocess.run(
            [NODE_BIN, "-e", NODE_BATCH_RUNNER, str(WASM_PATH)],
            input=json.dumps([{"id": "probe", "op": 8, "payload": {"version": "3.1"}}]),
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=True,
        )
        probe_batch = json.loads(probe_proc.stdout)
        probe_res = probe_batch["results"][0]["res"]
        cls.wasm_is_v31 = probe_res.get("schema_version") == "cgg-v3.1"

        # Run all golden requests supported by the live WASM in a single batch
        requests = []
        for c in cls.cases:
            if c.get("min_cgg_version") == "3.1" and not cls.wasm_is_v31:
                continue
            kind = c["kind"]
            if kind == "expr":
                requests.append(
                    {"id": c["id"], "op": 1, "payload": {"surface": c["surface"], "source": c["source"]}}
                )
            elif kind == "tower":
                requests.append(
                    {"id": c["id"], "op": 5, "payload": {"surface": c["surface"], "stages": c["stages"]}}
                )
            elif kind == "ab":
                requests.append({"id": c["id"], "op": 4, "payload": {"compound": c["compound"]}})
            elif kind == "kernel":
                requests.append(
                    {"id": c["id"], "op": 3, "payload": {"surface": c["surface"], "source": c["source"]}}
                )
            elif kind == "live_ctx":
                requests.append({"id": c["id"], "op": 6, "payload": c["payload"]})
            elif kind == "pragmatics":
                requests.append({"id": c["id"], "op": 7, "payload": c["payload"]})
            elif kind == "bridge_manifest":
                requests.append({"id": c["id"], "op": 8, "payload": c["payload"]})
            elif kind == "field_smt":
                requests.append({"id": c["id"], "op": 9, "payload": c["payload"]})

        proc = subprocess.run(
            [NODE_BIN, "-e", NODE_BATCH_RUNNER, str(WASM_PATH)],
            input=json.dumps(requests),
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=True,
        )
        batch = json.loads(proc.stdout)
        cls.wasm_imports_count = batch["imports_count"]
        cls.wasm_by_id = {row["id"]: row["res"] for row in batch["results"]}

    def test_wasm_has_zero_imports(self) -> None:
        self.assertEqual(self.wasm_imports_count, 0)

    def test_lean_receipt_zero_axioms(self) -> None:
        self.assertTrue(LEAN_RECEIPT_PATH.exists(), "Missing Lean verification receipt")
        receipt = json.loads(LEAN_RECEIPT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(receipt["axiom_profile"], [])
        self.assertGreaterEqual(receipt["theorem_count"], 150)
        for thm, axs in receipt["flagship_theorems"].items():
            self.assertEqual(axs, [], f"Theorem {thm} has non-empty axioms: {axs}")

    def test_differential_python_vs_wasm_all_cases(self) -> None:
        self.assertGreaterEqual(len(self.cases), 72)
        for c in self.cases:
            cid = c["id"]
            kind = c["kind"]
            wres = self.wasm_by_id.get(cid)
            check_wasm = wres is not None

            if kind == "expr":
                ast = parse_surface(c["surface"], c["source"])
                py_rep = check_expr(ast)
                self.assertEqual(py_rep["ok"], c["expected_ok"], cid)
                if "expected_fw2_meta_denial" in c:
                    self.assertEqual(py_rep["fw2_meta_denial"], c["expected_fw2_meta_denial"], cid)
                if c["expected_ok"]:
                    self.assertEqual(py_rep["family"], c["expected_family"], cid)
                    self.assertEqual(py_rep["order_level"], c["expected_order"], cid)
                    self.assertEqual(py_rep["taint"]["stratum"], c["expected_stratum"], cid)
                    self.assertEqual(py_rep["loss"]["kind"], c["expected_loss"], cid)
                    self.assertEqual(len(py_rep["blindness_obligations"]), c["expected_blindness"], cid)
                    if "expected_fiber" in c:
                        self.assertEqual(py_rep["fiber"], c["expected_fiber"], cid)
                    if "expected_stage" in c:
                        self.assertEqual(py_rep["stage"], c["expected_stage"], cid)
                    if "expected_reentry" in c:
                        self.assertEqual(py_rep["provenance"]["reentry_write_access"], c["expected_reentry"], cid)
                    if "expected_obligations" in c:
                        self.assertEqual(py_rep["obligations"], c["expected_obligations"], cid)
                    if "expected_phase_flags" in c:
                        self.assertEqual(py_rep["phase_flags"], c["expected_phase_flags"], cid)
                    for lang in (SurfaceLang.ZH, SurfaceLang.MATH, SurfaceLang.ASCII):
                        py_printed = print_surface(lang, ast)
                        self.assertEqual(parse_surface(lang, py_printed), ast, f"{cid} rt {lang}")
                    if "expected_math" in c:
                        self.assertEqual(print_surface(SurfaceLang.MATH, ast), c["expected_math"], cid)
                    if "expected_ascii" in c:
                        self.assertEqual(print_surface(SurfaceLang.ASCII, ast), c["expected_ascii"], cid)
                else:
                    self.assertEqual(py_rep["errors"][0]["code"], c["expected_error"], cid)

                if not check_wasm:
                    continue
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                wrep = wres["report"]
                self.assertEqual(py_rep["family"], wrep["family"], cid)
                self.assertEqual(py_rep["order_level"], wrep["order_level"], cid)
                self.assertEqual(py_rep["taint"], wrep["taint"], cid)
                self.assertEqual(py_rep["loss"], wrep["loss"], cid)
                self.assertEqual(py_rep["fiber"], wrep["fiber"], cid)
                self.assertEqual(py_rep["phase_flags"], wrep["phase_flags"], cid)
                self.assertEqual(py_rep["stage"], wrep["stage"], cid)
                self.assertEqual(py_rep["time_support"], wrep["time_support"], cid)
                self.assertEqual(py_rep["provenance"], wrep["provenance"], cid)
                self.assertEqual(py_rep["obligations"], wrep["obligations"], cid)
                self.assertEqual(
                    [e["code"] for e in py_rep["errors"]],
                    [e["code"] for e in wrep["errors"]],
                    cid,
                )
                self.assertEqual(len(py_rep["blindness_obligations"]), len(wrep["blindness_obligations"]), cid)

                if c["expected_ok"]:
                    self.assertTrue(wres["roundtrip_ok"], cid)
                    for lang in (SurfaceLang.ZH, SurfaceLang.MATH, SurfaceLang.ASCII):
                        self.assertEqual(print_surface(lang, ast), wres["surfaces"][lang.value], f"{cid} {lang}")
                    if "expected_math" in c:
                        self.assertEqual(wres["surfaces"]["math"], c["expected_math"], cid)
                    if "expected_ascii" in c:
                        self.assertEqual(wres["surfaces"]["ascii"], c["expected_ascii"], cid)
                else:
                    self.assertEqual(wrep["errors"][0]["code"], c["expected_error"], cid)

            elif kind == "tower":
                py_orders = []
                for stage in c["stages"]:
                    rep = check_expr(parse_surface(c["surface"], stage))
                    self.assertTrue(rep["ok"], cid)
                    py_orders.append(rep["order_level"])
                self.assertEqual(py_orders, c["expected_orders"], cid)
                self.assertTrue(wres["ok"], cid)
                self.assertEqual(wres["order_levels"], c["expected_orders"], cid)

            elif kind == "ab":
                py_ab = resolve_ab_compound(c["compound"])
                self.assertEqual(py_ab["chosen_head"], c["expected_head"], cid)
                self.assertEqual(wres["chosen_head"], c["expected_head"], cid)
                self.assertEqual(py_ab["error_code"], c["expected_error"], cid)
                w_err = wres["error"]["code"] if wres["error"] else None
                self.assertEqual(w_err, c["expected_error"], cid)

            elif kind == "kernel":
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                self.assertGreater(wres["dcert_len"], 100, cid)
                self.assertEqual(len(wres["sha256"]), 64, cid)
                self.assertIn("theorem reify_unfold_id", wres["lean4_source"], cid)

            elif kind == "live_ctx":
                py_res = revise_context(c["payload"])
                self.assertEqual(py_res["ok"], c["expected_ok"], cid)
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                if c["expected_ok"]:
                    self.assertEqual(py_res, wres, cid)
                    self.assertEqual(wres["context"]["merged_pairs"], c["expected_merged"], cid)
                    self.assertEqual(wres["context"]["separated_pairs"], c["expected_separated"], cid)
                    self.assertEqual(wres["obligations"], c["expected_obligations"], cid)
                    self.assertEqual(wres["discharged_obligations"], c["expected_discharged"], cid)
                    if c.get("test_rollback"):
                        rb_req = {"action": "rollback", "token": wres["rollback_token"]}
                        py_rb = revise_context(rb_req)
                        proc = subprocess.run(
                            [NODE_BIN, "-e", NODE_BATCH_RUNNER, str(WASM_PATH)],
                            input=json.dumps([{"id": f"{cid}_rb", "op": 6, "payload": rb_req}]),
                            text=True,
                            stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE,
                            check=True,
                        )
                        w_rb = json.loads(proc.stdout)["results"][0]["res"]
                        self.assertEqual(py_rb, w_rb, f"{cid} rollback parity")
                        self.assertTrue(w_rb["restored"], cid)
                        prior_in = c["payload"]["context"]
                        self.assertEqual(w_rb["context"]["summary_id"], prior_in["summary_id"], cid)
                        self.assertEqual(w_rb["context"]["merged_pairs"], prior_in["merged_pairs"], cid)
                        self.assertEqual(w_rb["context"]["obligations"], prior_in["obligations"], cid)
                else:
                    self.assertEqual(py_res["error"]["code"], c["expected_error"], cid)
                    self.assertEqual(wres["error"]["code"], c["expected_error"], cid)

            elif kind == "pragmatics":
                py_res = execute_pragmatics(c["payload"])
                self.assertEqual(py_res["ok"], c["expected_ok"], cid)
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                if c["expected_ok"]:
                    self.assertEqual(py_res, wres, cid)
                    for k, expected_v in c.get("expected_fields", {}).items():
                        self.assertEqual(wres[k], expected_v, f"{cid} field {k}")
                else:
                    self.assertEqual(py_res["error"]["code"], c["expected_error"], cid)
                    self.assertEqual(wres["error"]["code"], c["expected_error"], cid)

            elif kind == "bridge_manifest":
                is_v31 = c.get("payload", {}).get("version") == "3.1"
                py_res = compiler_bridge_manifest(v31=is_v31)
                self.assertEqual(py_res["ok"], c["expected_ok"], cid)
                self.assertEqual(py_res["schema_version"], c["expected_schema_version"], cid)
                self.assertEqual(len(py_res["fibers"]), c["expected_fiber_count"], cid)
                self.assertEqual(len(py_res["ops"]), c["expected_ops_count"], cid)
                self.assertEqual(len(py_res["speech_acts"]), c["expected_speech_act_count"], cid)
                if check_wasm:
                    self.assertEqual(py_res, wres, cid)

            elif kind == "field_smt":
                py_res = evaluate_field_smt(c["payload"])
                self.assertEqual(py_res["ok"], c["expected_ok"], cid)
                if c["expected_ok"]:
                    self.assertEqual(py_res["status"], c["expected_status"], cid)
                else:
                    self.assertEqual(py_res["error"]["code"], c["expected_error"], cid)
                if check_wasm:
                    if c["expected_ok"]:
                        self.assertEqual(wres.get("ok"), True, cid)
                        self.assertEqual(wres.get("status"), c["expected_status"], cid)
                    else:
                        self.assertEqual(wres.get("ok"), False, cid)

            elif kind == "wall3_roundtrip":
                py_res = eval_wall3_roundtrip_case(c["payload"])
                self.assertEqual(py_res["ok"], c["expected_ok"], cid)
                self.assertEqual(py_res["roundtrip"], c["expected_roundtrip"], cid)
                self.assertEqual(py_res["ucic_ctor"], c["expected_ucic_ctor"], cid)

            elif kind == "wall3_const_table":
                py_res = eval_wall3_roundtrip_case(c["payload"])
                self.assertEqual(py_res["ok"], c["expected_ok"], cid)
                self.assertEqual(py_res["count"], c["expected_count"], cid)

            elif kind == "wall3_padoa":
                py_res = eval_wall3_roundtrip_case(c["payload"])
                self.assertEqual(py_res["ok"], c["expected_ok"], cid)
                self.assertEqual(py_res["padoa_count"], c["expected_padoa_count"], cid)
                self.assertEqual(py_res["axiom_profile"], c["expected_axiom_profile"], cid)

    def test_wall3_m3a_const_id_ast_padoa_and_receipt(self) -> None:
        self.assertEqual(len(CombinatorSymbol), 23)
        self.assertEqual(sorted(COMBINATOR_CONST_ID.values()), list(range(1, 24)))
        self.assertEqual(len(WALL3_PADOA_THEOREMS), 8)
        self.assertIsNone(stratum_join_isolated_wall3(Stratum.U, Stratum.S1))
        self.assertEqual(stratum_join_isolated_wall3(Stratum.U, Stratum.U), Stratum.U)

        atom = Wall3AST.atom(CombinatorSymbol.CORE_ROOT, 7, Stratum.S1)
        tree = Wall3AST.fw2_gate(
            3,
            Wall3AST.sigma_refine(
                atom,
                Wall3AST.quotient_fiber(atom),
                "patient",
            ),
        )
        enc = encode_wall3_ast(tree)
        self.assertEqual(decode_wall3_ast(enc), tree)
        ucic = lower_wall3_to_ucic(tree)
        self.assertEqual(ucic["ctor"], "app")

        padoa = verify_wall3_padoa_independence()
        self.assertTrue(padoa["ok"], padoa)
        self.assertEqual(padoa["count"], 8)

        receipt_parity = verify_daoli_grammar_receipt_parity()
        self.assertTrue(receipt_parity["ok"], receipt_parity)
        self.assertEqual(receipt_parity["axiom_profile"], [])
        self.assertEqual(receipt_parity["missing_flagships"], [])

        # Canonical KernelRoleSlot (8) + RoleSubTag (camelCase) restoration parity
        self.assertEqual(
            WALL3_KERNEL_ROLES_8,
            ("Any", "Premise", "Witness", "Domain", "Value", "Proof", "Motive", "Elim"),
        )
        self.assertEqual(WALL3_ROLE_SUB_TAGS, ("primary", "subjectSub", "relSub", "scaleSub"))
        for r11 in WALL3_ROLE_SLOTS_11:
            k8 = _CGG11_TO_KERNEL8[r11]
            self.assertIn(k8, WALL3_KERNEL_ROLES_8)
            sub = role_sub_tag_11(r11)
            self.assertEqual(restore_role_slot_11(k8, sub), r11)

    def test_wall3_differential_python_vs_wasm_fw2_wall4_cp1_rule2(self) -> None:
        probes = (
            ("当", False, "E-CGG-FW2-DANG-LEAK", "S3"),
            ("当且仅当", False, "E-CGG-FW2-DANG-LEAK", "S3"),
            ("生生[S3]", True, None, "S3"),
            ("爱情[S3]", True, None, "S3"),
            ("爱情[S1]", True, None, "S1"),
            ("当@即(正, 反)", True, None, "S1"),
            ("当@今(守)", True, None, "S1"),
            ("当@应(生)", True, None, "S3"),
            ("用@RegisterTag(测)", True, None, "S2"),
            ("用@TierB0(计)", True, None, "S1"),
            ("读@DomainRoot(本)", True, None, "S1"),
            ("读@DeclHead(源)", False, "E-CGG-FW2-TAINT", "U"),
            ("引@TacticHead(入)", True, None, "S1"),
            ("引@DomainDerived(源)", True, None, "S1"),
            ("假@Suppose(设)", True, None, "S1"),
            ("称[2](曰[1](道))", True, None, "S1"),
            ("称[1](曰[1](道))", False, "E-CGG-DIAGONAL-SELF", "S1"),
            ("否则", True, None, "S1"),
            ("如", True, None, "S1"),
            ("假如", True, None, "S1"),
            ("如果", True, None, "S1"),
            ("如何", True, None, "S1"),
            ("东西", True, None, "S1"),
            ("马上", True, None, "S1"),
            ("左右", True, None, "S1"),
            ("常", False, "E-CGG-FW2-CHANG-LEAK", "S3"),
            ("常@恒(道)", True, None, "S1"),
            ("常@频(测)", True, None, "S2"),
            ("常@纲(生)", True, None, "S3"),
            ("已(稳)", True, None, "S2"),
            ("曾(测)", True, None, "S2"),
            ("今(守)", True, None, "S1"),
            ("将(达)", True, None, "S1"),
            ("永(律)", True, None, "S1"),
            ("时[已, 曾](流)", True, None, "S2"),
            ("已(稳) 且 永(律)", True, None, "S2"),
            ("已(稳) 且 今(守)", True, None, "S2"),
            ("今(守) 且 永(律)", True, None, "S1"),
            ("已(稳) 且 今(守) 且 将(达)", True, None, "S2"),
            ("若 已(稳) 则 永(稳)", False, "E-CGG-FW1-TEMPORAL-MIX", "S2"),
            ("非(若 已(稳) 则 永(稳))", True, None, "S2"),
        )
        requests = [
            {"id": f"w3_probe_{i}", "op": 1, "payload": {"surface": "zh", "source": src}}
            for i, (src, _, _, _) in enumerate(probes)
        ]
        proc = subprocess.run(
            [NODE_BIN, "-e", NODE_BATCH_RUNNER, str(WASM_PATH)],
            input=json.dumps(requests),
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=True,
        )
        wasm_rows = {row["id"]: row["res"] for row in json.loads(proc.stdout)["results"]}

        for i, (src, exp_ok, exp_err, exp_stratum) in enumerate(probes):
            wres = wasm_rows[f"w3_probe_{i}"]
            wrep = wres["report"]
            ast = parse_surface(SurfaceLang.ZH, src)
            py_rep = check_expr(ast)
            with self.subTest(source=src):
                self.assertEqual(py_rep["ok"], exp_ok)
                self.assertEqual(py_rep["taint"]["stratum"], exp_stratum)
                if exp_err is None:
                    self.assertEqual(py_rep["errors"], [])
                else:
                    self.assertEqual(py_rep["errors"][0]["code"], exp_err)

                for field in (
                    "ok",
                    "family",
                    "order_level",
                    "taint",
                    "loss",
                    "fiber",
                    "phase_flags",
                    "stage",
                    "time_support",
                    "provenance",
                    "obligations",
                    "fw2_meta_denial",
                ):
                    self.assertEqual(py_rep[field], wrep[field], f"{src} field {field}")
                self.assertEqual(
                    [e["code"] for e in py_rep["errors"]],
                    [e["code"] for e in wrep["errors"]],
                )
                for lang in (SurfaceLang.ZH, SurfaceLang.MATH, SurfaceLang.ASCII):
                    printed = print_surface(lang, ast)
                    self.assertEqual(printed, wres["surfaces"][lang.value], f"{src} {lang}")
                    self.assertEqual(parse_surface(lang, printed), ast, f"{src} rt {lang}")

    def test_v4_time_support_subgroups_and_blindness_parity(self) -> None:
        expected = (
            ("已(稳)", "trivial", 2, False, False),
            ("已(稳) 且 永(律)", "dao_ji", 1, True, True),
            ("已(稳) 且 今(守)", "dao_wei", 1, False, True),
            ("今(守) 且 永(律)", "dao_jin", 1, True, True),
            ("已(稳) 且 将(达)", "dao_jin", 1, False, True),
            ("已(稳) 且 今(守) 且 将(达)", "full_v4", 0, False, True),
        )
        for src, dg, bits, fw1_mix, split_req in expected:
            rep = check_expr(parse_surface(SurfaceLang.ZH, src))
            ts = rep["time_support"]
            self.assertEqual(ts["diff_subgroup"], dg, src)
            self.assertEqual(ts["preserved_bits"], bits, src)
            self.assertEqual(ts["fw1_past_to_eternal_mix"], fw1_mix, src)
            self.assertEqual(ts["split_required"], split_req, src)
            has_v4_blind = any(b["kind"] == "temporal_v4_collapse" for b in rep["blindness_obligations"])
            self.assertEqual(has_v4_blind, split_req, src)


if __name__ == "__main__":
    unittest.main()
