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
    execute_pragmatics,
    parse_surface,
    print_surface,
    resolve_ab_compound,
    revise_context,
)

WORKTREE = Path(__file__).resolve().parents[3]
GOLDEN_PATH = (
    WORKTREE / "experiments/guarded-alignment-runtime/guarded_alignment/cgg_golden_v1.json"
)
WASM_PATH = (
    WORKTREE / "daoli-wasm/cgg/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm"
)
LEAN_RECEIPT_PATH = (
    WORKTREE
    / "experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/cognitive-grammar-verification.json"
)
NODE_BIN = "/opt/homebrew/Cellar/node/23.11.0/bin/node"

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

        # Run all golden requests through pure wasm32 via Node 23 in a single batch
        requests = []
        for c in cls.cases:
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
            wres = self.wasm_by_id[cid]

            if kind == "expr":
                ast = parse_surface(c["surface"], c["source"])
                py_rep = check_expr(ast)
                self.assertEqual(py_rep["ok"], c["expected_ok"], cid)
                self.assertEqual(wres["ok"], c["expected_ok"], cid)

                wrep = wres["report"]
                self.assertEqual(py_rep["family"], wrep["family"], cid)
                self.assertEqual(py_rep["order_level"], wrep["order_level"], cid)
                self.assertEqual(py_rep["taint"], wrep["taint"], cid)
                self.assertEqual(py_rep["loss"], wrep["loss"], cid)
                self.assertEqual(py_rep["fiber"], wrep["fiber"], cid)
                self.assertEqual(py_rep["phase_flags"], wrep["phase_flags"], cid)
                self.assertEqual(py_rep["stage"], wrep["stage"], cid)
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

                    # Tri-surface parity between Python printer and WASM printer
                    for lang in (SurfaceLang.ZH, SurfaceLang.MATH, SurfaceLang.ASCII):
                        py_printed = print_surface(lang, ast)
                        self.assertEqual(py_printed, wres["surfaces"][lang.value], f"{cid} {lang}")
                        self.assertEqual(parse_surface(lang, py_printed), ast, f"{cid} rt {lang}")
                    if "expected_math" in c:
                        self.assertEqual(wres["surfaces"]["math"], c["expected_math"], cid)
                    if "expected_ascii" in c:
                        self.assertEqual(wres["surfaces"]["ascii"], c["expected_ascii"], cid)
                else:
                    self.assertEqual(py_rep["errors"][0]["code"], c["expected_error"], cid)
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
                py_res = compiler_bridge_manifest()
                self.assertEqual(py_res, wres, cid)
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                self.assertEqual(wres["schema_version"], c["expected_schema_version"], cid)
                self.assertEqual(len(wres["fibers"]), c["expected_fiber_count"], cid)
                self.assertEqual(len(wres["ops"]), c["expected_ops_count"], cid)
                self.assertEqual(len(wres["speech_acts"]), c["expected_speech_act_count"], cid)


if __name__ == "__main__":
    unittest.main()
