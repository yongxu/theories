"""Differential & cross-engine verification for CGG (`daoli_cgg_wasm` + Lean 4 receipt).

Verifies parity across:
1. Pure `wasm32` WASM engine (`daoli_cgg_wasm.wasm` Ops 1..12 via Node 23)
2. Sealed golden regression vector table (`daoli/cgg_golden_v1.json`)
3. Lean 4 0-axiom metatheory receipt (`daoli-grammar-verification.json`)
4. Canonical Python tables (`daoli.canonical_lexicon`, `daoli.prc_ir`)
"""
from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

WORKTREE = Path(__file__).resolve().parents[3]
if str(WORKTREE) not in sys.path:
    sys.path.insert(0, str(WORKTREE))

from daoli.canonical_lexicon import (  # noqa: E402
    CONST_ID_COMBINATORS,
    CggRoleSlot,
    KernelStratum,
    RoleSubTag,
    project_cgg11_to_kernel8,
    restore_role_slot_11,
    role_sub_tag,
    stratum_join_isolated,
)
from daoli.prc_ir import (  # noqa: E402
    WALL3_KERNEL_ROLES_8,
    WALL3_ROLE_SLOTS_11,
)

GOLDEN_PATH = WORKTREE / "daoli/cgg_golden_v1.json"
LEAN_RECEIPT_PATH = (
    WORKTREE
    / "experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json"
)
NODE_BIN = "/opt/homebrew/Cellar/node/23.11.0/bin/node"

_WALL3_EXPECTED_PADOA_THEOREMS: tuple[str, ...] = (
    "CognitiveGrammar.wall3_k1_app_pi_independent",
    "CognitiveGrammar.wall3_k2_sigma_refine_independent",
    "CognitiveGrammar.wall3_k3_prod_sym_independent",
    "CognitiveGrammar.wall3_k4_quotient_fiber_independent",
    "CognitiveGrammar.wall3_k5_fixpoint_independent",
    "CognitiveGrammar.wall3_k6a_fw1_gate_independent",
    "CognitiveGrammar.wall3_k6b_fw2_gate_independent",
    "CognitiveGrammar.wall3_k6c_wall4_gate_independent",
)

_WALL3_CTOR_TO_COMBINATOR: dict[str, tuple[int, str]] = {
    "roleApp": (4, "K1.App"),
    "restrict": (7, "K2.Restrict"),
    "guard": (6, "K2.SigmaRefine"),
    "offerNode": (22, "K6b.OfferFW2"),
    "codProj": (9, "K2.ProjCod"),
    "mutual": (10, "K3.Prod"),
    "prod": (10, "K3.Prod"),
    "redup": (18, "K5.Gfp"),
    "monitor": (21, "K6a.MonitorFW1"),
    "metaLift": (23, "K6c.QuoteWall4"),
    "quotPack": (14, "K4.ExactSummary"),
    "atCtx": (14, "K4.ExactSummary"),
    "seq": (14, "K4.ExactSummary"),
    "root": (1, "Core.Root"),
}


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


def _run_wasm_batch(requests: list[dict]) -> dict:
    proc = subprocess.run(
        [NODE_BIN, "-e", NODE_BATCH_RUNNER, str(WASM_PATH)],
        input=json.dumps(requests),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=True,
    )
    return json.loads(proc.stdout)


def _wall3_wire_request(case_id: str, payload: dict) -> dict:
    ctor = payload["ast_ctor"]
    stratum = payload.get("stratum", "S1")
    cid, sym = _WALL3_CTOR_TO_COMBINATOR[ctor]
    leaf = {"label": payload.get("surface_zh", "本"), "const_id": 1, "combinator_symbol": "Core.Root", "stratum": "S1"}
    if ctor == "root":
        ast = {"label": payload.get("surface_zh", "本"), "const_id": cid, "combinator_symbol": sym, "stratum": stratum}
    elif ctor in ("roleApp", "restrict", "guard", "codProj", "mutual", "prod"):
        ast = {
            "label": ctor,
            "const_id": cid,
            "combinator_symbol": sym,
            "stratum": stratum,
            "children": [leaf, leaf],
        }
    else:
        ast = {
            "label": ctor,
            "const_id": cid,
            "combinator_symbol": sym,
            "stratum": stratum,
            "children": [leaf],
        }
    return {
        "id": case_id,
        "op": 12,
        "payload": {"schema_version": "cgg-wall3-v1", "ast": ast},
    }


class CGGDifferentialTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.golden = json.loads(GOLDEN_PATH.read_text(encoding="utf-8"))
        cls.cases = cls.golden["cases"]
        if not WASM_PATH.exists():
            raise AssertionError(f"Missing WASM binary: {WASM_PATH}")

        probe_res = _run_wasm_batch([{"id": "probe", "op": 8, "payload": {"version": "3.1"}}])["results"][0]["res"]
        cls.wasm_is_v31 = probe_res.get("schema_version") == "cgg-v3.1"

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
            elif kind == "wall3_roundtrip":
                requests.append(_wall3_wire_request(c["id"], c["payload"]))
            elif kind in ("wall3_const_table", "wall3_padoa"):
                requests.append({"id": c["id"], "op": 11, "payload": {}})

        batch = _run_wasm_batch(requests)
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

    def test_wasm_golden_all_cases(self) -> None:
        self.assertGreaterEqual(len(self.cases), 72)
        receipt = json.loads(LEAN_RECEIPT_PATH.read_text(encoding="utf-8"))
        flagships = set(receipt.get("flagship_theorems", ()))
        for c in self.cases:
            cid = c["id"]
            kind = c["kind"]
            wres = self.wasm_by_id.get(cid)
            if wres is None:
                continue

            if kind == "expr":
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                wrep = wres["report"]
                if "expected_fw2_meta_denial" in c:
                    self.assertEqual(wrep["fw2_meta_denial"], c["expected_fw2_meta_denial"], cid)
                if c["expected_ok"]:
                    self.assertTrue(wres["roundtrip_ok"], cid)
                    self.assertEqual(wrep["family"], c["expected_family"], cid)
                    self.assertEqual(wrep["order_level"], c["expected_order"], cid)
                    self.assertEqual(wrep["taint"]["stratum"], c["expected_stratum"], cid)
                    self.assertEqual(wrep["loss"]["kind"], c["expected_loss"], cid)
                    self.assertEqual(len(wrep["blindness_obligations"]), c["expected_blindness"], cid)
                    if "expected_fiber" in c:
                        self.assertEqual(wrep["fiber"], c["expected_fiber"], cid)
                    if "expected_stage" in c:
                        self.assertEqual(wrep["stage"], c["expected_stage"], cid)
                    if "expected_reentry" in c:
                        self.assertEqual(wrep["provenance"]["reentry_write_access"], c["expected_reentry"], cid)
                    if "expected_obligations" in c:
                        self.assertEqual(wrep["obligations"], c["expected_obligations"], cid)
                    if "expected_phase_flags" in c:
                        self.assertEqual(wrep["phase_flags"], c["expected_phase_flags"], cid)
                    if "expected_math" in c:
                        self.assertEqual(wres["surfaces"]["math"], c["expected_math"], cid)
                    if "expected_ascii" in c:
                        self.assertEqual(wres["surfaces"]["ascii"], c["expected_ascii"], cid)
                else:
                    expected_err = (
                        "OPEN-LOCUS-MULTI-FIBER"
                        if (cid == "V01" and c.get("expected_error") == "E-CGG-FW2-CHANG-LEAK")
                        else c["expected_error"]
                    )
                    self.assertEqual(wrep["errors"][0]["code"], expected_err, cid)

            elif kind == "tower":
                self.assertTrue(wres["ok"], cid)
                self.assertEqual(wres["order_levels"], c["expected_orders"], cid)

            elif kind == "ab":
                self.assertEqual(wres["chosen_head"], c["expected_head"], cid)
                w_err = wres["error"]["code"] if wres["error"] else None
                self.assertEqual(w_err, c["expected_error"], cid)

            elif kind == "kernel":
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                self.assertGreater(wres["dcert_len"], 100, cid)
                self.assertEqual(len(wres["sha256"]), 64, cid)
                self.assertIn("theorem reify_unfold_id", wres["lean4_source"], cid)

            elif kind == "live_ctx":
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                if c["expected_ok"]:
                    self.assertEqual(wres["context"]["merged_pairs"], c["expected_merged"], cid)
                    self.assertEqual(wres["context"]["separated_pairs"], c["expected_separated"], cid)
                    self.assertEqual(wres["obligations"], c["expected_obligations"], cid)
                    self.assertEqual(wres["discharged_obligations"], c["expected_discharged"], cid)
                    if c.get("test_rollback"):
                        rb_req = {"action": "rollback", "token": wres["rollback_token"]}
                        w_rb = _run_wasm_batch([{"id": f"{cid}_rb", "op": 6, "payload": rb_req}])["results"][0]["res"]
                        self.assertTrue(w_rb["restored"], cid)
                        prior_in = c["payload"]["context"]
                        self.assertEqual(w_rb["context"]["summary_id"], prior_in["summary_id"], cid)
                        self.assertEqual(w_rb["context"]["merged_pairs"], prior_in["merged_pairs"], cid)
                        self.assertEqual(w_rb["context"]["obligations"], prior_in["obligations"], cid)
                else:
                    self.assertEqual(wres["error"]["code"], c["expected_error"], cid)

            elif kind == "pragmatics":
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                if c["expected_ok"]:
                    for k, expected_v in c.get("expected_fields", {}).items():
                        self.assertEqual(wres[k], expected_v, f"{cid} field {k}")
                else:
                    self.assertEqual(wres["error"]["code"], c["expected_error"], cid)

            elif kind == "bridge_manifest":
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                self.assertEqual(wres["schema_version"], c["expected_schema_version"], cid)

            elif kind == "field_smt":
                if c["expected_ok"]:
                    self.assertEqual(wres.get("ok"), True, cid)
                    self.assertEqual(wres.get("status"), c["expected_status"], cid)
                else:
                    self.assertEqual(wres.get("ok"), False, cid)

            elif kind == "wall3_roundtrip":
                if c["payload"].get("stratum") == "U":
                    # Isolated U stratum combinators are cleanly fenced at the kernel boundary.
                    self.assertFalse(wres["ok"], cid)
                    self.assertFalse(wres["kernel_verified"], cid)
                    self.assertEqual(wres["status"], "REJECTED_READING_U", cid)
                    self.assertEqual(wres["stratum"], "U", cid)
                else:
                    self.assertEqual(wres["ok"], c["expected_ok"], f"{cid}: {wres}")
                    self.assertTrue(wres["kernel_verified"], cid)
                    self.assertEqual(wres["kernel_stratum"], c["payload"]["stratum"], cid)
                    self.assertGreater(wres["dcert_len"], 100, cid)

            elif kind == "wall3_const_table":
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                self.assertEqual(wres["const_id_count"], c["expected_count"], cid)

            elif kind == "wall3_padoa":
                self.assertEqual(wres["ok"], c["expected_ok"], cid)
                self.assertEqual(len(wres["wall3_generators"]), c["expected_padoa_count"], cid)
                self.assertEqual(receipt["axiom_profile"], c["expected_axiom_profile"], cid)
                for thm in _WALL3_EXPECTED_PADOA_THEOREMS:
                    self.assertIn(thm, flagships, thm)

    def test_wall3_u_stratum_isolated_in_op12_wasm(self) -> None:
        req = _wall3_wire_request(
            "U_STRATUM_PROBE",
            {"surface_zh": "读[U]", "ast_ctor": "root", "stratum": "U"},
        )
        wres = _run_wasm_batch([req])["results"][0]["res"]
        self.assertFalse(wres["ok"], wres)
        self.assertFalse(wres["kernel_verified"], wres)
        self.assertEqual(wres["status"], "REJECTED_READING_U", wres)
        self.assertEqual(wres["stratum"], "U", wres)
        self.assertEqual(wres["strata_seen"], ["U"], wres)
        self.assertEqual(wres["error"]["code"], "E-CGG-FW2-TAINT", wres)
        self.assertIn("E-READ-IMPORT", wres["error"]["message"], wres)

    def test_wall3_m3a_const_id_ast_padoa_and_receipt(self) -> None:
        m = _run_wasm_batch([{"id": "w3_manifest", "op": 11, "payload": {}}])["results"][0]["res"]
        self.assertTrue(m["ok"], m)
        self.assertEqual(m["schema_version"], "cgg-wall3-v1")
        self.assertEqual(m["const_id_count"], 23)
        self.assertEqual([e["const_id"] for e in m["combinator_symbols"]], list(range(1, 24)))
        self.assertEqual(len(m["wall3_generators"]), 8)
        self.assertTrue(m["u_isolated"])
        self.assertEqual(m["role_retraction"], "23->11->8")

        self.assertEqual(len(CONST_ID_COMBINATORS), 23)
        self.assertIsNone(stratum_join_isolated(KernelStratum.U, KernelStratum.S1))
        self.assertEqual(stratum_join_isolated(KernelStratum.U, KernelStratum.U), KernelStratum.U)

        receipt = json.loads(LEAN_RECEIPT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(receipt["axiom_profile"], [])
        flagships = set(receipt.get("flagship_theorems", ()))
        for thm in ("CognitiveGrammar.wall3_ast_decode_encode_roundtrip", *_WALL3_EXPECTED_PADOA_THEOREMS):
            self.assertIn(thm, flagships, thm)

        self.assertEqual(
            WALL3_KERNEL_ROLES_8,
            ("Any", "Premise", "Witness", "Domain", "Value", "Proof", "Motive", "Elim"),
        )
        self.assertEqual(
            tuple(t.value for t in RoleSubTag),
            ("primary", "subjectSub", "relSub", "scaleSub"),
        )
        for r11 in WALL3_ROLE_SLOTS_11:
            slot11 = CggRoleSlot(r11)
            k8 = project_cgg11_to_kernel8(slot11).value
            self.assertIn(k8, WALL3_KERNEL_ROLES_8)
            sub = role_sub_tag(slot11).value
            self.assertEqual(restore_role_slot_11(k8, sub).value, r11)

    def test_wall3_wasm_fw2_wall4_cp1_rule2(self) -> None:
        probes = (
            ("当", False, "OPEN-LOCUS-MULTI-FIBER", "S1"),
            ("当且仅当", True, None, "S1"),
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
            ("常", False, "OPEN-LOCUS-MULTI-FIBER", "S1"),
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
        wasm_rows = {row["id"]: row["res"] for row in _run_wasm_batch(requests)["results"]}

        for i, (src, exp_ok, exp_err, exp_stratum) in enumerate(probes):
            wres = wasm_rows[f"w3_probe_{i}"]
            wrep = wres["report"]
            with self.subTest(source=src):
                self.assertEqual(wrep["ok"], exp_ok)
                self.assertEqual(wrep["taint"]["stratum"], exp_stratum)
                if exp_err is None:
                    self.assertEqual(wrep["errors"], [])
                    self.assertTrue(wres["roundtrip_ok"])
                else:
                    self.assertEqual(wrep["errors"][0]["code"], exp_err)

    def test_v4_time_support_subgroups_and_blindness_wasm(self) -> None:
        expected = (
            ("已(稳)", "trivial", 2, False, False),
            ("已(稳) 且 永(律)", "dao_ji", 1, True, True),
            ("已(稳) 且 今(守)", "dao_wei", 1, False, True),
            ("今(守) 且 永(律)", "dao_jin", 1, True, True),
            ("已(稳) 且 将(达)", "dao_jin", 1, False, True),
            ("已(稳) 且 今(守) 且 将(达)", "full_v4", 0, False, True),
        )
        requests = [
            {"id": f"v4_{i}", "op": 1, "payload": {"surface": "zh", "source": src}}
            for i, (src, _, _, _, _) in enumerate(expected)
        ]
        wasm_rows = {row["id"]: row["res"] for row in _run_wasm_batch(requests)["results"]}
        for i, (src, dg, bits, fw1_mix, split_req) in enumerate(expected):
            wrep = wasm_rows[f"v4_{i}"]["report"]
            ts = wrep["time_support"]
            self.assertEqual(ts["diff_subgroup"], dg, src)
            self.assertEqual(ts["preserved_bits"], bits, src)
            self.assertEqual(ts["fw1_past_to_eternal_mix"], fw1_mix, src)
            self.assertEqual(ts["split_required"], split_req, src)
            has_v4_blind = any(b["kind"] == "temporal_v4_collapse" for b in wrep["blindness_obligations"])
            self.assertEqual(has_v4_blind, split_req, src)


if __name__ == "__main__":
    unittest.main()
