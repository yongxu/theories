"""Comprehensive regression suite for Exp B2 post-absorption ΔΦ_min split."""
from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
from pathlib import Path
import sys
import tempfile
import unittest

EXP_B2_DIR = Path(__file__).resolve().parent
if str(EXP_B2_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_B2_DIR))

from common import (  # noqa: E402
    FORMAL_DIR,
    PHI_EXPORT_REL,
    BindingId,
    SemanticKey,
    compute_source_digest,
    compute_type_digest,
    run_phi_export,
    sha256_file,
    sha256_json,
)
from cost_counter import audit_ast_hygiene, compute_stop2_metrics  # noqa: E402
import d_ledger  # noqa: E402
from d_ledger import (  # noqa: E402
    TAINT_EFF,
    LeanKernelTarget,
    evaluate_d_ledger,
    verify_lean_export_target,
)
import d_phi  # noqa: E402
from d_phi import (  # noqa: E402
    DomainAnchor,
    EffDischarge,
    eval_domain_rules,
    evaluate_d_phi,
    verify_theorem_anchor,
)
from run_exp_b2 import FROZEN_EXP_B_COST_SHA, FROZEN_EXP_B_LEDGER_SHA  # noqa: E402
from targets import (  # noqa: E402
    ModuleBundleCache,
    _base_norm,
    _base_req,
    _mk_receipt,
    build_ledger_tb1,
    build_ledger_tb2,
    build_ledger_tb3,
    build_phi_tb1,
    build_phi_tb2,
    build_phi_tb3,
    build_valid_receipts,
    run_all_cases,
)


class ExpB2SuiteTests(unittest.TestCase):
    cache: ModuleBundleCache

    @classmethod
    def setUpClass(cls) -> None:
        cls.cache = ModuleBundleCache()

    def test_frozen_exp_b_hashes_unchanged(self) -> None:
        exp_b = EXP_B2_DIR.parent / "exp_b"
        self.assertEqual(sha256_file(exp_b / "cost_counter.py"), FROZEN_EXP_B_COST_SHA)
        self.assertEqual(sha256_file(exp_b / "d_ledger.py"), FROZEN_EXP_B_LEDGER_SHA)

    def test_no_shell_game_layer_boundary(self) -> None:
        self.assertFalse(hasattr(d_ledger, "eval_domain_rules"))
        self.assertFalse(hasattr(d_phi, "KernelObligsSpec"))
        self.assertFalse(hasattr(d_phi, "check_kernel_obligs"))
        self.assertFalse(hasattr(d_phi, "OpenSlot"))

    def test_ast_hygiene_all_exp_b2_scripts(self) -> None:
        files = (
            EXP_B2_DIR / "common.py",
            EXP_B2_DIR / "d_ledger.py",
            EXP_B2_DIR / "d_phi.py",
            EXP_B2_DIR / "targets.py",
            EXP_B2_DIR / "cost_counter.py",
            EXP_B2_DIR / "run_exp_b2.py",
            EXP_B2_DIR / "test_exp_b2.py",
        )
        for rep in audit_ast_hygiene(files):
            self.assertEqual(rep.bare_asserts, 0, rep.path)
            self.assertEqual(rep.float_literals, 0, rep.path)
            self.assertEqual(rep.semicolons, 0, rep.path)
            self.assertEqual(rep.forbidden_imports, (), rep.path)
            self.assertEqual(rep.long_lines, (), rep.path)

    def test_real_binder_indices_fixed_p0_02_and_p1_05(self) -> None:
        l1 = build_ledger_tb1(self.cache)
        l2 = build_ledger_tb2(self.cache)
        l3 = build_ledger_tb3(self.cache)
        r_map1 = {b.semantic_key.role: b for b in l1.expected_binding_ids}
        self.assertEqual(r_map1["mig"].binder_index, 15)
        self.assertEqual(r_map1["mig"].binder_name, "mig")
        self.assertEqual(r_map1["actual_in_d"].binder_index, 15)
        self.assertEqual(r_map1["actual_in_d"].binder_name, "hDx₀")
        r_map2 = {b.semantic_key.role: b for b in l2.expected_binding_ids}
        self.assertEqual(r_map2["actual_in_d"].binder_index, 1)
        self.assertEqual(r_map2["actual_in_d"].binder_name, "hInitCap")
        r_map3 = {b.semantic_key.role: b for b in l3.expected_binding_ids}
        self.assertEqual(r_map3["actual_in_d"].binder_index, 13)
        self.assertEqual(r_map3["actual_in_d"].binder_name, "hCover")
        self.assertTrue(l3.requires_handoff)

    def test_astra34_phi_export_kernel_counterexamples(self) -> None:
        code = (
            "theorem leftTest (P : Prop) (x y : P) : P ∧ P := ⟨x, y⟩\n"
            "theorem rightTest (P : Prop) (x y : P) : P ∧ P := ⟨y, x⟩\n"
            "theorem projLeft (P : Prop) (x y : P) : P := (And.intro x y).left\n"
            "abbrev CB := (Nat → Nat) → Nat\n"
            "def useCB (cb : CB) : Nat := cb (fun n => n)\n"
            "def foo.below (n : Nat) : Nat := n\n"
            "def fooNonRec (n : Nat) : Nat := foo.below n\n"
            "def sumTo (n : Nat) : Nat :=\n"
            "  let rec go : Nat → Nat → Nat\n"
            "    | 0, acc => acc\n"
            "    | k + 1, acc => go k (acc + k + 1)\n"
            "  go n 0\n"
            "theorem rightShape (P : Prop) (h : P) : P ∧ P := ⟨h, h⟩\n"
            "theorem wrongSameShape (P : Prop) (h : P) : P ∧ True := ⟨h, True.intro⟩\n"
            "theorem haveConcl (P : Prop) (h : P) : (fun (_u : P) => True) h := True.intro\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            fp = Path(tmp) / "Astra34.lean"
            fp.write_text(code, encoding="utf-8")
            bundle = run_phi_export(("--file", str(fp)))
            self.assertIs(bundle.get("elaborated"), True)
            sd = compute_source_digest(code)
            by_name = {d["declName"]: d for d in bundle["declarations"]}
            bundles = {
                k: {"elaborated": True, "declarations": [v]} for k, v in by_name.items()
            }

            # 1. leftTest vs rightTest proof-branch distinction (absorbed into M1 LeanKernelTarget)
            d_left, d_right = by_name["leftTest"], by_name["rightTest"]
            self.assertIs(d_left["proofBranchesResolved"], True)
            self.assertIs(d_right["proofBranchesResolved"], True)
            lt_left = LeanKernelTarget(
                "M",
                "leftTest",
                "theorem",
                sd,
                len(d_left["binders"]),
                "And",
                expected_type_digest=compute_type_digest(d_left),
                required_used_indices=(1, 2),
                required_branch_indices=((0, (1,)), (1, (2,))),
            )
            lt_right = replace(
                lt_left,
                decl_name="rightTest",
                expected_type_digest=compute_type_digest(d_right),
            )
            self.assertTrue(verify_lean_export_target(lt_left, bundles["leftTest"])[0])
            ok_r, errs_r, _ = verify_lean_export_target(lt_right, bundles["rightTest"])
            self.assertFalse(ok_r)
            self.assertTrue(any("branch_proof_missing" in e for e in errs_r))

            # 2. (And.intro x y).left projection reduction drops y
            d_proj = by_name["projLeft"]
            lt_proj = LeanKernelTarget(
                "M",
                "projLeft",
                "theorem",
                sd,
                len(d_proj["binders"]),
                None,
                expected_type_digest=compute_type_digest(d_proj),
                required_used_indices=(1, 2),
            )
            ok_p, errs_p, _ = verify_lean_export_target(lt_proj, bundles["projLeft"])
            self.assertFalse(ok_p)
            self.assertIn("binder_unused_in_value:projLeft:2", errs_p)

            # 3. abbrev CB unfolded -> higher-order detected
            d_cb = by_name["useCB"]
            lt_cb = LeanKernelTarget(
                "M",
                "useCB",
                "def",
                sd,
                len(d_cb["binders"]),
                "Nat",
                expected_type_digest=compute_type_digest(d_cb),
                required_used_indices=(0,),
            )
            ok_cb, errs_cb, _ = verify_lean_export_target(lt_cb, bundles["useCB"])
            self.assertFalse(ok_cb)
            self.assertIn("forbidden_higher_order:useCB:0", errs_cb)

            # 4. fooNonRec (foo.below) vs let rec go
            d_nr, d_rec = by_name["fooNonRec"], by_name["sumTo"]
            self.assertIs(d_nr["isRecursive"], False)
            self.assertIs(d_rec["isRecursive"], True)
            self.assertTrue(
                verify_lean_export_target(
                    LeanKernelTarget(
                        "M",
                        "fooNonRec",
                        "def",
                        sd,
                        len(d_nr["binders"]),
                        "Nat",
                        expected_type_digest=compute_type_digest(d_nr),
                        required_used_indices=(0,),
                    ),
                    bundles["fooNonRec"],
                )[0]
            )
            ok_rec, errs_rec, _ = verify_lean_export_target(
                LeanKernelTarget(
                    "M",
                    "sumTo",
                    "def",
                    sd,
                    len(d_rec["binders"]),
                    "Nat",
                    expected_type_digest=compute_type_digest(d_rec),
                    required_used_indices=(0,),
                ),
                bundles["sumTo"],
            )
            self.assertFalse(ok_rec)
            self.assertIn("forbidden_recursive:sumTo", errs_rec)

            # 5. Unrelated theorem anchor swap & DomainAnchor conclusion-term verification
            d_rs, d_ws = by_name["rightShape"], by_name["wrongSameShape"]
            self.assertEqual(d_rs["typeHead"], d_ws["typeHead"])
            self.assertEqual(len(d_rs["binders"]), len(d_ws["binders"]))
            swapped_anch = DomainAnchor(
                "M",
                "wrongSameShape",
                "And",
                2,
                compute_type_digest(d_rs),
                required_conclusion_terms=("And",),
            )
            ok_a, errs_a, _ = verify_theorem_anchor(swapped_anch, bundles)
            self.assertFalse(ok_a)
            self.assertTrue(any("type_digest_mismatch" in e for e in errs_a))

            empty_terms_anch = DomainAnchor("M", "rightShape", "And", 2, compute_type_digest(d_rs))
            ok_et, errs_et, _ = verify_theorem_anchor(empty_terms_anch, bundles)
            self.assertFalse(ok_et)
            self.assertTrue(any("anchor_missing_conclusion_terms" in e for e in errs_et))

            bad_term_anch = DomainAnchor(
                "M",
                "rightShape",
                "And",
                2,
                compute_type_digest(d_rs),
                required_conclusion_terms=("ViabilityKernel",),
            )
            ok_bt, errs_bt, _ = verify_theorem_anchor(bad_term_anch, bundles)
            self.assertFalse(ok_bt)
            self.assertTrue(any("anchor_conclusion_mismatch" in e for e in errs_bt))

            # 6. haveConcl beta-redex in conclusion drops dead h from conclusionUsedFVars
            d_hc = by_name["haveConcl"]
            self.assertEqual(d_hc["conclusionPretty"], "True")
            self.assertEqual(d_hc["conclusionUsedFVars"], [])

    def test_astra34_domain_empty_targets_slot_ref_empty_and_taint_eff_discharge(self) -> None:
        # 1. strict_member closes 1 in (True,) in eval_domain_rules
        ok_in, errs_in = eval_domain_rules({"ok": 1}, {"ok": ("in", (True,))})
        self.assertFalse(ok_in)
        self.assertIn("domain_in_fail:ok", errs_in)

        p1, l1 = build_phi_tb1(self.cache), build_ledger_tb1(self.cache)
        b1 = self.cache.bundles_for((
            ("Dao.Core.Observation", "Dao.Core.Observation.agreeRefutesClosedCert"),
            ("Dao.Core.Observation", "Dao.Core.Observation.wideningPreservesClosed"),
            (
                "Dao.Core.SerialStream",
                "Dao.Core.SerialStream.migratePreservesSafetyAndNoSilentDischarge",
            ),
            (
                "Dao.Core.SerialStream",
                "Dao.Core.SerialStream.classOneBackwardCoverTransfersBoxSafe",
            ),
        ))
        s1 = {"agree_u1_u2": True, "prop_u1": True, "prop_u2": False, "closed_cert": True}
        r1 = build_valid_receipts(l1, p1, b1, s1)

        # 2. Empty lean_targets rejected fail-closed
        pv_empty_lt = evaluate_d_phi(
            replace(l1, lean_targets=()),
            p1,
            r1,
            _base_req("att:e"),
            _base_norm(),
            (),
            50,
            export_bundles=b1,
            actual_state=s1,
        )
        self.assertFalse(pv_empty_lt.passed)
        self.assertIn("missing_lean_targets", pv_empty_lt.reasons)

        # 3. slot_ref="" refute caught by BOTH D-Ledger (Refuted) and D-Phi (Reopened(Refuted))
        ref_rec = _mk_receipt(
            "ref:blank",
            41,
            l1.expected_binding_ids[0],
            10,
            "prop_predicate",
            "stage_1",
            {"refute": "blank_slot"},
            slot_ref="",
            polarity="refute",
        )
        lv_ref = evaluate_d_ledger(
            l1, r1 + (ref_rec,), _base_req("att:r"), _base_norm(), (), 50,
            export_bundles=b1, actual_state=s1,
        )
        pv_ref = evaluate_d_phi(
            l1, p1, r1 + (ref_rec,), _base_req("att:r"), _base_norm(), (), 50,
            export_bundles=b1, actual_state=s1,
        )
        self.assertFalse(lv_ref.passed)
        self.assertEqual(lv_ref.verdict, "Refuted")
        self.assertFalse(pv_ref.passed)
        self.assertTrue(pv_ref.use_state.startswith("Reopened(Refuted,"))

        # 4. binder_index=999 rejected by BOTH D-Ledger and D-Phi
        oob_bid = replace(l1.expected_binding_ids[0], binder_index=999)
        r1_oob = (replace(r1[0], binding_id=oob_bid),) + r1[1:]
        lv_oob = evaluate_d_ledger(
            l1, r1_oob, _base_req("att:o"), _base_norm(), (), 50,
            export_bundles=b1, actual_state=s1,
        )
        pv_oob = evaluate_d_phi(
            l1, p1, r1_oob, _base_req("att:o"), _base_norm(), (), 50,
            export_bundles=b1, actual_state=s1,
        )
        self.assertFalse(lv_oob.passed)
        self.assertFalse(pv_oob.passed)
        self.assertTrue(any("binder_index_out_of_range" in r for r in lv_oob.reasons))
        self.assertTrue(any("binder_index_out_of_range" in r for r in pv_oob.reasons))

        # 5. UNBUNDLED_EXTRA_SLOT_999 & sk.epoch mismatch rejected fail-closed
        sk_unreg = SemanticKey(
            l1.expected_target_ref, 1, "unbundled", l1.expected_scope, l1.expected_unit,
            l1.expected_source, "Prop",
        )
        bid_unreg = BindingId(
            "Dao.Core.Observation", "M.unbundled", "theorem", 999, "bad",
            "a" * 64, "b" * 64, sk_unreg, "_uniq.999",
        )
        pl_unreg = {"arm": "shared", "slot": "s_unreg", "target_ref": l1.expected_target_ref}
        rec_unreg = _mk_receipt(
            "r:unreg", 42, bid_unreg, 1000, l1.expected_unit, l1.expected_window, pl_unreg,
            slot_ref="s_unreg", actual_state_digest=sha256_json(s1),
        )
        pv_unreg = evaluate_d_phi(
            replace(l1, expected_binding_ids=l1.expected_binding_ids + (bid_unreg,)),
            p1,
            r1 + (rec_unreg,),
            _base_req("att:u"),
            _base_norm(),
            (),
            50,
            export_bundles=b1,
            actual_state=s1,
        )
        self.assertFalse(pv_unreg.passed)
        self.assertTrue(any("receipt_unregistered_lean_decl" in r for r in pv_unreg.reasons))
        self.assertTrue(any("spec_binding_missing_lean_target" in r for r in pv_unreg.reasons))

        bad_ep_bid = replace(
            l1.expected_binding_ids[0],
            semantic_key=replace(l1.expected_binding_ids[0].semantic_key, epoch=99),
        )
        pv_ep = evaluate_d_phi(
            replace(l1, expected_binding_ids=(bad_ep_bid,) + l1.expected_binding_ids[1:]),
            p1,
            r1,
            _base_req("att:ep"),
            _base_norm(),
            (),
            50,
            export_bundles=b1,
            actual_state=s1,
        )
        self.assertFalse(pv_ep.passed)
        self.assertTrue(any("semantic_key_epoch_mismatch" in r for r in pv_ep.reasons))

        # 6. TAINT_EFF discharged cleanly with valid termination_anchor; dep_edges cycle fails Gate C
        l1_eff = replace(l1, binding_taints=(("hAgree", TAINT_EFF),))
        p1_eff_ok = replace(
            p1,
            eff_discharges=(EffDischarge("hAgree", True, p1.admitted_domain.init_cover_anchor),),
        )
        pv_eff_ok = evaluate_d_phi(
            l1_eff, p1_eff_ok, r1, _base_req("att:eff"), _base_norm(), (), 50,
            export_bundles=b1, actual_state=s1,
        )
        self.assertTrue(pv_eff_ok.passed, pv_eff_ok.reasons)
        self.assertTrue(pv_eff_ok.wall_taint.pure_s1)

        p1_cyc = replace(p1, dep_edges=p1.dep_edges + (("hAgree", "actual_in_d"),))
        pv_cyc = evaluate_d_phi(
            l1, p1_cyc, r1, _base_req("att:cyc"), _base_norm(), (), 50,
            export_bundles=b1, actual_state=s1,
        )
        self.assertFalse(pv_cyc.passed)
        self.assertFalse(pv_cyc.pre_gates["antiCircularity"])

    def test_all_real_and_file_cases_plus_view_a_and_view_b_stop2(self) -> None:
        results = run_all_cases(self.cache)
        self.assertEqual(len(results), 36)
        for res in results:
            self.assertTrue(res.matched, f"{res.case_id}: {res.phi_reasons} / {res.ledger_reasons}")
            if res.case_id != "FILE-neg-ill-typed-parity":
                self.assertTrue(res.elaborated, res.case_id)
        pos_cases = [r for r in results if r.ledger_passed and r.phi_passed]
        base4_catches = [r for r in results if not r.ledger_passed and not r.phi_passed]
        dom_caps = [
            r for r in results
            if r.ledger_passed and not r.phi_passed and r.category == "phi_unique_domain"
        ]
        con_caps = [
            r for r in results
            if r.ledger_passed and not r.phi_passed and r.category == "phi_unique_contract"
        ]
        self.assertEqual(len(pos_cases), 6)
        self.assertEqual(len(base4_catches), 24)
        self.assertEqual(len(dom_caps), 4)
        self.assertEqual(len(con_caps), 2)

        ledger_specs = {
            "T-B1": build_ledger_tb1(self.cache),
            "T-B2": build_ledger_tb2(self.cache),
            "T-B3": build_ledger_tb3(self.cache),
        }
        phi_specs = {
            "T-B1": build_phi_tb1(self.cache),
            "T-B2": build_phi_tb2(self.cache),
            "T-B3": build_phi_tb3(self.cache),
        }
        metrics = compute_stop2_metrics(
            EXP_B2_DIR, FORMAL_DIR / PHI_EXPORT_REL, ledger_specs, phi_specs,
        )
        tot = metrics["totals"]
        self.assertEqual(tot["r_audit"], "PENDING_REAL_HUMAN_TIMING")
        self.assertLessEqual(tot["r_loc_view_a"], Fraction(3, 1))
        self.assertLessEqual(tot["r_spec_view_a"], Fraction(3, 1))
        self.assertLessEqual(tot["r_loc_view_b"], Fraction(3, 1))
        self.assertLessEqual(tot["r_spec_view_b"], Fraction(3, 1))
        self.assertFalse(tot["stop2_s2b_triggered"])


if __name__ == "__main__":
    unittest.main()
