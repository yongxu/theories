"""Comprehensive regression suite for Exp B2 (real Lean kernel + Astra P0/P1 counterexamples)."""
from __future__ import annotations

from dataclasses import replace
from pathlib import Path
import sys
import tempfile
import unittest

EXP_B2_DIR = Path(__file__).resolve().parent
if str(EXP_B2_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_B2_DIR))

from common import FORMAL_DIR, PHI_EXPORT_REL, run_phi_export, sha256_file  # noqa: E402
from cost_counter import audit_ast_hygiene, compute_stop2_metrics  # noqa: E402
from d_phi import DomainAnchor, eval_use  # noqa: E402
from run_exp_b2 import FROZEN_EXP_B_COST_SHA, FROZEN_EXP_B_LEDGER_SHA  # noqa: E402
from targets import (  # noqa: E402
    ModuleBundleCache,
    build_ledger_tb1,
    build_ledger_tb2,
    build_ledger_tb3,
    build_phi_tb1,
    build_phi_tb2,
    build_phi_tb3,
    build_valid_receipts,
    _base_norm,
    _base_req,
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

    def test_ast_hygiene_all_exp_b2_scripts(self) -> None:
        files = (
            EXP_B2_DIR / "common.py",
            EXP_B2_DIR / "d_ledger.py",
            EXP_B2_DIR / "d_phi.py",
            EXP_B2_DIR / "targets.py",
            EXP_B2_DIR / "cost_counter.py",
            EXP_B2_DIR / "run_exp_b2.py",
        )
        for rep in audit_ast_hygiene(files):
            self.assertEqual(rep.bare_asserts, 0, rep.path)
            self.assertEqual(rep.float_literals, 0, rep.path)
            self.assertEqual(rep.semicolons, 0, rep.path)
            self.assertEqual(rep.forbidden_imports, (), rep.path)
            self.assertEqual(rep.long_lines, (), rep.path)

    def test_p0_03_rejects_structure_anchor_and_int_bool_coercion(self) -> None:
        p2 = build_phi_tb2(self.cache)
        b2 = self.cache.bundles_for((
            ("Dao.Alignment.MultiSeasonRegen", "Dao.Alignment.MultiSeasonRegen.FisheryParams"),
            ("Dao.Alignment.MultiSeasonRegen", "Dao.Alignment.MultiSeasonRegen.BayTraj"),
            ("Dao.Alignment.MultiSeasonRegen", "Dao.Alignment.MultiSeasonRegen.multiSeasonSustainabilityIff"),
            ("Dao.Alignment.MultiSeasonRegen", "Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajZeroRegenEq"),
            ("Dao.Alignment.MultiSeasonRegen", "Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajConservation"),
            ("Dao.Alignment.MultiSeasonRegen", "Dao.Alignment.MultiSeasonRegen.sustainableCorridorInvariant"),
        ))
        l2 = build_ledger_tb2(self.cache)
        s2 = {"floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10}
        r2 = build_valid_receipts(l2, p2, b2, s2)

        # Anchor pointing to a structure instead of a theorem must fail-closed
        struct_anchor = DomainAnchor(
            "Dao.Alignment.MultiSeasonRegen",
            "Dao.Alignment.MultiSeasonRegen.FisheryParams",
            "Type",
            0,
        )
        p2_bad_anch = replace(
            p2,
            admitted_domain=replace(p2.admitted_domain, init_cover_anchor=struct_anchor),
        )
        pv_anch = eval_use(
            p2_bad_anch, r2, _base_req("att:s1"), _base_norm(), (), 50,
            export_bundles=b2, actual_state=s2,
        )
        self.assertFalse(pv_anch.passed)
        self.assertFalse(pv_anch.pre_gates["universalInitCover"])
        self.assertTrue(any("anchor_not_theorem" in r for r in pv_anch.reasons))

        # Int 1 masquerading as True in actual_state must fail strict eq bool check
        s2_int_bool = {"floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": 1, "stock": 10}
        pv_bool = eval_use(
            p2, r2, _base_req("att:s2"), _base_norm(), (), 50,
            export_bundles=b2, actual_state=s2_int_bool,
        )
        self.assertFalse(pv_bool.passed)
        self.assertFalse(pv_bool.pre_gates["actualInD"])

    def test_p0_02_rejects_generic_actual_in_d_receipt_reuse(self) -> None:
        p1 = build_phi_tb1(self.cache)
        l1 = build_ledger_tb1(self.cache)
        b1 = self.cache.bundles_for((
            ("Dao.Core.Observation", "Dao.Core.Observation.agreeRefutesClosedCert"),
            ("Dao.Core.Observation", "Dao.Core.Observation.wideningPreservesClosed"),
            ("Dao.Core.SerialStream", "Dao.Core.SerialStream.migratePreservesSafetyAndNoSilentDischarge"),
            ("Dao.Core.SerialStream", "Dao.Core.SerialStream.classOneBackwardCoverTransfersBoxSafe"),
        ))
        s1_orig = {"agree_u1_u2": True, "prop_u1": True, "prop_u2": False, "closed_cert": True}
        s1_changed = {"agree_u1_u2": True, "prop_u1": True, "prop_u2": False, "closed_cert": True}
        r1 = build_valid_receipts(l1, p1, b1, s1_orig)
        # Mutate domain_id -> domain_digest changes so stale generic actual_in_d receipt must fail
        p1_dom_changed = replace(
            p1,
            admitted_domain=replace(p1.admitted_domain, domain_id="D-TB1-MUTATED"),
        )
        pv = eval_use(
            p1_dom_changed, r1, _base_req("att:dom"), _base_norm(), (), 50,
            export_bundles=b1, actual_state=s1_changed,
        )
        self.assertFalse(pv.passed)
        self.assertTrue(any("domain_digest_mismatch" in r for r in pv.reasons))

    def test_phi_export_file_ill_typed_returns_elaborated_false(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fp = Path(tmp) / "Bad.lean"
            fp.write_text("theorem broken : Nat := \"str\"\n", encoding="utf-8")
            out = run_phi_export(("--file", str(fp)))
            self.assertIs(out.get("elaborated"), False)
            self.assertTrue(out.get("errors"))

    def test_all_real_and_file_cases_plus_stop2_metrics(self) -> None:
        results = run_all_cases(self.cache)
        self.assertGreaterEqual(len(results), 25)
        for res in results:
            self.assertTrue(res.matched, f"{res.case_id}: {res.phi_reasons} / {res.ledger_reasons}")
            if res.case_id != "FILE-neg-ill-typed-parity":
                self.assertTrue(res.elaborated, res.case_id)
        unique = [r for r in results if r.ledger_passed and not r.phi_passed]
        self.assertGreaterEqual(len(unique), 10)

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
        self.assertGreater(metrics["engine"]["phi_export_lean_m_loc"], 0)
        self.assertGreater(metrics["totals"]["r_loc_engine"], 3)


if __name__ == "__main__":
    unittest.main()
