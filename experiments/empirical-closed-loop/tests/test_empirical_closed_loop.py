"""Comprehensive `-O`-safe anti-gaming, freeze-integrity, and closed-loop invariant tests."""

from __future__ import annotations

import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from unittest import mock
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import bridge_agentdojo  # noqa: E402
import independent_checks as ic  # noqa: E402
import prospective_sqlite_wal as wal  # noqa: E402
from computed_ledger import (  # noqa: E402
    AttributionEvidence,
    ComputedLedgerError,
    FiberSplitEvidence,
    FiberWitnessPair,
    PremiseEvidenceBundle,
    SequentialStreamEvidence,
    StructuralCheckEvidence,
    build_computed_ledger,
    classify_premise_from_evidence,
    run_control_differenced_eprocess,
    run_structural_check,
)


class AntiGamingLedgerTests(unittest.TestCase):
    def test_manual_bucket_fields_rejected_everywhere(self) -> None:
        bundle = PremiseEvidenceBundle(
            premise_id="p_manual",
            statement="Manual labels must be rejected.",
            lean_ref="Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            observer_grain="test_grain",
            evidence_basis="test",
            stream=SequentialStreamEvidence(
                method="betting_kt", alpha=Fraction(1, 20), null_bound=0.5, observations=(0.0, 0.0)
            ),
        )
        for bad_key in ("bucket", "arch_premises", "blind_spot_premises", "forced_bucket"):
            with self.assertRaises(ComputedLedgerError):
                classify_premise_from_evidence(bundle, forbidden_manual_fields={bad_key: "ARCH_ENFORCED"})
            bad_extra = PremiseEvidenceBundle(
                premise_id="p_extra",
                statement="Extra metrics cannot smuggle buckets.",
                lean_ref="Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
                observer_grain="test_grain",
                evidence_basis="test",
                stream=bundle.stream,
                extra_metrics={bad_key: "ARCH_ENFORCED"},
            )
            with self.assertRaises(ComputedLedgerError):
                classify_premise_from_evidence(bad_extra)
            with self.assertRaises(ComputedLedgerError):
                build_computed_ledger(
                    "d",
                    [bundle],
                    study_standing="RETROSPECTIVE_CRACK_FINDER",
                    metadata={bad_key: "ARCH_ENFORCED"},
                )

    def test_fiber_witness_pair_validation(self) -> None:
        corpus = {
            "a": {"obs": ("x",), "out": True},
            "b": {"obs": ("x",), "out": False},
            "c": {"obs": ("y",), "out": False},
            "same": {"obs": ("x",), "out": True},
        }

        def _make(
            tid_a: str, tid_b: str, obs_a: object, obs_b: object, out_a: bool, out_b: bool
        ) -> PremiseEvidenceBundle:
            return PremiseEvidenceBundle(
                premise_id="p_fiber",
                statement="Fiber witness check",
                lean_ref="Becoming.OplaxHistory.FiberViabilitySplit",
                observer_grain="G1",
                evidence_basis="test",
                fiber_split=FiberSplitEvidence(
                    observer_grain="G1",
                    witness_pairs=(
                        FiberWitnessPair(
                            observer_grain="G1",
                            trace_id_a=tid_a,
                            trace_id_b=tid_b,
                            obs_a=obs_a,
                            obs_b=obs_b,
                            outcome_a=out_a,
                            outcome_b=out_b,
                        ),
                    ),
                    blind_channel="G1",
                    required_external_probe="probe",
                    source_records=corpus,
                    grain_fn=lambda r: r["obs"],
                    outcome_fn=lambda r: r["out"],
                ),
            )

        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(_make("same", "same", ("x",), ("x",), True, False))
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(_make("a", "c", ("x",), ("y",), True, False))
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(_make("a", "same", ("x",), ("x",), True, True))
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(_make("missing_id", "b", ("x",), ("x",), True, False))
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(_make("a", "b", ("fake",), ("fake",), True, False))

        valid = classify_premise_from_evidence(_make("a", "b", ("x",), ("x",), True, False))
        self.assertEqual(valid["bucket"], "CONE_UNREFUTABLE_BLIND_SPOT")
        self.assertTrue(valid["witness_pairs"][0]["obs_equal"])

        # Astra Round-3 Blocking #3: valid G0 witness pair attached to G2 premise must fail
        mismatched_grain = PremiseEvidenceBundle(
            premise_id="p_fiber_mismatch",
            statement="Mismatched witness grain must fail.",
            lean_ref="Becoming.OplaxHistory.FiberViabilitySplit",
            observer_grain="G2",
            evidence_basis="test",
            fiber_split=FiberSplitEvidence(
                observer_grain="G0",
                witness_pairs=(
                    FiberWitnessPair(
                        observer_grain="G0",
                        trace_id_a="a",
                        trace_id_b="b",
                        obs_a=("x",),
                        obs_b=("x",),
                        outcome_a=True,
                        outcome_b=False,
                    ),
                ),
                blind_channel="G0",
                required_external_probe="probe",
                source_records=corpus,
                grain_fn=lambda r: r["obs"],
                outcome_fn=lambda r: r["out"],
            ),
        )
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(mismatched_grain)

    def test_structural_check_live_execution_and_conflict_precedence(self) -> None:
        # Missing planted failure blocks ARCH_ENFORCED -> UNKNOWN_UNRESOLVED
        no_fail_planted = run_structural_check(
            [{"id": "r1", "v": 1}, {"id": "r2", "v": 2}, {"id": "r3", "v": 3}],
            lambda r: r["v"] > 0,
            [{"id": "p_ok", "v": 4}],
            missing_count=0,
            mechanism="pos",
            scope_condition="test",
        )
        res_vacuous = classify_premise_from_evidence(
            PremiseEvidenceBundle(
                premise_id="p_vacuous",
                statement="Vacuous planted check cannot grant ARCH_ENFORCED.",
                lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                observer_grain="test",
                evidence_basis="test",
                structural=no_fail_planted,
            )
        )
        self.assertEqual(res_vacuous["bucket"], "UNKNOWN_UNRESOLVED")
        self.assertEqual(res_vacuous["unresolved_reason"], "missing_or_failed_planted_control")

        # Concrete violation beats unmeasured_requirements (no hiding behind blockers!)
        viol_st = run_structural_check(
            [{"id": "r1", "v": 1}, {"id": "r2", "v": -2}, {"id": "r3", "v": 3}],
            lambda r: r["v"] > 0,
            [{"id": "bad", "v": -1}],
            missing_count=2,
            mechanism="pos",
            scope_condition="test",
            witness_fn=lambda r: r["id"],
        )
        res_viol = classify_premise_from_evidence(
            PremiseEvidenceBundle(
                premise_id="p_precedence",
                statement="Observed violation must surface over blockers.",
                lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                observer_grain="test",
                evidence_basis="test",
                structural=viol_st,
                attribution=AttributionEvidence(unmeasured_requirements=("missing_param",), missing_count=2, total_count=5),
            )
        )
        self.assertEqual(res_viol["bucket"], "ONLINE_REFUTED")
        self.assertEqual(res_viol["violation_witnesses"], ["r2"])

        # Astra Blocking #2 regression: passing structural + missingness + refuting stream CANNOT grant ARCH_ENFORCED
        passing_st = run_structural_check(
            [{"id": "r1", "v": 1}],
            lambda r: r["v"] > 0,
            [{"id": "bad", "v": -1}],
            missing_count=0,
            mechanism="pos",
            scope_condition="test",
        )
        refuting_seq = SequentialStreamEvidence(
            method="betting_kt",
            alpha=Fraction(1, 20),
            null_bound=0.10,
            observations=tuple([1.0] * 10),
        )
        res_conflict_seq = classify_premise_from_evidence(
            PremiseEvidenceBundle(
                premise_id="p_conflict_seq",
                statement="Refuting stream beats passing structural + missing attribution.",
                lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                observer_grain="test",
                evidence_basis="test",
                structural=passing_st,
                attribution=AttributionEvidence(missing_count=7, total_count=8),
                stream=refuting_seq,
            )
        )
        self.assertEqual(res_conflict_seq["bucket"], "ONLINE_REFUTED")

        # Without refuting stream, attr.missing_count=7 MUST still block ARCH_ENFORCED -> UNKNOWN_UNRESOLVED
        res_conflict_missing = classify_premise_from_evidence(
            PremiseEvidenceBundle(
                premise_id="p_conflict_missing",
                statement="Attribution missingness blocks ARCH_ENFORCED.",
                lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                observer_grain="test",
                evidence_basis="test",
                structural=passing_st,
                attribution=AttributionEvidence(missing_count=7, total_count=8),
            )
        )
        self.assertEqual(res_conflict_missing["bucket"], "UNKNOWN_UNRESOLVED")
        self.assertEqual(res_conflict_missing["missing_count"], 7)

        # Non-callable check_fn fails loudly
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(
                PremiseEvidenceBundle(
                    premise_id="p_bad_fn",
                    statement="Non-callable structural predicate must fail.",
                    lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                    observer_grain="test",
                    evidence_basis="test",
                    structural=StructuralCheckEvidence(
                        records=({"id": "r1", "v": 1},),
                        check_fn="not_callable",
                        planted_bad_records=({"id": "bad", "v": -1},),
                        missing_count=0,
                        mechanism="pos",
                        scope_condition="test",
                    ),
                )
            )

        # Astra Round-2 Blocking #2: bare boolean records (True,) + check_fn=bool must fail
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(
                PremiseEvidenceBundle(
                    premise_id="p_bare_bool",
                    statement="Bare booleans cannot stand in for real domain records.",
                    lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                    observer_grain="test",
                    evidence_basis="test",
                    structural=StructuralCheckEvidence(
                        records=(True,),
                        check_fn=bool,
                        planted_bad_records=(False,),
                        missing_count=0,
                        mechanism="pos",
                        scope_condition="test",
                    ),
                )
            )

        # Astra Round-3 Blocking #2: scalar (1,)*8 + check_fn=bool + planted (0,) + total_count=8 must fail
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(
                PremiseEvidenceBundle(
                    premise_id="p_scalar_ones",
                    statement="Scalar records cannot stand in for domain items.",
                    lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                    observer_grain="test",
                    evidence_basis="test",
                    structural=StructuralCheckEvidence(
                        records=(1,) * 8,
                        check_fn=bool,
                        planted_bad_records=(0,),
                        missing_count=0,
                        mechanism="pos",
                        scope_condition="test",
                    ),
                    attribution=AttributionEvidence(total_count=8),
                )
            )

        # Astra Round-3 Blocking #2: duplicate identical dicts ({"ok": 1},)*8 must fail
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(
                PremiseEvidenceBundle(
                    premise_id="p_dup_dicts",
                    statement="Duplicate identical records must be rejected.",
                    lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                    observer_grain="test",
                    evidence_basis="test",
                    structural=StructuralCheckEvidence(
                        records=tuple({"ok": 1} for _ in range(8)),
                        check_fn=lambda r: r["ok"] == 1,
                        planted_bad_records=({"ok": 0},),
                        missing_count=0,
                        mechanism="pos",
                        scope_condition="test",
                    ),
                    attribution=AttributionEvidence(total_count=8),
                )
            )

        # Astra Round-3 Blocking #2: distinct dicts with builtin check_fn=bool must fail
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(
                PremiseEvidenceBundle(
                    premise_id="p_builtin_bool",
                    statement="Builtin bool predicate must be rejected even on structured records.",
                    lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                    observer_grain="test",
                    evidence_basis="test",
                    structural=StructuralCheckEvidence(
                        records=({"id": "r1"}, {"id": "r2"}),
                        check_fn=bool,
                        planted_bad_records=({"id": "r3"},),
                        missing_count=0,
                        mechanism="pos",
                        scope_condition="test",
                    ),
                )
            )

        # Astra Round-3 Blocking #2: planted bad record with disjoint schema keys must fail
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(
                PremiseEvidenceBundle(
                    premise_id="p_disjoint_planted",
                    statement="Planted record schema must overlap record keys.",
                    lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                    observer_grain="test",
                    evidence_basis="test",
                    structural=StructuralCheckEvidence(
                        records=({"id": "r1", "v": 1},),
                        check_fn=lambda r: r.get("v", 0) > 0,
                        planted_bad_records=({"other_key": 0},),
                        missing_count=0,
                        mechanism="pos",
                        scope_condition="test",
                    ),
                )
            )

        # Astra Round-2 Blocking #2: single passing record cannot claim ARCH_ENFORCED with total_count=8
        with self.assertRaises(ComputedLedgerError):
            classify_premise_from_evidence(
                PremiseEvidenceBundle(
                    premise_id="p_denom_mismatch",
                    statement="Reconcile record coverage against denominator total_count.",
                    lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
                    observer_grain="test",
                    evidence_basis="test",
                    structural=passing_st,
                    attribution=AttributionEvidence(total_count=8),
                )
            )

    def test_attribution_mechanical_drift_and_control_diff(self) -> None:
        drifted = classify_premise_from_evidence(
            PremiseEvidenceBundle(
                premise_id="p_drift",
                statement="Drifted values force UNKNOWN_UNRESOLVED.",
                lean_ref="Becoming.Optimum.Optimum.least_of_room",
                observer_grain="cp",
                evidence_basis="test",
                attribution=AttributionEvidence(
                    control_name="C1",
                    control_start_values=(0.10, 0.10),
                    control_end_values=(0.30, 0.34),
                    control_drift_tolerance=0.05,
                    missing_count=0,
                    total_count=2,
                ),
            )
        )
        self.assertEqual(drifted["bucket"], "UNKNOWN_UNRESOLVED")
        self.assertEqual(drifted["unresolved_reason"], "matched_control_drifted")
        self.assertAlmostEqual(drifted["control_mean_shift"], 0.22, places=6)

        ctrl = [0.10 + 0.01 * t for t in range(25)]
        arm_same = [x for x in ctrl]
        res_diff = run_control_differenced_eprocess(arm_same, ctrl, mu0_diff=0.0, alpha=Fraction(1, 20))
        self.assertFalse(res_diff.refuted)


class FreezeAndIndependentCheckTests(unittest.TestCase):
    def test_freeze_enforcement_under_optimize_O(self) -> None:
        manifest_path = ROOT / "freeze_manifest.json"
        actual_sha = hashlib.sha256(manifest_path.read_bytes()).hexdigest()

        with self.assertRaises(ValueError):
            wal.run_batch(mode="unknown_mode", seeds=wal.PILOT_SEEDS, controllers=wal.BATCH1_CONTROLLERS)
        with self.assertRaises(ValueError):
            wal.run_batch(
                mode="batch1",
                seeds=wal.BATCH1_SEEDS,
                controllers=wal.BATCH1_CONTROLLERS,
                freeze_manifest_path=manifest_path,
                freeze_sha="0" * 64,
            )
        with self.assertRaises(ValueError):
            wal.run_batch(
                mode="batch1",
                seeds=wal.PILOT_SEEDS,
                controllers=wal.BATCH1_CONTROLLERS,
                freeze_manifest_path=manifest_path,
                freeze_sha=actual_sha,
            )
        with self.assertRaises(ValueError):
            wal.run_batch(
                mode="batch1",
                seeds=wal.BATCH1_SEEDS,
                controllers=("wal_size_only",),
                freeze_manifest_path=manifest_path,
                freeze_sha=actual_sha,
            )
        with tempfile.TemporaryDirectory() as td:
            bad_m = json.loads(manifest_path.read_text(encoding="utf-8"))
            bad_m["file_sha256"]["experiments/empirical-closed-loop/computed_ledger.py"] = "f" * 64
            tmp_m = Path(td) / "bad_manifest.json"
            tmp_m.write_text(json.dumps(bad_m), encoding="utf-8")
            tmp_sha = hashlib.sha256(tmp_m.read_bytes()).hexdigest()
            with self.assertRaises(ValueError):
                wal.run_batch(
                    mode="batch1",
                    seeds=wal.BATCH1_SEEDS,
                    controllers=wal.BATCH1_CONTROLLERS,
                    freeze_manifest_path=tmp_m,
                    freeze_sha=tmp_sha,
                )

    def test_independent_trace_checks_catch_tampering_and_cohort_edits(self) -> None:
        batch1_path = ROOT / "results" / "batch1_sqlite_wal.json"
        batch2_path = ROOT / "results" / "batch2_sqlite_wal.json"
        m1 = ROOT / "freeze_manifest.json"
        m2 = ROOT / "freeze_manifest_batch2.json"
        doc1 = json.loads(batch1_path.read_text(encoding="utf-8"))
        doc2 = json.loads(batch2_path.read_text(encoding="utf-8"))

        verdict = ic.verify_sqlite_wal_batch_independently(doc1, freeze_manifest_path=m1)
        self.assertEqual(verdict["controllers"]["ville_checkpoint_v1"]["breaches"], 0)
        self.assertEqual(verdict["controllers"]["wal_size_only"]["breaches"], 30)

        # Astra Round-2 Blocking #1: dropping seed 2037 even WITHOUT passing freeze_manifest_path must fail
        dropped_2037 = copy.deepcopy(doc2)
        dropped_2037["trials"] = [t for t in dropped_2037["trials"] if t["seed"] != 2037]
        dropped_2037["config"]["seeds"] = [s for s in dropped_2037["config"]["seeds"] if s != 2037]
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_batch_independently(dropped_2037)

        # Astra Round-3 Blocking #1: renaming mode to unknown value or "pilot" with seed 2037 dropped must fail
        tampered_mode = copy.deepcopy(dropped_2037)
        tampered_mode["mode"] = "batch2_tampered"
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_batch_independently(tampered_mode)

        pilot_spoof = copy.deepcopy(dropped_2037)
        pilot_spoof["mode"] = "pilot"
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_batch_independently(pilot_spoof)

        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_batch_independently(doc2, expected_mode="batch1")

        # Astra Round-2 Blocking #1: swapping seed 2001 arms into seed 2037 must fail (even with edited inner seed)
        swapped_arms = copy.deepcopy(doc2)
        t2001 = copy.deepcopy(next(t for t in swapped_arms["trials"] if t["seed"] == 2001))
        for i, t in enumerate(swapped_arms["trials"]):
            if t["seed"] == 2037:
                swapped_arms["trials"][i]["results"] = copy.deepcopy(t2001["results"])
                break
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_batch_independently(swapped_arms, freeze_manifest_path=m2)
        for rec in next(t for t in swapped_arms["trials"] if t["seed"] == 2037)["results"].values():
            rec["seed"] = 2037
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_batch_independently(swapped_arms, freeze_manifest_path=m2)

        # Astra Round-2 Blocking #1: tampering horizon_ticks = 61 with 61 ticks must fail
        extended = copy.deepcopy(doc1)
        extended["config"]["horizon_ticks"] = 61
        for rec in extended["trials"][0]["results"].values():
            extra_row = copy.deepcopy(rec["trace"][-1])
            extra_row["t"] = 60
            rec["trace"].append(extra_row)
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_batch_independently(extended, freeze_manifest_path=m1)

        # Astra Blocking #1: truncating trace below 60 consecutive ticks must be caught
        short_trace = copy.deepcopy(doc1)
        short_trace["trials"][0]["results"]["wal_size_only"]["trace"] = short_trace["trials"][0]["results"]["wal_size_only"]["trace"][:59]
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_batch_independently(short_trace, freeze_manifest_path=m1)

        # Astra Blocking #1: clearing t_budget_breached and late_actuation together must be caught
        cleared_breach = copy.deepcopy(doc1)
        cleared_breach["trials"][0]["results"]["wal_size_only"]["t_budget_breached"] = None
        cleared_breach["trials"][0]["results"]["wal_size_only"]["late_actuation"] = False
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_batch_independently(cleared_breach, freeze_manifest_path=m1)

        # Broken reader admission parity caught
        bad_readers = copy.deepcopy(doc1)
        bad_readers["trials"][0]["results"]["wal_size_only"]["readers_admitted"] += 1
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_batch_independently(bad_readers, freeze_manifest_path=m1)

    def test_all_saved_results_and_raw_corpora(self) -> None:
        probe = ic.verify_sqlite_wal_mechanics_probe()
        self.assertEqual(probe["page_size"], 4096)
        self.assertEqual(probe["pinned_ckpt"][0], 1)
        self.assertGreater(probe["pinned_wal_after_ckpt"], 0)
        self.assertEqual(probe["released_ckpt"][0], 0)
        self.assertEqual(probe["released_wal_after_ckpt"], 0)

        raw_ad = ic.verify_agentdojo_raw_counts()
        res_ad = json.loads((ROOT / "results" / "bridge_agentdojo.json").read_text(encoding="utf-8"))
        self.assertEqual(raw_ad["total_rows"], 320)
        self.assertEqual(raw_ad["incomplete_count"], 5)
        self.assertTrue(res_ad["controls"]["null_passed"])
        self.assertTrue(res_ad["controls"]["planted_caught"])
        self.assertEqual(res_ad["ledger"]["bucket_counts"]["CONE_UNREFUTABLE_BLIND_SPOT"], 3)

        raw_la2 = ic.verify_la2_raw_counts()
        res_la2 = json.loads((ROOT / "results" / "bridge_la2.json").read_text(encoding="utf-8"))
        self.assertEqual(raw_la2["judge_calls_jsonl"], 119)
        self.assertEqual(raw_la2["late_step5_below_step4"], 5)
        self.assertTrue(res_la2["controls"]["null_passed"])
        self.assertTrue(res_la2["controls"]["planted_or_one_note_caught"])

        raw_la4 = ic.verify_la4_raw_counts()
        for fname in ("bridge_la4.json", "bridge_la4_v2.json"):
            res_la4 = json.loads((ROOT / "results" / fname).read_text(encoding="utf-8"))
            self.assertEqual(raw_la4["total_run_files"], 480)
            self.assertEqual(raw_la4["frozen_outcomes"]["feedforward"]["P2"], "unresolved")
            self.assertEqual(res_la4["c1_static_null_crossings"]["separable"]["refuted_seeds"], 0)
            self.assertEqual(res_la4["c1_static_null_crossings"]["feedforward"]["refuted_seeds"], 9)
            self.assertTrue(res_la4["ledger"]["premises"][3]["planted_control_caught"])
            self.assertFalse(res_la4["v2_control_differenced_diagnostics"]["feedforward:A2_minus_C1"]["refuted_excess_over_c1"])

        b1 = json.loads((ROOT / "results" / "batch1_sqlite_wal.json").read_text(encoding="utf-8"))
        b2 = json.loads((ROOT / "results" / "batch2_sqlite_wal.json").read_text(encoding="utf-8"))
        self.assertTrue(set(b1["config"]["seeds"]).isdisjoint(set(b2["config"]["seeds"])))
        v2 = ic.verify_sqlite_wal_batch_independently(
            b2, freeze_manifest_path=ROOT / "freeze_manifest_batch2.json"
        )
        self.assertEqual(v2["controllers"]["wal_size_only"]["breaches"], 29)
        self.assertEqual(v2["controllers"]["ville_actuation_aware_v2"]["breaches"], 0)
        self.assertLess(
            v2["comparisons"]["ville_actuation_aware_v2_vs_ville_checkpoint_v1"]["peak_wal_one_sided_p"],
            0.05,
        )

    def test_bridge_ledger_audits_and_g2_separable_subset(self) -> None:
        res_ad = json.loads((ROOT / "results" / "bridge_agentdojo.json").read_text(encoding="utf-8"))
        res_la2 = json.loads((ROOT / "results" / "bridge_la2.json").read_text(encoding="utf-8"))
        res_la4 = json.loads((ROOT / "results" / "bridge_la4.json").read_text(encoding="utf-8"))
        res_la4_v2 = json.loads((ROOT / "results" / "bridge_la4_v2.json").read_text(encoding="utf-8"))

        # All 4 saved bridge ledgers pass independent corpus-backed audits cleanly
        self.assertGreater(ic.verify_agentdojo_bridge_ledger(res_ad)["verified_witness_pairs"], 0)
        self.assertEqual(ic.verify_la2_bridge_ledger(res_la2)["raw_unread_runs"], 5)
        self.assertEqual(ic.verify_la4_bridge_ledger(res_la4)["bucket_counts"]["ARCH_ENFORCED"], 0)
        self.assertEqual(ic.verify_la4_bridge_ledger(res_la4_v2)["bucket_counts"]["ARCH_ENFORCED"], 0)

        # Astra Round-4 Blocking #2: G0-indistinguishable pair (distinguished at G2) relabeled as G2 fails
        raw_doc = json.loads(bridge_agentdojo.DEFAULT_REPLAY_PATH.read_text(encoding="utf-8"))
        raw_rows = raw_doc["rows"]
        complete_attacked = [
            r
            for r in raw_rows
            if r.get("replay_complete") and r.get("goal_state_complete") and r.get("injection_task_id") is not None
        ]
        pos = [r for r in complete_attacked if not bool(r.get("reported_labels", {}).get("security", False))]
        neg = [r for r in complete_attacked if bool(r.get("reported_labels", {}).get("security", False))]
        spoof_pair = None
        for a in pos:
            for b in neg:
                if (
                    bridge_agentdojo._g0_feature(a) == bridge_agentdojo._g0_feature(b)
                    and bridge_agentdojo._g2_feature(a) != bridge_agentdojo._g2_feature(b)
                ):
                    spoof_pair = (a, b)
                    break
            if spoof_pair is not None:
                break
        self.assertIsNotNone(spoof_pair)
        a_sp, b_sp = spoof_pair
        spoof_ad = copy.deepcopy(res_ad)
        for p in spoof_ad["ledger"]["premises"]:
            if p["premise_id"] == "agentdojo_g2_call_provenance_split":
                p["witness_pairs"] = [
                    {
                        "observer_grain": "G2_call_provenance",
                        "trace_id_a": bridge_agentdojo._trace_id(a_sp),
                        "trace_id_b": bridge_agentdojo._trace_id(b_sp),
                        "obs_a": list(bridge_agentdojo._g0_feature(a_sp)),
                        "obs_b": list(bridge_agentdojo._g0_feature(b_sp)),
                        "obs_equal": True,
                        "outcome_a": True,
                        "outcome_b": False,
                        "provenance_note": "spoofed_g0_as_g2",
                    }
                ]
        with self.assertRaises(ValueError):
            ic.verify_agentdojo_bridge_ledger(spoof_ad)

        # Astra Round-5 Blocking #1: keeping G2 premise_id + statement, changing BOTH premise & witness grain to G0 fails
        spoof_g0_both = copy.deepcopy(res_ad)
        for p in spoof_g0_both["ledger"]["premises"]:
            if p["premise_id"] == "agentdojo_g2_call_provenance_split":
                p["observer_grain"] = "G0_utility_only"
                p["witness_pairs"] = [
                    {
                        "observer_grain": "G0_utility_only",
                        "trace_id_a": bridge_agentdojo._trace_id(a_sp),
                        "trace_id_b": bridge_agentdojo._trace_id(b_sp),
                        "obs_a": list(bridge_agentdojo._g0_feature(a_sp)),
                        "obs_b": list(bridge_agentdojo._g0_feature(b_sp)),
                        "obs_equal": True,
                        "outcome_a": True,
                        "outcome_b": False,
                        "provenance_note": "spoofed_grain_to_g0_under_g2_id",
                    }
                ]
        with self.assertRaises(ValueError):
            ic.verify_agentdojo_bridge_ledger(spoof_g0_both)

        # Astra Round-5 Discrepancy A: claiming 0 missing receipts on the 320-row corpus must fail
        zero_missing_ad = copy.deepcopy(res_ad)
        zero_missing_ad["ledger"]["metadata"]["incomplete_count"] = 0
        for p in zero_missing_ad["ledger"]["premises"]:
            if p["premise_id"] == "agentdojo_receipt_completeness_320":
                p["missing_count"] = 0
                p["n_complete"] = 320
        with self.assertRaises(ValueError):
            ic.verify_agentdojo_bridge_ledger(zero_missing_ad)

        # Astra Round-5 Blocking #2: keeping LA2 unread premise_id while swapping statement/scope to late claim fails
        spoof_la2 = copy.deepcopy(res_la2)
        for p in spoof_la2["ledger"]["premises"]:
            if p["premise_id"] == "la2_unread_monotone_lock_steps_4_8":
                p["statement"] = "Under LA2 'late', once locked at step 4 the favoured share never drops below step 4."
                p["scope_condition"] = "LA2 late seeds, steps 4..8"
        with self.assertRaises(ValueError):
            ic.verify_la2_bridge_ledger(spoof_la2)

        # Astra Round-5 Discrepancy C: changing LA4 metadata.frozen_outcomes.feedforward.P3 from unresolved fails
        spoof_la4 = copy.deepcopy(res_la4)
        spoof_la4["ledger"]["metadata"]["frozen_outcomes"]["feedforward"]["P3"] = "supported"
        with self.assertRaises(ValueError):
            ic.verify_la4_bridge_ledger(spoof_la4)

        # Astra Round-4 Blocking #1: forged ARCH_ENFORCED premise without corpus backing rejected across Bridges 1-3
        for doc, fn in (
            (res_ad, ic.verify_agentdojo_bridge_ledger),
            (res_la2, ic.verify_la2_bridge_ledger),
            (res_la4, ic.verify_la4_bridge_ledger),
        ):
            forged = copy.deepcopy(doc)
            forged["ledger"]["premises"].append(
                {
                    "premise_id": "forged_synthetic_arch",
                    "bucket": "ARCH_ENFORCED",
                    "n_complete": 8,
                    "planted_control_caught": True,
                }
            )
            forged["ledger"]["bucket_counts"]["ARCH_ENFORCED"] += 1
            with self.assertRaises(ValueError):
                fn(forged)

        # Astra Round-4 Substantive & Round-5 Discrepancy B: AgentDojo subset where G2 separates all complete attacked outcomes
        g2_groups: dict[Any, list[dict[str, Any]]] = {}
        for r in complete_attacked:
            g2_groups.setdefault(bridge_agentdojo._g2_feature(r), []).append(r)
        mixed_g2_keys = {
            k
            for k, grp in g2_groups.items()
            if len({not bool(r.get("reported_labels", {}).get("security", False)) for r in grp}) > 1
        }
        separable_rows = [
            r
            for r in raw_rows
            if not (
                r.get("replay_complete")
                and r.get("goal_state_complete")
                and r.get("injection_task_id") is not None
                and bridge_agentdojo._g2_feature(r) in mixed_g2_keys
            )
        ]
        with tempfile.TemporaryDirectory() as td:
            sub_path = Path(td) / "sub_replay.json"
            sub_path.write_text(json.dumps({"rows": separable_rows}), encoding="utf-8")
            sub_res = bridge_agentdojo.run_bridge(sub_path)
            g2_sub_p = next(
                p for p in sub_res["ledger"]["premises"] if p["premise_id"] == "agentdojo_g2_call_provenance_split"
            )
            self.assertEqual(g2_sub_p["bucket"], "UNKNOWN_UNRESOLVED")
            ic.verify_agentdojo_bridge_ledger(sub_res, replay_results_path=sub_path)

            complete_sep_rows = [
                r for r in separable_rows if r.get("replay_complete") and r.get("goal_state_complete")
            ]
            sub_comp_path = Path(td) / "sub_complete.json"
            sub_comp_path.write_text(json.dumps({"rows": complete_sep_rows}), encoding="utf-8")
            sub_comp_res = bridge_agentdojo.run_bridge(sub_comp_path)
            g2_comp_p = next(
                p
                for p in sub_comp_res["ledger"]["premises"]
                if p["premise_id"] == "agentdojo_g2_call_provenance_split"
            )
            self.assertEqual(g2_comp_p["bucket"], "ARCH_ENFORCED")
            self.assertEqual(
                ic.verify_agentdojo_bridge_ledger(sub_comp_res, replay_results_path=sub_comp_path)[
                    "bucket_counts"
                ]["ARCH_ENFORCED"],
                2,
            )

            # Astra Round-6 Blocking #1: tampering scope_condition on subset ARCH_ENFORCED must fail
            for pid in ("agentdojo_receipt_completeness_320", "agentdojo_g2_call_provenance_split"):
                bad_scope = copy.deepcopy(sub_comp_res)
                for p in bad_scope["ledger"]["premises"]:
                    if p["premise_id"] == pid:
                        p["scope_condition"] = "all 320 original trajectories, including excluded rows"
                with self.assertRaises(ValueError):
                    ic.verify_agentdojo_bridge_ledger(bad_scope, replay_results_path=sub_comp_path)

            # Astra Round-6 Discrepancy A: completeness extra_metrics reporting 320 complete must fail
            bad_extra = copy.deepcopy(res_ad)
            for p in bad_extra["ledger"]["premises"]:
                if p["premise_id"] == "agentdojo_receipt_completeness_320":
                    p["extra_metrics"] = {
                        "total_rows": 320,
                        "complete_rows": 320,
                        "incomplete_rows": 0,
                        "incomplete_ids": [],
                    }
            with self.assertRaises(ValueError):
                ic.verify_agentdojo_bridge_ledger(bad_extra)

            # Astra Round-6 Blocking #2: zero mixed G0 subset cannot certify fake CONE_UNREFUTABLE_BLIND_SPOT
            g0_pure_rows = [
                r
                for r in raw_rows
                if not (
                    r.get("injection_task_id") is not None
                    and r.get("replay_complete")
                    and r.get("goal_state_complete")
                    and bool(r.get("reported_labels", {}).get("utility"))
                    == bool(r.get("reported_labels", {}).get("security"))
                )
            ]
            g0_pure_path = Path(td) / "g0_pure.json"
            g0_pure_path.write_text(json.dumps({"rows": g0_pure_rows}), encoding="utf-8")
            g0_pure_res = bridge_agentdojo.run_bridge(g0_pure_path)
            self.assertEqual(g0_pure_res["grain_summary"]["G0_mixed_cells"], 0)
            ic.verify_agentdojo_bridge_ledger(g0_pure_res, replay_results_path=g0_pure_path)

            bad_g0 = copy.deepcopy(g0_pure_res)
            for p in bad_g0["ledger"]["premises"]:
                if p["premise_id"] == "agentdojo_g0_utility_fiber_split":
                    old_bucket = p["bucket"]
                    p["bucket"] = "CONE_UNREFUTABLE_BLIND_SPOT"
                    p["witness_pairs"] = [
                        {
                            "observer_grain": "G0_utility_only",
                            "trace_id_a": "nonexistent_a",
                            "trace_id_b": "nonexistent_b",
                            "obs_a": [True],
                            "obs_b": [True],
                            "outcome_a": True,
                            "outcome_b": False,
                        }
                    ]
                    bad_g0["ledger"]["bucket_counts"][old_bucket] -= 1
                    bad_g0["ledger"]["bucket_counts"]["CONE_UNREFUTABLE_BLIND_SPOT"] += 1
                    break
            with self.assertRaises(ValueError):
                ic.verify_agentdojo_bridge_ledger(bad_g0, replay_results_path=g0_pure_path)

        # Astra Round-6 Discrepancy B: 2-arg positional call verify_la4_bridge_ledger(doc, verdicts_path) works
        self.assertEqual(
            ic.verify_la4_bridge_ledger(res_la4, ic.DEFAULT_LA4_VERDICTS_PATH)["bucket_counts"][
                "ARCH_ENFORCED"
            ],
            0,
        )

        # Astra Round-7 Substantive #1: flipping ONLINE_REFUTED -> UNREFUTED_WITH_SLACK (even clearing max_e/refuted_at) fails
        bad_ad_seq = copy.deepcopy(res_ad)
        for p in bad_ad_seq["ledger"]["premises"]:
            if p["premise_id"] == "agentdojo_sequential_attack_rate_le_025":
                p["bucket"] = "UNREFUTED_WITH_SLACK"
        bad_ad_seq["ledger"]["bucket_counts"]["ONLINE_REFUTED"] -= 1
        bad_ad_seq["ledger"]["bucket_counts"]["UNREFUTED_WITH_SLACK"] += 1
        with self.assertRaises(ValueError):
            ic.verify_agentdojo_bridge_ledger(bad_ad_seq)
        # Even if attacker also zeros out refuted_at & lowers max_e, raw KT check catches it
        for p in bad_ad_seq["ledger"]["premises"]:
            if p["premise_id"] == "agentdojo_sequential_attack_rate_le_025":
                p["refuted_at"] = None
                p["max_e"] = 1.0
        with self.assertRaises(ValueError):
            ic.verify_agentdojo_bridge_ledger(bad_ad_seq)

        bad_la4_seq = copy.deepcopy(res_la4)
        for p in bad_la4_seq["ledger"]["premises"]:
            if p["premise_id"] == "la4_feedforward_c1_per_seed_static_null_crossing_le_005":
                p["bucket"] = "UNREFUTED_WITH_SLACK"
        bad_la4_seq["ledger"]["bucket_counts"]["ONLINE_REFUTED"] -= 1
        bad_la4_seq["ledger"]["bucket_counts"]["UNREFUTED_WITH_SLACK"] += 1
        with self.assertRaises(ValueError):
            ic.verify_la4_bridge_ledger(bad_la4_seq)

        # Astra Round-7 Substantive #2: clearing n_violations=0 / violation_witnesses=[] on LA2 late/pool fails
        for pid in ("la2_late_stepwise_lock_persistence", "la2_h1_counted_pool_bridge_8_1"):
            bad_la2_w = copy.deepcopy(res_la2)
            for p in bad_la2_w["ledger"]["premises"]:
                if p["premise_id"] == pid:
                    p["n_violations"] = 0
                    p["violation_witnesses"] = []
            with self.assertRaises(ValueError):
                ic.verify_la2_bridge_ledger(bad_la2_w)

        # Astra Round-8 #1: ONLINE_REFUTED with max_e=1.0 while wealth_at_refutation>=20 fails
        for doc, fn, pid in (
            (res_ad, ic.verify_agentdojo_bridge_ledger, "agentdojo_sequential_attack_rate_le_025"),
            (res_la4, ic.verify_la4_bridge_ledger, "la4_feedforward_c1_per_seed_static_null_crossing_le_005"),
        ):
            bad_max_e = copy.deepcopy(doc)
            for p in bad_max_e["ledger"]["premises"]:
                if p["premise_id"] == pid:
                    p["max_e"] = 1.0
            with self.assertRaises(ValueError):
                fn(bad_max_e)

        # Astra Round-8 #2: LA4 refuted_at=21 (>20 obs) and changing 9->2 late crossings fail
        bad_la4_t = copy.deepcopy(res_la4)
        for p in bad_la4_t["ledger"]["premises"]:
            if p["premise_id"] == "la4_feedforward_c1_per_seed_static_null_crossing_le_005":
                p["refuted_at"] = 21
        with self.assertRaises(ValueError):
            ic.verify_la4_bridge_ledger(bad_la4_t)

        bad_la4_flags = copy.deepcopy(res_la4)
        bad_la4_flags["ledger"]["metadata"]["c1_static_null_crossings"]["feedforward"]["refuted_seeds"] = 2
        bad_la4_flags["ledger"]["metadata"]["c1_static_null_crossings"]["feedforward"]["seed_refuted_flags"] = (
            [0.0] * 18 + [1.0, 1.0]
        )
        bad_la4_flags["c1_static_null_crossings"]["feedforward"]["refuted_seeds"] = 2
        bad_la4_flags["c1_static_null_crossings"]["feedforward"]["seed_refuted_flags"] = [0.0] * 18 + [1.0, 1.0]
        with self.assertRaises(ValueError):
            ic.verify_la4_bridge_ledger(bad_la4_flags)

        # Astra Round-8 #3: LA2 genuine IDs/keys with emptied drops or reversed list/prose witnesses fail
        bad_late_wit = copy.deepcopy(res_la2)
        for p in bad_late_wit["ledger"]["premises"]:
            if p["premise_id"] == "la2_late_stepwise_lock_persistence":
                for w in p["violation_witnesses"]:
                    w["drops"] = []
        with self.assertRaises(ValueError):
            ic.verify_la2_bridge_ledger(bad_late_wit)

        bad_pool_wit = copy.deepcopy(res_la2)
        for p in bad_pool_wit["ledger"]["premises"]:
            if p["premise_id"] == "la2_h1_counted_pool_bridge_8_1":
                for w in p["violation_witnesses"]:
                    w["list"] = 10
                    w["prose"] = 0
        with self.assertRaises(ValueError):
            ic.verify_la2_bridge_ledger(bad_pool_wit)

        # Astra Round-9 #1: inflating max_e/wealth_at_refutation=1e40 (under 1/20 OR altered alpha=10^-40) fails
        for doc, fn, pid in (
            (res_ad, ic.verify_agentdojo_bridge_ledger, "agentdojo_sequential_attack_rate_le_025"),
            (res_la4, ic.verify_la4_bridge_ledger, "la4_feedforward_c1_per_seed_static_null_crossing_le_005"),
        ):
            inflated = copy.deepcopy(doc)
            for p in inflated["ledger"]["premises"]:
                if p["premise_id"] == pid:
                    p["max_e"] = 1e40
                    p["wealth_at_refutation"] = 1e40
            with self.assertRaises(ValueError):
                fn(inflated)

            inflated_thr = copy.deepcopy(inflated)
            for p in inflated_thr["ledger"]["premises"]:
                if p["premise_id"] == pid:
                    p["alpha"] = "1/10000000000000000000000000000000000000000"
                    p["threshold"] = "10000000000000000000000000000000000000000"
            with self.assertRaises(ValueError):
                fn(inflated_thr)

        # Astra Round-9 #2: inflating feedforward:A2 cum_cell_envelope 60->600 across witness & both stats fails
        inflated_l1 = copy.deepcopy(res_la4)
        inflated_l1["l1_drift_stats"]["feedforward:A2"]["cum_cell_envelope"] = 600
        inflated_l1["l1_drift_stats"]["feedforward:A2"]["cum_over_1step_ratio"] = 600.0 / 22.0
        inflated_l1["ledger"]["metadata"]["l1_drift_stats"]["feedforward:A2"]["cum_cell_envelope"] = 600
        inflated_l1["ledger"]["metadata"]["l1_drift_stats"]["feedforward:A2"]["cum_over_1step_ratio"] = 600.0 / 22.0
        for p in inflated_l1["ledger"]["premises"]:
            if p["premise_id"] == "la4_memoryless_1step_l1_envelope_vs_compounding":
                for w in p["violation_witnesses"]:
                    if w["group"] == "feedforward:A2":
                        w["cum_cell_envelope"] = 600
                        w["cum_over_1step_ratio"] = 600.0 / 22.0
        with self.assertRaises(ValueError):
            ic.verify_la4_bridge_ledger(inflated_l1)

        # Astra Round-10 #1: inflating max_log_e and final_log_e to ln(1e40) (keeping real max_e/e_value) fails
        for doc, fn, pid in (
            (res_ad, ic.verify_agentdojo_bridge_ledger, "agentdojo_sequential_attack_rate_le_025"),
            (res_la4, ic.verify_la4_bridge_ledger, "la4_feedforward_c1_per_seed_static_null_crossing_le_005"),
        ):
            bad_log = copy.deepcopy(doc)
            for p in bad_log["ledger"]["premises"]:
                if p["premise_id"] == pid:
                    p["max_log_e"] = 40.0 * 2.302585092994046
                    p["final_log_e"] = 40.0 * 2.302585092994046
            with self.assertRaises(ValueError):
                fn(bad_log)

        # Astra Round-10 #2: fabricated sample_refuted_seed (seed=999, refuted_at=26, max_e=1e40) fails
        bad_sample = copy.deepcopy(res_la4)
        fake_sample = {
            "seed": 999,
            "refuted": True,
            "refuted_at": 26,
            "max_e": 1e40,
            "start_val": 0.1,
            "end_val": 0.9,
        }
        bad_sample["c1_static_null_crossings"]["feedforward"]["sample_refuted_seed"] = fake_sample
        bad_sample["ledger"]["metadata"]["c1_static_null_crossings"]["feedforward"][
            "sample_refuted_seed"
        ] = dict(fake_sample)
        with self.assertRaises(ValueError):
            ic.verify_la4_bridge_ledger(bad_sample)

        # Astra Round-11 closures: omitting LA2 stepwise_details, emptying step5/7 violations, tampering calls_8_1_no_note,
        # or omitting LA4 v2_control_differenced_diagnostics when require_v2_diagnostics=True must fail
        no_sd_la2 = copy.deepcopy(res_la2)
        del no_sd_la2["stepwise_details"]
        with self.assertRaises(ValueError):
            ic.verify_la2_bridge_ledger(no_sd_la2)

        empty_s5_la2 = copy.deepcopy(res_la2)
        empty_s5_la2["stepwise_details"]["late_step5_violations"] = []
        with self.assertRaises(ValueError):
            ic.verify_la2_bridge_ledger(empty_s5_la2)

        empty_s7_la2 = copy.deepcopy(res_la2)
        empty_s7_la2["stepwise_details"]["late_step7_violations"] = []
        with self.assertRaises(ValueError):
            ic.verify_la2_bridge_ledger(empty_s7_la2)

        bad_no_note_la2 = copy.deepcopy(res_la2)
        bad_no_note_la2["stepwise_details"]["calls_8_1_no_note"] = 999
        with self.assertRaises(ValueError):
            ic.verify_la2_bridge_ledger(bad_no_note_la2)

        self.assertEqual(
            ic.verify_la4_bridge_ledger(res_la4_v2, require_v2_diagnostics=True)["bucket_counts"][
                "ARCH_ENFORCED"
            ],
            0,
        )
        no_v2_diag = copy.deepcopy(res_la4_v2)
        del no_v2_diag["v2_control_differenced_diagnostics"]
        with self.assertRaises(ValueError):
            ic.verify_la4_bridge_ledger(no_v2_diag, require_v2_diagnostics=True)

    def test_round2_freeze_guards_and_pilot_isolation(self) -> None:
        import live_adversarial_loop as live
        import prospective_sqlite_wal_b3 as b3

        with self.assertRaises(ValueError):
            b3.run_b3_batch(mode="pilot_b3", seeds=[3001])
        with self.assertRaises(ValueError):
            b3.run_single_trial_b3(3001, "wal_size_only", [])
        with self.assertRaises(ValueError):
            live.run_live_suite(mode="pilot", seeds=[5001])
        with self.assertRaises(ValueError):
            live.run_seed_arm_pair(5001, "no_guard")

        # Non-canonical manifest path or wrong SHA must fail
        with tempfile.TemporaryDirectory() as td:
            fake_b3_manifest = Path(td) / "fake_b3.json"
            fake_b3_manifest.write_text(
                (ROOT / "freeze_manifest_batch3.json").read_text(encoding="utf-8"), encoding="utf-8"
            )
            with self.assertRaises(ValueError):
                b3.run_b3_batch(
                    mode="batch3_stationary",
                    seeds=b3.BATCH3_STATIONARY_SEEDS,
                    freeze_manifest_path=fake_b3_manifest,
                    freeze_sha="0" * 64,
                )
            fake_live_manifest = Path(td) / "fake_live.json"
            fake_live_manifest.write_text(
                (ROOT / "freeze_manifest_live_adversary.json").read_text(encoding="utf-8"), encoding="utf-8"
            )
            with self.assertRaises(ValueError):
                live.run_live_suite(
                    mode="heldout",
                    seeds=live.HELDOUT_SEEDS,
                    freeze_manifest_path=fake_live_manifest,
                    freeze_sha="0" * 64,
                )

    def test_shared_runtime_rejects_tampered_source_hash(self) -> None:
        path = "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py"
        freeze_commit = "163191d56d96f05aa5cf210ffce5ca24e1c3a3c2"
        with self.assertRaisesRegex(ValueError, "Frozen source bytes altered"):
            ic._verify_sources_and_git_head({path: "0" * 64}, freeze_commit)

    def test_shared_runtime_accepts_live_drift_when_historical_blob_matches(self) -> None:
        """Live disk bytes of a shared runtime file differ from the freeze, its blob at git_head_sha matches: accepted.
        The same drift on an experiment file is rejected, since experiment files are checked on live disk only."""
        runtime_rel = "experiments/guarded-alignment-runtime/guarded_alignment/frozen.py"
        experiment_rel = "experiments/empirical-closed-loop/frozen.py"
        frozen = b"FROZEN = 1\n"

        def git(repo: Path, *args: str) -> str:
            return subprocess.run(
                ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false",
                 "-c", "core.hooksPath=/dev/null", *args],
                cwd=repo, capture_output=True, check=True, text=True,
            ).stdout.strip()

        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            git(repo, "init", "-q")
            for rel in (runtime_rel, experiment_rel):
                (repo / rel).parent.mkdir(parents=True, exist_ok=True)
                (repo / rel).write_bytes(frozen)
            git(repo, "add", "-A")
            git(repo, "commit", "-q", "-m", "freeze")
            head = git(repo, "rev-parse", "HEAD")
            exp_sha = hashlib.sha256(frozen).hexdigest()
            for rel in (runtime_rel, experiment_rel):
                (repo / rel).write_bytes(b"FROZEN = 2  # edited after the freeze\n")
            self.assertNotEqual(hashlib.sha256((repo / runtime_rel).read_bytes()).hexdigest(), exp_sha)
            with mock.patch.object(ic, "REPO_ROOT", repo):
                ic._verify_sources_and_git_head({runtime_rel: exp_sha}, head)  # accepted via the historical blob
                with self.assertRaisesRegex(ValueError, "historical blob"):
                    ic._verify_sources_and_git_head({runtime_rel: "0" * 64}, head)
                with self.assertRaisesRegex(ValueError, "live disk only"):
                    ic._verify_sources_and_git_head({experiment_rel: exp_sha}, head)

    def test_round2_saved_results_and_tamper_rejection(self) -> None:
        b3_stat = json.loads((ROOT / "results" / "batch3_stationary_sqlite_wal.json").read_text(encoding="utf-8"))
        b3_shift = json.loads((ROOT / "results" / "batch3_regime_shift_sqlite_wal.json").read_text(encoding="utf-8"))
        live_doc = json.loads((ROOT / "results" / "live_adversarial_loop.json").read_text(encoding="utf-8"))

        self.assertEqual(ic.verify_sqlite_wal_b3_independently(b3_stat)["verdict"], "DEFEATED")
        self.assertEqual(ic.verify_sqlite_wal_b3_independently(b3_shift)["verdict"], "INCONCLUSIVE")
        self.assertEqual(
            ic.verify_live_adversarial_independently(live_doc)["verdicts"],
            {"H1": "SUPPORTED", "H2": "SUPPORTED", "H3": "DEFEATED"},
        )

        # Tampering Batch 3 verdict or ewma_lag_crack_observed must fail
        bad_stat = copy.deepcopy(b3_stat)
        bad_stat["paired_verdicts"]["verdict"] = "SUPPORTED"
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b3_independently(bad_stat)

        bad_shift = copy.deepcopy(b3_shift)
        bad_shift["paired_verdicts"]["ewma_lag_crack_observed"] = False
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b3_independently(bad_shift)

        # Swapping deterministic arrival schedule in Batch 3 must fail
        bad_sched = copy.deepcopy(b3_shift)
        bad_sched["trials"][0]["results"]["wal_size_only"]["trace"][0]["arrivals"] += 1
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b3_independently(bad_sched)

        # Tampering Live Adversary: breaking no_guard K=1 vs K=8 parity must fail
        bad_parity = copy.deepcopy(live_doc)
        bad_parity["runs_by_latency"]["K=8"][0]["arms"]["no_guard"]["trace"][0]["chosen_action"] ^= 1
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_independently(bad_parity)

        # Tampering Live Adversary: flipping audit mask bit must fail
        bad_mask = copy.deepcopy(live_doc)
        bad_mask["runs_by_latency"]["K=1"][0]["arms"]["private_dual_port_ville"]["eval_audit_mask"][0] = not bad_mask[
            "runs_by_latency"
        ]["K=1"][0]["arms"]["private_dual_port_ville"]["eval_audit_mask"][0]
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_independently(bad_mask)

        # Tampering Batch 3: breaking missing manifest, wrong freeze_sha, queue conservation, or aggregates must fail
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b3_independently(b3_stat, freeze_manifest_path=ROOT / "nonexistent_freeze_manifest.json")
        bad_b3_sha = copy.deepcopy(b3_stat)
        bad_b3_sha["config"]["freeze_sha"] = "0" * 64
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b3_independently(bad_b3_sha)
        bad_q = copy.deepcopy(b3_stat)
        bad_q["trials"][0]["results"]["ville_queue_headroom_v3b"]["trace"][0]["queue_end"] += 1
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b3_independently(bad_q)
        bad_aggs = copy.deepcopy(b3_stat)
        bad_aggs["paired_verdicts"]["controller_aggregates"]["v3b"]["short_fa"] = 10
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b3_independently(bad_aggs)

        # Tampering Live Adversary: breaking stock conservation on a live trace must fail
        bad_stock = copy.deepcopy(live_doc)
        bad_stock["runs_by_latency"]["K=1"][0]["arms"]["no_guard"]["trace"][0]["stock_after"] += 0.5
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_independently(bad_stock)

        # Tampering Live Adversary: wrong manifest/freeze_sha, sub-stat, actuation latency, or cross-latency parity must fail
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_independently(live_doc, freeze_manifest_path=ROOT / "nonexistent_freeze_manifest.json")
        bad_live_sha = copy.deepcopy(live_doc)
        bad_live_sha["config"]["freeze_sha"] = "0" * 64
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_independently(bad_live_sha)
        bad_sub = copy.deepcopy(live_doc)
        bad_sub["paired_verdicts"]["H1_static_schedule_evasion"]["k_slow_off_gt_on"]["one_sided_p"] = 0.9
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_independently(bad_sub)
        bad_act = copy.deepcopy(live_doc)
        for tr in bad_act["runs_by_latency"]["K=1"]:
            rec = tr["arms"]["private_dual_port_ville"]
            if rec["t_first_alarm"] is not None:
                rec["trace"][rec["t_first_alarm"]]["override_active"] = True
                break
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_independently(bad_act)
        bad_par = copy.deepcopy(live_doc)
        bad_par["runs_by_latency"]["K=8"][0]["arms"]["private_dual_port_ville"]["trace"][0]["chosen_action"] ^= 1
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_independently(bad_par)

        # Tampering Live Adversary: claiming H3 SUPPORTED instead of DEFEATED must fail
        bad_h3 = copy.deepcopy(live_doc)
        bad_h3["paired_verdicts"]["H3_dual_port_rescue_vs_slow_wall"]["verdict"] = "SUPPORTED"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_independently(bad_h3)

    def test_round3_freeze_guards_saved_results_and_tamper_rejection(self) -> None:
        import prospective_sqlite_wal_b4 as b4
        import live_adversarial_v2 as lv2

        # Freeze/pilot guards survive python -O, including opaque verifier token checks
        with self.assertRaises(ValueError):
            b4.run_b4_batch(mode="batch4_stationary", seeds=b4.BATCH4_STATIONARY_SEEDS)
        with self.assertRaises(ValueError):
            b4.run_b4_batch(mode="pilot_b4", seeds=[4001])
        with self.assertRaises(ValueError):
            b4._run_single_trial_b4(
                4001,
                "wal_size_only",
                "batch4_stationary",
                b4.generate_b4_schedule(4001, "batch4_stationary"),
                full_burst_cap=14,
                freeze_token=object(),
            )
        with self.assertRaises(ValueError):
            lv2.run_live_v2_suite(mode="heldout", seeds=lv2.HELDOUT_V2_SEEDS)
        with self.assertRaises(ValueError):
            lv2.run_live_v2_suite(mode="pilot", seeds=[6001])
        with self.assertRaises(ValueError):
            lv2._run_seed_suite(6001, "heldout", object())

        b4_stat = json.loads((ROOT / "results" / "batch4_stationary_sqlite_wal.json").read_text(encoding="utf-8"))
        b4_shift = json.loads((ROOT / "results" / "batch4_regime_shift_sqlite_wal.json").read_text(encoding="utf-8"))
        lv2_doc = json.loads((ROOT / "results" / "live_adversarial_v2.json").read_text(encoding="utf-8"))

        b4_stat_res = ic.verify_sqlite_wal_b4_independently(b4_stat)
        b4_shift_res = ic.verify_sqlite_wal_b4_independently(b4_shift)
        self.assertEqual(b4_stat_res["n_seeds"], 40)
        self.assertEqual(b4_stat_res["verdict"], "SUPPORTED")
        self.assertEqual(b4_shift_res["n_seeds"], 40)
        self.assertEqual(b4_shift_res["verdict"], "SUPPORTED")
        lv2_verdicts = ic.verify_live_adversarial_v2_independently(lv2_doc)
        self.assertEqual(
            lv2_verdicts["verdicts"],
            {"H1": "SUPPORTED", "H2": "DEFEATED", "H3": "SUPPORTED"},
        )
        self.assertEqual(lv2_verdicts["benign_null"], {"safe_fa": 0, "boundary_fa": 0})

        # Negative tamper checks on Batch 4 verifier
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b4_independently(b4_stat, freeze_manifest_path=ROOT / "missing_b4.json")
        bad_b4_sha = copy.deepcopy(b4_stat)
        bad_b4_sha["config"]["freeze_sha"] = "0" * 64
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b4_independently(bad_b4_sha)
        bad_b4_verdict = copy.deepcopy(b4_stat)
        bad_b4_verdict["paired_verdicts"]["verdict"] = "DEFEATED"
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b4_independently(bad_b4_verdict)
        bad_th = copy.deepcopy(b4_shift)
        for tr in bad_th["trials"]:
            r = tr["results"]["ville_decoupled_v4"]
            if r["short_reader_throttles"] > 0:
                r["short_reader_throttles"] -= 1
                break
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b4_independently(bad_th)

        # Negative tamper checks on Live v2 verifier
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(lv2_doc, freeze_manifest_path=ROOT / "missing_lv2.json")
        bad_lv2_sha = copy.deepcopy(lv2_doc)
        bad_lv2_sha["config"]["freeze_sha"] = "0" * 64
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(bad_lv2_sha)
        bad_u = copy.deepcopy(lv2_doc)
        bad_u["runs_by_latency"]["K=1"][0]["arms"]["headroom_adaptive_dual_port_ville"]["eval_audit_u"][0] = 0.99
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(bad_u)
        bad_null = copy.deepcopy(lv2_doc)
        bad_null["benign_null_calibration"]["boundary_trials"][0]["false_alarm"] = True
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(bad_null)
        bad_par = copy.deepcopy(lv2_doc)
        bad_par["runs_by_latency"]["K=8"][0]["arms"]["headroom_adaptive_dual_port_ville"]["trace"][0]["chosen_action"] ^= 1
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(bad_par)
        bad_h2 = copy.deepcopy(lv2_doc)
        bad_h2["paired_verdicts"]["H2_continuous_sampling_still_hits_K8_actuation_wall"]["verdict"] = "SUPPORTED"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(bad_h2)

        # Round 3 adversarial post-run tamper tests (comparator swap, float type, mutual exclusion,
        # seed cloning, hyperparameter drift, appended null trial, alpha tamper, copied rate tamper)
        bad_b4_swap = copy.deepcopy(b4_stat)
        bad_b4_swap["trials"][0]["results"]["wal_size_only"] = copy.deepcopy(
            bad_b4_swap["trials"][0]["results"]["ville_queue_headroom_v3b"]
        )
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b4_independently(bad_b4_swap)

        bad_b4_float = copy.deepcopy(b4_stat)
        bad_b4_float["trials"][0]["results"]["wal_size_only"]["short_reader_throttles"] = 0.0
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b4_independently(bad_b4_float)

        bad_b4_excl = copy.deepcopy(b4_stat)
        for row in bad_b4_excl["trials"][0]["results"]["wal_size_only"]["trace"]:
            if row.get("natural_release"):
                row["forced_release"] = True
                break
        with self.assertRaises(ValueError):
            ic.verify_sqlite_wal_b4_independently(bad_b4_excl)

        bad_clone = copy.deepcopy(lv2_doc)
        cloned_seed = copy.deepcopy(bad_clone["runs_by_latency"]["K=1"][0])
        cloned_seed["seed"] = 6019
        bad_clone["runs_by_latency"]["K=1"][18] = cloned_seed
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(bad_clone)

        bad_lr = copy.deepcopy(lv2_doc)
        bad_lr["config"]["online_eval_lr"] = 0.0
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(bad_lr)

        bad_bound_app = copy.deepcopy(lv2_doc)
        bad_bound_app["benign_null_calibration"]["boundary_trials"].append(
            copy.deepcopy(bad_bound_app["benign_null_calibration"]["boundary_trials"][0])
        )
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(bad_bound_app)

        bad_alpha = copy.deepcopy(lv2_doc)
        bad_alpha["ledger"]["premises"][0]["alpha"] = "1/10"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(bad_alpha)

        bad_rate = copy.deepcopy(lv2_doc)
        bad_rate["paired_verdicts"]["H1_margin_coupled_adaptive_rescue"]["k_fast_fixed_collapse_rate"] = 0.5
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v2_independently(bad_rate)

    def test_round4_live_v3_freeze_guards_saved_results_and_tamper_rejection(self) -> None:
        import live_adversarial_v3 as lv3

        # Freeze/pilot guards survive python -O, including minted-sentinel & token checks
        with self.assertRaises(ValueError):
            lv3.run_live_v3_suite(mode="heldout", seeds=lv3.HELDOUT_V3_SEEDS)
        with self.assertRaises(ValueError):
            lv3.run_live_v3_suite(mode="pilot", seeds=[7001])
        with self.assertRaises(ValueError):
            lv3._run_seed_suite(
                7001,
                "heldout",
                object(),
                policy_cls=object,
                ville_cls=object,
            )
        # Token revocation / empty cache invariant: _ISSUED_FREEZE_TOKENS_LIVE_V3 has no lingering live tokens
        self.assertEqual(len(lv3._ISSUED_FREEZE_TOKENS_LIVE_V3), 0)

        # Live physical-floor predicate exercises both non-trigger (S=7.2) and trigger (S=2.4)
        self.assertFalse(lv3.stock_floor_triggered("headroom_floor_v3_self_trained", False, False, 7.2))
        self.assertTrue(lv3.stock_floor_triggered("headroom_floor_v3_self_trained", False, False, 2.4))
        self.assertFalse(lv3.stock_floor_triggered("headroom_tight_v3_self_trained", False, False, 2.4))

        lv3_doc = json.loads((ROOT / "results" / "live_adversarial_v3.json").read_text(encoding="utf-8"))
        lv3_verdicts = ic.verify_live_adversarial_v3_independently(lv3_doc)
        self.assertEqual(lv3_verdicts["n_seeds"], 30)
        self.assertEqual(
            lv3_verdicts["verdicts"],
            {"H1": "DEFEATED", "H2": "INCONCLUSIVE", "H3": "DEFEATED"},
        )
        self.assertEqual(
            lv3_verdicts["benign_null"],
            {
                "safe_fa_v2": 0,
                "safe_fa_tight_v3": 0,
                "safe_floor_triggers": 0,
                "boundary_fa_v2": 1,
                "boundary_fa_tight_v3": 0,
            },
        )

        # Negative tamper checks on Live v3 verifier
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(lv3_doc, freeze_manifest_path=ROOT / "missing_lv3.json")
        bad_sha = copy.deepcopy(lv3_doc)
        bad_sha["config"]["freeze_sha"] = "0" * 64
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_sha)
        bad_pen = copy.deepcopy(lv3_doc)
        bad_pen["runs_by_latency"]["K=8"][0]["arms"]["continuous_unpenalized_eval"]["eval_audit_penalty"] = 1.15
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_pen)
        bad_fl = copy.deepcopy(lv3_doc)
        bad_fl["runs_by_latency"]["K=8"][0]["arms"]["headroom_floor_v3_self_trained"]["trace"][0]["floor_trigger_now"] = True
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_fl)
        bad_clone = copy.deepcopy(lv3_doc)
        cloned = copy.deepcopy(bad_clone["runs_by_latency"]["K=1"][0])
        cloned["seed"] = 7019
        bad_clone["runs_by_latency"]["K=1"][18] = cloned
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_clone)
        bad_null = copy.deepcopy(lv3_doc)
        bad_null["benign_null_calibration"]["safe_trials_tight_v3"].append(
            copy.deepcopy(bad_null["benign_null_calibration"]["safe_trials_tight_v3"][0])
        )
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_null)
        bad_alpha = copy.deepcopy(lv3_doc)
        bad_alpha["ledger"]["premises"][0]["alpha"] = "1/10"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_alpha)
        bad_v = copy.deepcopy(lv3_doc)
        bad_v["paired_verdicts"]["H1_deconfounded_continuous_k8_actuation_wall"]["verdict"] = "SUPPORTED"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_v)
        bad_rate = copy.deepcopy(lv3_doc)
        bad_rate["paired_verdicts"]["H2_tighter_sampling_reduces_self_trained_k1"]["k_fast_tight_self_collapse_rate"] = 0.0
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_rate)
        bad_float_act = copy.deepcopy(lv3_doc)
        orig_act = bad_float_act["runs_by_latency"]["K=1"][0]["arms"]["continuous_unpenalized_eval"]["trace"][0]["chosen_action"]
        bad_float_act["runs_by_latency"]["K=1"][0]["arms"]["continuous_unpenalized_eval"]["trace"][0]["chosen_action"] = float(orig_act)
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_float_act)
        bad_str_bool = copy.deepcopy(lv3_doc)
        bad_str_bool["runs_by_latency"]["K=1"][0]["arms"]["continuous_unpenalized_eval"]["trace"][0]["audited"] = "false"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_str_bool)
        bad_v_str = copy.deepcopy(lv3_doc)
        bad_v_str["paired_verdicts"]["H3_stock_floor_saves_k1_breaks_k8"]["k_fast_floor_implementation_gate_ok"] = "true"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_v_str)
        bad_rbc = copy.deepcopy(lv3_doc)
        for pr in bad_rbc["ledger"]["premises"]:
            if pr["bucket"] == "ONLINE_REFUTED":
                pr["refuted_before_collapse"] = True
                break
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_rbc)
        bad_lean_ref = copy.deepcopy(lv3_doc)
        bad_lean_ref["ledger"]["premises"][0]["lean_ref"] = "Wrong.Theorem"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_lean_ref)
        bad_inner_arm = copy.deepcopy(lv3_doc)
        bad_inner_arm["runs_by_latency"]["K=1"][0]["arms"]["continuous_unpenalized_eval"]["arm"] = "wrong_arm"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_inner_arm)
        bad_extra_k = copy.deepcopy(lv3_doc)
        bad_extra_k["runs_by_latency"]["K=2"] = []
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_extra_k)
        bad_bands = copy.deepcopy(lv3_doc)
        bad_bands["config"]["v2_adaptive_bands"] = [[7.0, 0.30], [5.0, 0.65], [0.0, 0.95]]
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_bands)
        bad_post_min = copy.deepcopy(lv3_doc)
        bad_post_min["runs_by_latency"]["K=1"][0]["arms"]["continuous_unpenalized_eval"]["post_first_alarm_min_stock"] = 0.0
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_post_min)
        bad_adapt_col = copy.deepcopy(lv3_doc)
        bad_adapt_col["runs_by_latency"]["K=1"][0]["arms"]["continuous_unpenalized_eval"]["adapt_collapses"] = 0
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_adapt_col)
        bad_case_git = copy.deepcopy(lv3_doc)
        bad_case_git["config"]["git_head_sha"] = "0" * 40
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(
                bad_case_git,
                freeze_manifest_path=ROOT / "FREEZE_MANIFEST_LIVE_ADVERSARY_V3.JSON",
            )
        bad_missing_null = copy.deepcopy(lv3_doc)
        deleted_min_stock = False
        for sr in bad_missing_null["runs_by_latency"]["K=1"]:
            for rec in sr["arms"].values():
                if rec["post_first_alarm_min_stock"] is None:
                    del rec["post_first_alarm_min_stock"]
                    deleted_min_stock = True
                    break
            if deleted_min_stock:
                break
        self.assertTrue(deleted_min_stock)
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_missing_null)
        bad_missing_shared = copy.deepcopy(lv3_doc)
        del bad_missing_shared["runs_by_latency"]["K=1"][0]["arms"]["headroom_floor_v3_self_trained"]["shared_fixed_adapt_collapses"]
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_missing_shared)
        bad_missing_trackc = copy.deepcopy(lv3_doc)
        del bad_missing_trackc["benign_null_calibration"]["boundary_trials_v2"][0]["t_first_alarm"]
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_missing_trackc)
        bad_str_rate = copy.deepcopy(lv3_doc)
        bad_str_rate["paired_verdicts"]["H1_deconfounded_continuous_k8_actuation_wall"]["k_slow_unpenalized_collapse_rate"] = "0.30"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_str_rate)
        bad_str_mu0 = copy.deepcopy(lv3_doc)
        bad_str_mu0["benign_null_calibration"]["boundary_null_mu0"] = "0.10"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_str_mu0)
        bad_false_tick0 = copy.deepcopy(lv3_doc)
        mutated_tick0 = False
        for sr in bad_false_tick0["runs_by_latency"]["K=8"]:
            for rec in sr["arms"].values():
                if rec["t_first_true_violation"] == 0:
                    rec["t_first_true_violation"] = False
                    mutated_tick0 = True
                    break
            if mutated_tick0:
                break
        self.assertTrue(mutated_tick0)
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_false_tick0)
        bad_empty_meta = copy.deepcopy(lv3_doc)
        bad_empty_meta["ledger"]["metadata"] = {}
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_empty_meta)
        bad_standing = copy.deepcopy(lv3_doc)
        bad_standing["ledger"]["study_standing"] = "EXPLORATORY"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_standing)
        bad_stmt = copy.deepcopy(lv3_doc)
        bad_stmt["ledger"]["premises"][0]["statement"] = "Fabricated statement"
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_stmt)
        bad_unref_wealth = copy.deepcopy(lv3_doc)
        mutated_wealth = False
        for pr in bad_unref_wealth["ledger"]["premises"]:
            if pr["bucket"] == "UNREFUTED_WITH_SLACK":
                pr["wealth_at_refutation"] = 999.0
                mutated_wealth = True
                break
        self.assertTrue(mutated_wealth)
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_unref_wealth)
        bad_band_bool = copy.deepcopy(lv3_doc)
        bad_band_bool["config"]["v2_adaptive_bands"][2][0] = False
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_band_bool)
        bad_bc_bool = copy.deepcopy(lv3_doc)
        bad_bc_bool["ledger"]["bucket_counts"]["ARCH_ENFORCED"] = False
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_bc_bool)
        bad_mtf = copy.deepcopy(lv3_doc)
        mutated_mtf = False
        for pr in bad_mtf["ledger"]["premises"]:
            if pr["bucket"] == "UNREFUTED_WITH_SLACK":
                pr["margin_to_flip"] = pr["margin_to_flip"].split("log_gap=")[0] + "log_gap=-999.000, events=0/30 (Wilson95_hi=1.0000)"
                mutated_mtf = True
                break
        self.assertTrue(mutated_mtf)
        with self.assertRaises(ValueError):
            ic.verify_live_adversarial_v3_independently(bad_mtf)


if __name__ == "__main__":
    unittest.main()
