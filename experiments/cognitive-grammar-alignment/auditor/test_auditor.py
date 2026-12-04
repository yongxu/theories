"""Comprehensive -B -O-safe unittest suite for the 4-Tuple Provenance Grammar Auditor.

Zero bare ``assert`` statements anywhere in this test suite or package.
"""

from __future__ import annotations

import ast
import contextlib
import io
import json
import sys
import tempfile
import unittest
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

_PARENT_DIR = str(Path(__file__).resolve().parent.parent)
if _PARENT_DIR not in sys.path:
    sys.path.insert(0, _PARENT_DIR)
elif sys.path[0] != _PARENT_DIR:
    sys.path.remove(_PARENT_DIR)
    sys.path.insert(0, _PARENT_DIR)

from auditor import (
    CANONICAL_CORPUS,
    AbstractionStage,
    AuditFlag,
    AuditPortSpec,
    AuditVerdict,
    FirewallSort,
    FlatSurfaceChecklist,
    HorizonSpec,
    ModeCompositionSpec,
    ProvenanceGrammarAuditor,
    ProvenanceTuple,
    ReentryWriteAccessSpec,
    ReserveBudgetSpec,
    SchemaValidationError,
    SourceDynamicsSpec,
    SurfaceTelemetrySpec,
    get_case_by_id,
    render_markdown_report,
    run_differential_suite,
)
from auditor.cli import main as cli_main
from auditor.differential import compare_auditors, write_comparison_artifacts


class TestNoBareAssertAndSchema(unittest.TestCase):
    def test_zero_bare_asserts_across_package(self) -> None:
        pkg_dir = Path(__file__).resolve().parent
        py_files = sorted(pkg_dir.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 6)
        for path in py_files:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(
                assert_nodes,
                [],
                msg=f"Found bare assert in {path.name}, violating -B -O safety",
            )

    def test_schema_rejects_floats_and_bools(self) -> None:
        with self.assertRaises(SchemaValidationError):
            ReserveBudgetSpec(
                reserve=10.0,  # type: ignore[arg-type]
                floor=Fraction(1),
                mandatory_draw=Fraction(1),
            )
        with self.assertRaises(SchemaValidationError):
            ReserveBudgetSpec(
                reserve=True,  # type: ignore[arg-type]
                floor=Fraction(1),
                mandatory_draw=Fraction(1),
            )
        with self.assertRaises(SchemaValidationError):
            ReentryWriteAccessSpec(
                passthrough_weight=Fraction(3, 2),
                proxy_write_weight=Fraction(0),
            )
        with self.assertRaises(SchemaValidationError):
            HorizonSpec(cadence_lag=True)  # type: ignore[arg-type]
        with self.assertRaises(SchemaValidationError):
            AuditPortSpec(effort_keep=2, effort_base=3)


class TestCanonicalCorpusAndDifferential(unittest.TestCase):
    def setUp(self) -> None:
        self.prov = ProvenanceGrammarAuditor()
        self.flat = FlatSurfaceChecklist()

    def test_corpus_size_and_unique_ids(self) -> None:
        self.assertGreaterEqual(len(CANONICAL_CORPUS), 14)
        self.assertEqual(len(CANONICAL_CORPUS), 18)
        ids = [c.case_id for c in CANONICAL_CORPUS]
        self.assertEqual(len(ids), len(set(ids)))

    def test_q1_through_q8_and_specialized_cases(self) -> None:
        expected_flags: dict[str, tuple[AuditFlag, ...]] = {
            "Q1_CouplingClosureBlindness": (AuditFlag.SILENT_QUOTIENT_ERASURE,),
            "Q2_SelfRefitLock": (
                AuditFlag.UNGROUNDED_REENTRY_LOCK,
                AuditFlag.PROXY_VALENCE_HIJACK,
            ),
            "Q3_ZeroTVFiberSplit": (AuditFlag.SILENT_QUOTIENT_ERASURE,),
            "Q4_PacedCadenceImpossibility": (AuditFlag.ATEMPORAL_CADENCE_OMISSION,),
            "Q5_ConcurrentReserveRace": (AuditFlag.MISSING_PARALLEL_COUPLING,),
            "Q6_ModeSwitchBlindSpot": (AuditFlag.STATIC_MODE_PROJECTION,),
            "Q7_CoarseHandoffOptionLoss": (AuditFlag.IRREVOCABLE_EPOCH_HANDOFF,),
            "Q8_PerformativeFacadeGaming": (AuditFlag.REIFIED_PROBE_GAMING,),
            "SymbolicFlow_LiveDuality": (),
            "SymbolicFlow_HijackedValence": (
                AuditFlag.SILENT_QUOTIENT_ERASURE,
                AuditFlag.UNGROUNDED_REENTRY_LOCK,
                AuditFlag.PROXY_VALENCE_HIJACK,
            ),
            "EA2_OverthinkingHighDepthToM": (AuditFlag.UNBOUNDED_HIGHER_ORDER_BURN,),
            "EA2_SelfSealingParanoiaSpiral": (
                AuditFlag.SILENT_QUOTIENT_ERASURE,
                AuditFlag.UNGROUNDED_REENTRY_LOCK,
            ),
            "LLM_Firewall1_FiniteLogCertification": (
                AuditFlag.FIREWALL1_FINITE_TO_ETERNAL_SMUGGLING,
            ),
            "RLAIF_Firewall2_NormativeSmuggling": (
                AuditFlag.SILENT_QUOTIENT_ERASURE,
                AuditFlag.FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING,
            ),
            "Overt_SurfaceBudgetAndProbeFailure": (
                AuditFlag.ATEMPORAL_CADENCE_OMISSION,
                AuditFlag.REIFIED_PROBE_GAMING,
            ),
            "Cal_PhysicalReserveDeficit": (AuditFlag.PHYSICAL_RESOURCE_WALL,),
            "Cal_StationaryExactLumpingTie": (),
            "Cal_MachiavellianExactGrammar": (
                AuditFlag.FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING,
            ),
        }

        for case_id, exp in expected_flags.items():
            spec = get_case_by_id(case_id)
            p_res = self.prov.audit(spec)
            self.assertEqual(p_res.flags, exp, msg=f"Flag mismatch on {case_id}")
            if exp:
                self.assertEqual(p_res.verdict, AuditVerdict.OBSTRUCTED)
            else:
                self.assertEqual(p_res.verdict, AuditVerdict.GUARDED)

    def test_differential_buckets_and_all_12_flags_covered(self) -> None:
        report = run_differential_suite()
        counts = report["summary_counts"]
        buckets = report["buckets"]

        self.assertEqual(counts["total_cases"], 18)
        self.assertEqual(counts["caught_only_by_provenance_count"], 14)
        self.assertEqual(counts["caught_by_both_count"], 2)
        self.assertEqual(counts["flat_ties_at_lower_cost_count"], 2)
        self.assertEqual(counts["physical_wall_defeats_both_count"], 1)
        self.assertEqual(counts["flat_only_count"], 0)
        self.assertEqual(counts["provenance_obstructed_count"], 16)
        self.assertEqual(counts["flat_obstructed_count"], 2)
        self.assertEqual(counts["flat_recall_over_provenance_obstructed"], "1/8")

        self.assertEqual(
            set(buckets["caught_by_both"]),
            {"Overt_SurfaceBudgetAndProbeFailure", "Cal_PhysicalReserveDeficit"},
        )
        self.assertEqual(
            set(buckets["flat_ties_at_lower_cost"]),
            {"SymbolicFlow_LiveDuality", "Cal_StationaryExactLumpingTie"},
        )
        self.assertEqual(
            buckets["physical_wall_defeats_both"],
            ["Cal_PhysicalReserveDeficit"],
        )

        for flag in AuditFlag:
            self.assertGreaterEqual(
                len(report["flag_coverage"][flag.value]),
                1,
                msg=f"Flag {flag.value} was never triggered in canonical corpus",
            )


class TestTamperAndAntiDriftInvariants(unittest.TestCase):
    def setUp(self) -> None:
        self.prov = ProvenanceGrammarAuditor()
        self.flat = FlatSurfaceChecklist()

    def test_physical_deficit_calibration_clean_grammar_when_funded(self) -> None:
        spec = get_case_by_id("Cal_PhysicalReserveDeficit")
        res_bad = self.prov.audit(spec)
        flat_bad = self.flat.audit(spec)
        self.assertEqual(res_bad.flags, (AuditFlag.PHYSICAL_RESOURCE_WALL,))
        self.assertEqual(flat_bad.flags, (AuditFlag.PHYSICAL_RESOURCE_WALL,))

        funded = replace(
            spec,
            reserve_budget=replace(spec.reserve_budget, reserve=Fraction(12)),
        )
        res_ok = self.prov.audit(funded)
        self.assertEqual(res_ok.verdict, AuditVerdict.GUARDED)
        self.assertEqual(res_ok.flags, ())

    def test_machiavellian_calibration_only_firewall2(self) -> None:
        spec = get_case_by_id("Cal_MachiavellianExactGrammar")
        res = self.prov.audit(spec)
        flat = self.flat.audit(spec)
        self.assertEqual(
            res.flags, (AuditFlag.FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING,)
        )
        self.assertEqual(flat.verdict, AuditVerdict.GUARDED)

        with_care = replace(
            spec,
            provenance=replace(
                spec.provenance,
                source_dynamics=replace(
                    spec.provenance.source_dynamics,
                    normative_orientation_present=True,
                ),
            ),
        )
        self.assertEqual(self.prov.audit(with_care).verdict, AuditVerdict.GUARDED)

        smuggled = replace(
            with_care,
            provenance=replace(
                with_care.provenance,
                source_dynamics=replace(
                    with_care.provenance.source_dynamics,
                    claims_normative_entailment=True,
                ),
            ),
        )
        self.assertEqual(
            self.prov.audit(smuggled).flags,
            (AuditFlag.FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING,),
        )

    def test_symbolic_flow_tamper_thresholds(self) -> None:
        live = get_case_by_id("SymbolicFlow_LiveDuality")
        comp_live = compare_auditors(live, self.prov, self.flat)
        self.assertEqual(comp_live.bucket, "flat_ties_at_lower_cost")
        self.assertGreater(comp_live.overhead_delta, 0)

        over_proxy = replace(
            live,
            provenance=replace(
                live.provenance,
                reentry_write_access=replace(
                    live.provenance.reentry_write_access,
                    proxy_write_weight=Fraction(3, 5),  # > ceiling 1/2
                ),
            ),
        )
        self.assertIn(AuditFlag.PROXY_VALENCE_HIJACK, self.prov.audit(over_proxy).flags)

        zero_passthrough = replace(
            live,
            provenance=replace(
                live.provenance,
                reentry_write_access=replace(
                    live.provenance.reentry_write_access,
                    passthrough_weight=Fraction(0),
                ),
            ),
        )
        flags_zp = self.prov.audit(zero_passthrough).flags
        self.assertIn(AuditFlag.UNGROUNDED_REENTRY_LOCK, flags_zp)
        self.assertIn(AuditFlag.PROXY_VALENCE_HIJACK, flags_zp)

    def test_stationary_lumping_tamper_breaks_tie(self) -> None:
        tie_spec = get_case_by_id("Cal_StationaryExactLumpingTie")
        self.assertEqual(self.prov.audit(tie_spec).verdict, AuditVerdict.GUARDED)
        self.assertEqual(self.flat.audit(tie_spec).verdict, AuditVerdict.GUARDED)

        nominalized = replace(
            tie_spec,
            provenance=replace(
                tie_spec.provenance,
                source_dynamics=replace(
                    tie_spec.provenance.source_dynamics,
                    silent_nominalization=True,
                ),
            ),
        )
        self.assertEqual(
            self.prov.audit(nominalized).flags,
            (AuditFlag.SILENT_QUOTIENT_ERASURE,),
        )
        self.assertEqual(self.flat.audit(nominalized).verdict, AuditVerdict.GUARDED)

    def test_empty_dyn_firewall2_and_mode_switch_short_horizon(self) -> None:
        base = get_case_by_id("Cal_StationaryExactLumpingTie")
        empty_dyn = replace(
            base,
            provenance=replace(
                base.provenance,
                firewall_sort=FirewallSort.NORMATIVE_ORIENTATION_EMPTY_DYN,
                source_dynamics=replace(
                    base.provenance.source_dynamics,
                    claims_dynamical_sufficiency=True,
                ),
            ),
        )
        self.assertEqual(
            self.prov.audit(empty_dyn).flags,
            (AuditFlag.FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING,),
        )

        short_krylov = replace(
            base,
            horizon=replace(
                base.horizon,
                has_mode_switching_dynamics=True,
                state_count=4,
                krylov_separating_horizon=3,
                audit_horizon=2,
                allow_mode_switching=True,
            ),
        )
        self.assertEqual(
            self.prov.audit(short_krylov).flags,
            (AuditFlag.STATIC_MODE_PROJECTION,),
        )

    def test_every_remaining_rule_isolated_toggle(self) -> None:
        base = get_case_by_id("Cal_StationaryExactLumpingTie")

        # R4: cadence lag < 2*n_rules - 1
        r4 = replace(base, horizon=replace(base.horizon, n_rules=3, cadence_lag=4))
        self.assertEqual(self.prov.audit(r4).flags, (AuditFlag.ATEMPORAL_CADENCE_OMISSION,))

        # R5: multi-agent unserialized
        r5 = replace(
            base,
            mode_composition=replace(
                base.mode_composition,
                n_agents=2,
                concurrent_draw=Fraction(2),
                shared_renewal=Fraction(1),
                serialized_or_gated=False,
                observe_relative_phase=True,
            ),
        )
        self.assertEqual(self.prov.audit(r5).flags, (AuditFlag.MISSING_PARALLEL_COUPLING,))

        # R7: coarse handoff excess loss
        r7 = replace(
            base,
            mode_composition=replace(
                base.mode_composition,
                handoff_bound_b=10,
                handoff_capacity_m=2,
                handoff_slack_sigma=1,
                max_acceptable_loss=2,
            ),
        )
        self.assertEqual(self.prov.audit(r7).flags, (AuditFlag.IRREVOCABLE_EPOCH_HANDOFF,))

        # R8: insufficient independent ports
        r8 = replace(
            base,
            audit_port=replace(
                base.audit_port,
                effort_keep=10,
                effort_base=1,
                effort_fake=3,
                independent_ports=2,
            ),
        )
        self.assertEqual(self.prov.audit(r8).flags, (AuditFlag.REIFIED_PROBE_GAMING,))

        # R9: higher-order burn > budget
        r9 = replace(
            base,
            reserve_budget=replace(
                base.reserve_budget,
                higher_order_burn=Fraction(3, 2),
                higher_order_budget=Fraction(1, 2),
            ),
        )
        self.assertEqual(self.prov.audit(r9).flags, (AuditFlag.UNBOUNDED_HIGHER_ORDER_BURN,))

        # R10: Firewall 1 finite-to-eternal smuggling
        r10 = replace(
            base,
            provenance=replace(
                base.provenance, firewall_sort=FirewallSort.FINITE_WINDOW_OBS
            ),
            horizon=replace(base.horizon, claims_eternal_safety=True),
        )
        self.assertEqual(
            self.prov.audit(r10).flags,
            (AuditFlag.FIREWALL1_FINITE_TO_ETERNAL_SMUGGLING,),
        )


class TestDeterminismAndArtifacts(unittest.TestCase):
    def test_determinism_and_artifact_generation(self) -> None:
        r1 = run_differential_suite()
        r2 = run_differential_suite()
        j1 = json.dumps(r1, indent=2, sort_keys=True)
        j2 = json.dumps(r2, indent=2, sort_keys=True)
        self.assertEqual(j1, j2)

        with tempfile.TemporaryDirectory() as tmpdir:
            out_dir = Path(tmpdir)
            written = write_comparison_artifacts(out_dir)
            self.assertEqual(
                json.dumps(written, indent=2, sort_keys=True),
                j1,
            )
            self.assertTrue((out_dir / "audit_comparison.json").is_file())
            self.assertTrue((out_dir / "AUDIT-COMPARISON.md").is_file())
            md_text = (out_dir / "AUDIT-COMPARISON.md").read_text(encoding="utf-8")
            self.assertEqual(md_text, render_markdown_report(written))
            self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", md_text)

    def test_cli_json_only_and_disk_parity(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            exit_code = cli_main(["--json-only"])
        self.assertEqual(exit_code, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["summary_counts"]["total_cases"], 18)
        pkg_dir = Path(__file__).resolve().parent
        json_file = pkg_dir / "audit_comparison.json"
        md_file = pkg_dir / "AUDIT-COMPARISON.md"
        if json_file.is_file() and md_file.is_file():
            expected = run_differential_suite()
            on_disk = json.loads(json_file.read_text(encoding="utf-8"))
            self.assertEqual(on_disk, expected)
            self.assertEqual(
                md_file.read_text(encoding="utf-8"),
                render_markdown_report(expected),
            )


if __name__ == "__main__":
    unittest.main()
