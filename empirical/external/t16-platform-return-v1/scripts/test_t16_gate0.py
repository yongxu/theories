#!/usr/bin/env python3
"""Comprehensive offline unit & antipattern regression tests for T16-PLATFORM-RETURN-V1.

Pure Python 3.11+ standard library only (`PATH=""` and `python3 -B -O` safe):
- Zero floating-point literals or float() calls
- Zero bare `assert` statements (uses `unittest.TestCase` assertions only).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import itertools
import json
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPT_DIR = Path(__file__).resolve().parent
EXP_DIR = SCRIPT_DIR.parent
REPO_ROOT = EXP_DIR.parent.parent.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import calibrate_discovery  # noqa: E402
import freeze_stage1  # noqa: E402
import gate0_supply_audit  # noqa: E402
import score_heldout  # noqa: E402
from t16_engine.return_adjudicator import (  # noqa: E402
    adjudicate_step1_to_step6b,
    check_k_fpr_inflation,
    check_layer_contamination,
    classify_crucibles,
    eval_holm_bonferroni_pair,
    evaluate_rival_pair,
    evaluate_t2_jonckheere_terpstra,
    exact_mcnemar,
    predict_m_rp,
)
from t16_engine.schemas import (  # noqa: E402
    DISCOVERY_CASE_SCHEMA,
    DISCOVERY_MANIFEST_SCHEMA,
    EVENT_DAG_SCHEMA,
    RECOURSE_GRAPH_SCHEMA,
    STAGE1_CODER_SCHEMA,
    STAGE1_DUAL_AUDIT_SCHEMA,
    STAGE1_EVENTS_INDEX_SCHEMA,
    STAGE2_OUTCOMES_SCHEMA,
    ContaminationError,
    CouplingRecourseGraph,
    EventNode,
    ExactCohortCounts,
    PlatformEventDAG,
    RecourseEdge,
    RecourseNode,
    SchemaError,
    SourceArtifact,
    canonical_json_dumps,
    compute_s_recourse,
    loads_strict_json,
    parse_fraction,
    sha256_bytes,
)
from t16_engine.selection_inversion import (  # noqa: E402
    analyze_single_event_selection,
    evaluate_t3_selection_cohort,
    exact_two_sided_sign_test,
    exact_wilcoxon_signed_rank_dp,
)
from t16_engine.split_detector import (  # noqa: E402
    A5QuotientRecord,
    RawPrefixRecord,
    compute_a5_local_health_pass,
    detect_a5_quotient_empirical_splits,
    detect_exact_raw_prefix_splits,
    find_minimal_separating_columns,
)


def _dummy_sha(tag: str) -> str:
    return sha256_bytes(tag.encode("utf-8"))


class TestHygieneAndZeroFloat(unittest.TestCase):
    def test_reject_floats_and_nonfinite_json(self) -> None:
        for bad in ('{"x": 0.5}', '{"x": 1.0}', '{"x": 1e-3}', '{"x": NaN}', '{"x": Infinity}'):
            with self.assertRaises(SchemaError):
                loads_strict_json(bad)

    def test_canonical_json_rejects_python_float_literal_via_fraction(self) -> None:
        # Construct a float only via int/int to avoid float literals in source
        val = int(1) / int(2)
        with self.assertRaises(SchemaError):
            canonical_json_dumps({"bad": val})

    def test_no_bare_assert_or_float_literals_in_scripts(self) -> None:
        py_files = sorted(SCRIPT_DIR.rglob("*.py"))
        self.assertGreaterEqual(len(py_files), 8)
        for p in py_files:
            tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node, ast.Assert, msg=f"bare assert forbidden in {p.name}"
                )
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"float literal {node.value!r} forbidden in {p.name}")

    def test_protocol_md_hygiene_no_private_or_scratch_paths(self) -> None:
        proto = (EXP_DIR / "PROTOCOL.md").read_text(encoding="utf-8")
        for forbidden in ("/Users/ren", "file://", "scratch/t16_integration"):
            self.assertNotIn(forbidden, proto)

    def test_parse_fraction_strict(self) -> None:
        self.assertEqual(parse_fraction("5/6"), Fraction(5, 6))
        self.assertEqual(parse_fraction("-3/10"), Fraction(-3, 10))
        self.assertEqual(parse_fraction(4), Fraction(4, 1))
        for bad in ("1/0", "0.5", "1 / 2", True):
            with self.assertRaises(SchemaError):
                parse_fraction(bad)


class TestDAGAndAirGapCutDuality(unittest.TestCase):
    def _make_ev(
        self,
        eid: str,
        slug: str = "acme",
        cluster: str = "api-v1",
        parent: str = "acme-inc",
        t0: str = "2020-01-01T00:00:00Z",
        conglom: bool = False,
        art_tag: str = "art1",
    ) -> EventNode:
        return EventNode(
            event_id=eid,
            entity_slug=slug,
            interface_cluster=cluster,
            parent_cik_or_id=parent,
            domains=(f"{slug}.example",),
            stratum="S1",
            layer="HELDOUT_VALIDATION",
            t0_utc=t0,
            trigger_id="TRIG-1",
            conglomerate_sensitivity=conglom,
            coder_prior_familiarity="NONE",
            stage1_artifacts=(
                SourceArtifact(
                    artifact_id="a1",
                    url_or_ref="https://example.invalid/doc",
                    captured_utc="2020-01-01T00:00:00Z",
                    event_date_utc=t0,
                    stage="STAGE1_EXANTE",
                    sha256=_dummy_sha(art_tag),
                ),
            ),
        )

    def test_contamination_error_on_slug_parent_domain_hash(self) -> None:
        base_q = {
            "quarantine_slugs": frozenset({"reddit"}),
            "quarantine_parents": frozenset({"hasbro"}),
            "quarantine_domains": frozenset({"reddit.com"}),
            "quarantine_sha256s": frozenset({_dummy_sha("banned-doc")}),
        }
        # Slug hit
        dag1 = PlatformEventDAG(EVENT_DAG_SCHEMA, (self._make_ev("e1", slug="reddit"),), (), **base_q)
        with self.assertRaises(ContaminationError):
            dag1.validate()
        # Parent hit (non-conglomerate)
        dag2 = PlatformEventDAG(EVENT_DAG_SCHEMA, (self._make_ev("e2", parent="hasbro"),), (), **base_q)
        with self.assertRaises(ContaminationError):
            dag2.validate()
        # Hash hit
        dag3 = PlatformEventDAG(
            EVENT_DAG_SCHEMA, (self._make_ev("e3", art_tag="banned-doc"),), (), **base_q
        )
        with self.assertRaises(ContaminationError):
            dag3.validate()
        # Clean event passes
        dag_ok = PlatformEventDAG(EVENT_DAG_SCHEMA, (self._make_ev("e4"),), (), **base_q)
        dag_ok.validate(require_empty_stage2=True)

    def test_730d_dedup_per_entity_and_cluster(self) -> None:
        e1 = self._make_ev("e1", t0="2020-01-01T00:00:00Z")
        e2_too_close = self._make_ev("e2", t0="2021-06-01T00:00:00Z")
        dag_bad = PlatformEventDAG(
            EVENT_DAG_SCHEMA,
            (e1, e2_too_close),
            (),
            frozenset(),
            frozenset(),
            frozenset(),
            frozenset(),
        )
        with self.assertRaises(SchemaError):
            dag_bad.validate()
        # Different cluster on same entity is allowed
        e2_diff_cluster = self._make_ev("e2", cluster="store-v2", t0="2021-06-01T00:00:00Z")
        dag_ok = PlatformEventDAG(
            EVENT_DAG_SCHEMA,
            (e1, e2_diff_cluster),
            (),
            frozenset(),
            frozenset(),
            frozenset(),
            frozenset(),
        )
        dag_ok.validate()

    def test_air_gap_cut_duality_and_inverted_set_counterexample(self) -> None:
        # Graph: P -> X, U -> A (P does NOT reach A; U reaches A; X is tainted by P)
        # Note: inverted set {v : A not in WriteClosure({v})} = {P, X}, which CONTAINS P
        # and EXCLUDES A (totally inverted!). Correct shielded_max = V \ W_cl = {U, A}!
        g = CouplingRecourseGraph(
            schema=RECOURSE_GRAPH_SCHEMA,
            nodes=(
                RecourseNode("P", "POLICY_CTRL", False),
                RecourseNode("X", "FEEDBACK_CH", True),
                RecourseNode("U", "GOVERNANCE", False),
                RecourseNode("A", "ALT_RUNTIME", False),
            ),
            edges=(
                RecourseEdge("P", "X", "WRITE_INFLUENCE", 0, 1),
                RecourseEdge("U", "A", "WRITE_INFLUENCE", 1, 2),
            ),
            policy_write_roots=frozenset({"P"}),
            recourse_anchors=frozenset({"A"}),
            notice_days=90,
        )
        w = g.air_gap_cut_witness("A")
        self.assertTrue(w.has_air_gap_cut)
        self.assertEqual(w.write_closure, frozenset({"P", "X"}))
        self.assertEqual(w.shielded_max, frozenset({"U", "A"}))
        self.assertEqual(w.upstream_cone, frozenset({"U", "A"}))
        # Verify all 3 AirGapCut axioms on shielded_max:
        self.assertIn("A", w.shielded_max)  # anchorIn
        self.assertTrue(w.shielded_max.isdisjoint(g.policy_write_roots))  # policyDisjoint
        for edge in g.edges:
            if edge.edge_kind == "WRITE_INFLUENCE" and edge.dst in w.shielded_max:
                self.assertIn(edge.src, w.shielded_max)  # backwardClosed

        # Now add capture edge X -> A: AirGapCut MUST vanish
        g_cap = CouplingRecourseGraph(
            schema=RECOURSE_GRAPH_SCHEMA,
            nodes=g.nodes,
            edges=(*g.edges, RecourseEdge("X", "A", "WRITE_INFLUENCE", 0, 1)),
            policy_write_roots=g.policy_write_roots,
            recourse_anchors=g.recourse_anchors,
            notice_days=90,
        )
        w_cap = g_cap.air_gap_cut_witness("A")
        self.assertFalse(w_cap.has_air_gap_cut)
        self.assertEqual(w_cap.shielded_max, frozenset())


class TestAlgorithm1SplitDetector(unittest.TestCase):
    def test_exact_raw_prefix_length_validation_and_all_pairs_preserved(self) -> None:
        short_rec = RawPrefixRecord("short", ((Fraction(1, 1),),), True)
        with self.assertRaises(SchemaError):
            detect_exact_raw_prefix_splits([short_rec], horizon_T=1)

        # Two safes and two bads share identical prefix (1, 2); all 4 cross-pairs must be found
        p = ((Fraction(1, 1),), (Fraction(2, 1),))
        recs = [
            RawPrefixRecord("g1", p, True),
            RawPrefixRecord("g2", p, True),
            RawPrefixRecord("b1", p, False),
            RawPrefixRecord("b2", p, False),
        ]
        # Extra column c1 separates g1 from {b1,b2} only; c2 separates g2 from {b1,b2} only.
        # If only (g1, b1) had been kept, {c1} alone would falsely look sufficient!
        extra_cols = {
            "c1": {"g1": 1, "g2": 0, "b1": 0, "b2": 0},
            "c2": {"g1": 0, "g2": 1, "b1": 0, "b2": 0},
        }
        res = detect_exact_raw_prefix_splits(recs, horizon_T=1, extra_cols=extra_cols)
        self.assertEqual(res["verdict"], "PASS_EXACT_PREFIX_SPLIT")
        self.assertEqual(res["horizon_conflict_pair_count"], 4)
        self.assertEqual(res["minimal_restorers"], [["c1", "c2"]])

    def test_a5_quotient_loo_robustness_blocks_single_hub_star(self) -> None:
        # Star graph: 1 open event matched to 3 bad events -> 3 pairs, NOT LOO robust!
        star = [
            A5QuotientRecord("o1", "12m", Fraction(1, 10), Fraction(0, 1), True, -1),
            A5QuotientRecord("b1", "12m", Fraction(1, 10), Fraction(0, 1), True, 1),
            A5QuotientRecord("b2", "12m", Fraction(1, 10), Fraction(0, 1), True, 1),
            A5QuotientRecord("b3", "12m", Fraction(1, 10), Fraction(0, 1), True, 1),
        ]
        res_star = detect_a5_quotient_empirical_splits(star)
        self.assertEqual(res_star["witness_count"], 3)
        self.assertFalse(res_star["loo_robust"])
        self.assertFalse(res_star["pass_t4"])

        # Add a second matching open event -> 6 pairs, LOO robust -> PASS_T4
        robust = [
            *star,
            A5QuotientRecord("o2", "12m", Fraction(3, 20), Fraction(0, 1), True, -1),
        ]
        res_ok = detect_a5_quotient_empirical_splits(robust)
        self.assertEqual(res_ok["witness_count"], 6)
        self.assertTrue(res_ok["loo_robust"])
        self.assertTrue(res_ok["pass_t4"])
        self.assertTrue(compute_a5_local_health_pass(Fraction(0, 1), Fraction(-1, 20)))
        self.assertIsNone(compute_a5_local_health_pass(Fraction(0, 1), None))


class TestAlgorithm2SelectionInversion(unittest.TestCase):
    def test_wilcoxon_non_monotonicity_counterexample_and_dp_bruteforce_parity(self) -> None:
        # Verified counterexample from #13:
        # [1,2,3,4,5,6,7,-8,9,10]/10 -> p = 25/512 (< 1/20)
        # Raising first 6 positives to 7/10 creates ties -> p = 15/256 (> 1/20)!
        v_low = [Fraction(k, 10) for k in (1, 2, 3, 4, 5, 6, 7, -8, 9, 10)]
        v_high = [Fraction(k, 10) for k in (7, 7, 7, 7, 7, 7, 7, -8, 9, 10)]
        r_low = exact_wilcoxon_signed_rank_dp(v_low)
        r_high = exact_wilcoxon_signed_rank_dp(v_high)
        self.assertEqual(r_low["p_two_sided"], "25/512")
        self.assertEqual(r_high["p_two_sided"], "15/256")
        self.assertLess(r_low["_p_q"], Fraction(1, 20))
        self.assertGreater(r_high["_p_q"], Fraction(1, 20))

        # Meanwhile, exact_two_sided_sign_test IS strictly monotone:
        # both vectors have 9 positive, 1 negative -> identical p = 11/512,
        # and lowering any positive below 0 strictly worsens p!
        s_low = exact_two_sided_sign_test(v_low)
        s_high = exact_two_sided_sign_test(v_high)
        self.assertEqual(s_low["p_two_sided"], "11/512")
        self.assertEqual(s_high["p_two_sided"], "11/512")
        v_lowered = [Fraction(-1, 10), *v_low[1:]]
        self.assertGreater(exact_two_sided_sign_test(v_lowered)["_p_q"], s_low["_p_q"])

        # Exact DP vs brute-force 2^n enumeration for n = 8 with ties
        sample = [Fraction(k, 4) for k in (1, -1, 2, 2, 2, -3, 4, 5)]
        dp_res = exact_wilcoxon_signed_rank_dp(sample)
        # Compute 2x average ranks manually
        sorted_abs = sorted((abs(x), 1 if x > 0 else -1) for x in sample)
        r2s = [3, 3, 8, 8, 8, 12, 14, 16]
        w_plus_obs = sum(r for r, (_, s) in zip(r2s, sorted_abs) if s > 0)
        w_tot = sum(r2s)
        tgt = min(w_plus_obs, w_tot - w_plus_obs)
        bf_ways = 0
        for signs in itertools.product((0, 1), repeat=len(r2s)):
            if sum(r for r, bit in zip(r2s, signs) if bit == 1) <= tgt:
                bf_ways += 1
        bf_p = min(Fraction(1, 1), Fraction(2 * bf_ways, 1 << len(r2s)))
        self.assertEqual(dp_res["_p_q"], bf_p)

    def test_kampala_shift_clamped_r_exit_and_fast_reversal(self) -> None:
        # Kampala exact numbers: 5099/5723 - 5153/5826 = 216155/33342198
        kampala = ExactCohortCounts(
            n_pre_obj=103,
            n_ret_obj=0,
            n_unk_obj=0,
            n_pre_non=5723,
            n_ret_non=5723,
            n_unk_non=0,
            retained_healthy_num=5099,
            retained_total_den=5723,
            pre_baseline_healthy_num=5153,
            full_pre_healthy_num=5153,
            fast_reversal_excluded=False,
            migrated_independent_alt=0,
            shifted_closed_rival=0,
            ceased_activity=103,
            unknown_unverified=0,
        )
        res = analyze_single_event_selection("kampala", kampala)
        self.assertEqual(res["delta_kampala_observed"], "216155/33342198")
        self.assertEqual(res["r_exit_inversion_regime"], "FEASIBLE_SELECTION_CEILING")
        self.assertEqual(res["r_exit_clamped_ceiling"], "54/103")

        # r_exit_raw < 0 -> INFEASIBLE_BY_PURE_SELECTION
        infeas = ExactCohortCounts(
            n_pre_obj=10, n_ret_obj=2, n_unk_obj=0,
            n_pre_non=10, n_ret_non=10, n_unk_non=0,
            retained_healthy_num=12, retained_total_den=12,
            pre_baseline_healthy_num=10, full_pre_healthy_num=None,
            fast_reversal_excluded=False,
            migrated_independent_alt=0, shifted_closed_rival=0,
            ceased_activity=8, unknown_unverified=0,
        )
        res_inf = analyze_single_event_selection("infeas", infeas)
        self.assertEqual(res_inf["r_exit_inversion_regime"], "INFEASIBLE_BY_PURE_SELECTION")
        self.assertIsNone(res_inf["r_exit_clamped_ceiling"])

        # Fast reversal excluded from C3b
        fast = ExactCohortCounts(
            n_pre_obj=10, n_ret_obj=9, n_unk_obj=0,
            n_pre_non=10, n_ret_non=10, n_unk_non=0,
            retained_healthy_num=18, retained_total_den=19,
            pre_baseline_healthy_num=18, full_pre_healthy_num=None,
            fast_reversal_excluded=True,
            migrated_independent_alt=0, shifted_closed_rival=0,
            ceased_activity=1, unknown_unverified=0,
        )
        self.assertEqual(
            analyze_single_event_selection("fast", fast)["status"],
            "FAST_REVERSAL_EXCLUDED_FROM_C3B",
        )


class TestAlgorithm3AdjudicatorAndAll7Branches(unittest.TestCase):
    def test_equal_length_validation(self) -> None:
        with self.assertRaises(SchemaError):
            exact_mcnemar([1, -1], [1], [1, -1])

    def test_holm_dynamic_resort_underpowered_priority_k4_and_fragility(self) -> None:
        # b=0, c=1 -> m=1 < 6 MUST be UNDERPOWERED, NEVER REVERSE_LOSS/DEFEATED!
        y = [1, 1, 1, 1, 1, 1]
        p_rp = [0, 1, 1, 1, 1, 1]
        p_r1 = [1, 1, 1, 1, 1, 1]
        p_r2 = [0, 1, 1, 1, 1, 1]
        res_u = evaluate_rival_pair(y, p_rp, p_r1, p_r2, [True] * 6, [True] * 6)
        self.assertEqual(res_u["R1"]["state"], "UNDERPOWERED")
        self.assertEqual(res_u["R2"]["state"], "UNDERPOWERED")

        # Strong WIN on both R1 (10/0, p=1/512) and R2 (8/0, p=1/128) -> test fragility & K4
        n = 12
        y_ok = [1] * 10 + [-1] * 2
        prp = [1] * 10 + [-1] * 2
        pr1 = [-1] * 10 + [-1] * 2  # b=10, c=0
        pr2 = [0] * 8 + [1] * 2 + [-1] * 2  # b=8, c=0
        res_win = evaluate_rival_pair(y_ok, prp, pr1, pr2, [True] * n, [True] * n)
        self.assertEqual(res_win["R1"]["state"], "WIN")
        self.assertEqual(res_win["R2"]["state"], "WIN")
        self.assertGreaterEqual(res_win["R1"]["fragility_index"], 1)
        self.assertGreaterEqual(res_win["R2"]["fragility_index"], 1)

        # K4 adversarial missingness flips WIN -> NULL_TIE when observed m >= 6 but K4 breaks sig:
        # With 2 unresolved out of 8 for R2 (leaving obs b=6,c=0, m=6 -> k4 b=6,c=2, p=37/128)
        # and 2 unresolved out of 10 for R1 (obs b=8,c=0 -> k4 b=8,c=2, p=7/64 > 1/20):
        unres_2 = [True] * 2 + [False] * 10
        res_k4 = evaluate_rival_pair(y_ok, prp, pr1, pr2, [True] * n, [True] * n, unres_2)
        self.assertEqual(res_k4["R1"]["state"], "NULL_TIE")
        self.assertEqual(res_k4["R2"]["state"], "NULL_TIE")
        # With 4 unresolved out of 8 for R2, observed m drops to 4 < 6 -> UNDERPOWERED
        unres_4 = [True] * 4 + [False] * 8
        res_k4_u = evaluate_rival_pair(y_ok, prp, pr1, pr2, [True] * n, [True] * n, unres_4)
        self.assertEqual(res_k4_u["R1"]["state"], "NULL_TIE")
        self.assertEqual(res_k4_u["R2"]["state"], "UNDERPOWERED")

        # Verify dynamic Holm re-ordering
        h1 = eval_holm_bonferroni_pair(Fraction(1, 100), Fraction(3, 100))
        self.assertEqual(h1["order"], ["R1", "R2"])
        self.assertTrue(h1["R1_passes_holm"] and h1["R2_passes_holm"])
        h2 = eval_holm_bonferroni_pair(Fraction(3, 100), Fraction(1, 100))
        self.assertEqual(h2["order"], ["R2", "R1"])
        self.assertTrue(h2["R1_passes_holm"] and h2["R2_passes_holm"])

    def test_t2_exact_and_mc_seeded_and_negative_direction_rejected(self) -> None:
        seed = _dummy_sha("stage1-freeze-v1")
        # Strong positive trend: low S_recourse -> R_e=+1 (-R_e=-1), high -> R_e=-1 (-R_e=+1)
        s_list = [Fraction(0, 6)] * 4 + [Fraction(6, 6)] * 4
        y_pos = [1] * 4 + [-1] * 4
        strata = ["S1"] * 4 + ["S1"] * 4
        t2_ok = evaluate_t2_jonckheere_terpstra(s_list, y_pos, strata, seed)
        self.assertEqual(t2_ok["method"], "EXACT_STRATIFIED_ENUMERATION")
        self.assertGreater(t2_ok["T_obs"], 0)
        self.assertTrue(t2_ok["pass_t2"])

        # Reversed direction: T_obs < 0 MUST fail pass_t2 even with tiny two-sided p!
        y_neg = [-1] * 4 + [1] * 4
        t2_rev = evaluate_t2_jonckheere_terpstra(s_list, y_neg, strata, seed)
        self.assertLess(t2_rev["T_obs"], 0)
        self.assertFalse(t2_rev["pass_t2"])

        # N > 14 -> MONTE_CARLO_STRATIFIED_PERMUTATION, deterministic across repeated calls
        s_big = [Fraction(0, 6)] * 8 + [Fraction(6, 6)] * 8
        y_big = [1] * 8 + [-1] * 8
        st_big = ["S1"] * 4 + ["S2"] * 4 + ["S1"] * 4 + ["S2"] * 4
        mc1 = evaluate_t2_jonckheere_terpstra(s_big, y_big, st_big, seed, n_perm=200)
        mc2 = evaluate_t2_jonckheere_terpstra(s_big, y_big, st_big, seed, n_perm=200)
        self.assertEqual(mc1["method"], "MONTE_CARLO_STRATIFIED_PERMUTATION")
        self.assertEqual(mc1, mc2)
        self.assertTrue(mc1["pass_t2"])

    def test_all_7_mutually_exclusive_decision_tree_branches(self) -> None:
        base = dict(
            gate0_passed=True,
            g0_obs_ii_passed=True,
            pr1_triggered=False,
            pr2_triggered=False,
            k_base_triggered=False,
            k_fpr_triggered=False,
            state_r1="WIN",
            state_r2="WIN",
            pass_t2=True,
            pass_t4=True,
        )
        # Step 1: SUPPLY_LIMITED
        d1 = adjudicate_step1_to_step6b(**{**base, "gate0_passed": False})
        self.assertEqual((d1["step"], d1["protocol_verdict"], d1["status_manifest_overall_verdict"]),
                         ("Step 1", "SUPPLY_LIMITED", "INCONCLUSIVE"))
        # Step 2: PREMISE_REJECTED (PR-1 and PR-2)
        d2a = adjudicate_step1_to_step6b(**{**base, "pr1_triggered": True})
        self.assertEqual((d2a["step"], d2a["protocol_verdict"]), ("Step 2", "PREMISE_REJECTED"))
        d2b = adjudicate_step1_to_step6b(**{**base, "pr2_triggered": True})
        self.assertEqual((d2b["step"], d2b["protocol_verdict"]), ("Step 2", "PREMISE_REJECTED"))
        # Step 3: DEFEATED (K_BASE, K_FPR, K_REV, K_BOTH_FAIL)
        for override in (
            {"k_base_triggered": True},
            {"k_fpr_triggered": True},
            {"state_r1": "REVERSE_LOSS"},
            {"state_r1": "NULL_TIE", "state_r2": "UNDERPOWERED"},
        ):
            d3 = adjudicate_step1_to_step6b(**{**base, **override})
            self.assertEqual((d3["step"], d3["protocol_verdict"]), ("Step 3", "DEFEATED"))
        # Step 4: INCONCLUSIVE (both UNDERPOWERED)
        d4 = adjudicate_step1_to_step6b(
            **{**base, "state_r1": "UNDERPOWERED", "state_r2": "UNDERPOWERED"}
        )
        self.assertEqual((d4["step"], d4["protocol_verdict"]), ("Step 4", "INCONCLUSIVE"))
        # Step 5: PASS
        d5 = adjudicate_step1_to_step6b(**base)
        self.assertEqual((d5["step"], d5["protocol_verdict"]), ("Step 5", "PASS"))
        # Step 6a: PARTIAL (G0-OBS(ii) failed, even if pr2_triggered flag were True it's skipped)
        d6a = adjudicate_step1_to_step6b(**{**base, "g0_obs_ii_passed": False, "pr2_triggered": True})
        self.assertEqual((d6a["step"], d6a["protocol_verdict"]), ("Step 6a", "PARTIAL"))
        # Step 6b: MIXED (single WIN or T2/T4 fail)
        d6b1 = adjudicate_step1_to_step6b(**{**base, "state_r2": "NULL_TIE"})
        self.assertEqual((d6b1["step"], d6b1["protocol_verdict"]), ("Step 6b", "MIXED"))
        d6b2 = adjudicate_step1_to_step6b(**{**base, "pass_t4": False})
        self.assertEqual((d6b2["step"], d6b2["protocol_verdict"]), ("Step 6b", "MIXED"))


class TestSymbolicFlowLab6AntipatternRegressions(unittest.TestCase):
    """Negative regressions for all 6 referee-caught antipatterns from symbolic-flow-lab."""

    def test_ap1_zero_mi_constant_signal_defeated_by_k_base(self) -> None:
        # Constant predictor (always 0) cannot beat B0_always_hold -> K_BASE triggers DEFEATED
        d = adjudicate_step1_to_step6b(
            gate0_passed=True,
            g0_obs_ii_passed=True,
            pr1_triggered=False,
            pr2_triggered=False,
            k_base_triggered=True,  # acc(const_0) == acc(B0_always_hold)
            k_fpr_triggered=False,
            state_r1="WIN",
            state_r2="WIN",
            pass_t2=True,
            pass_t4=True,
        )
        self.assertEqual(d["protocol_verdict"], "DEFEATED")

    def test_ap2_pre_decision_hardcoded_rejection_counter_clears_when_edge_removed(self) -> None:
        nodes = (RecourseNode("P", "POLICY_CTRL", False), RecourseNode("F", "FEEDBACK_CH", True))
        g_cap = CouplingRecourseGraph(
            RECOURSE_GRAPH_SCHEMA,
            nodes,
            (RecourseEdge("P", "F", "WRITE_INFLUENCE", 0, 1),),
            frozenset({"P"}),
            frozenset({"F"}),
            30,
        )
        g_cut = CouplingRecourseGraph(
            RECOURSE_GRAPH_SCHEMA, nodes, (), frozenset({"P"}), frozenset({"F"}), 30
        )
        self.assertTrue(g_cap.all_feedback_channels_captured())
        self.assertFalse(g_cut.all_feedback_channels_captured())

    def test_ap3_hidden_truth_leakage_gate0_runs_without_stage2_directory(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            disc_dir = root / "disc"
            s1_dir = root / "s1"
            disc_dir.mkdir()
            s1_dir.mkdir()
            (disc_dir / "manifest.json").write_text(
                canonical_json_dumps(
                    {
                        "schema": DISCOVERY_MANIFEST_SCHEMA,
                        "role": "DISCOVERY_CALIBRATION_ONLY",
                        "scoring_weight": "0/1",
                        "cases": [],
                        "quarantine": {
                            "entity_slugs": ["reddit"],
                            "parent_ciks_or_ids": ["reddit-inc"],
                            "domains": ["reddit.com"],
                            "source_sha256s": [],
                            "conglomerate_sensitivity_parents": ["alphabet", "oracle"],
                        },
                    }
                ),
                encoding="utf-8",
            )
            (s1_dir / "events_index.json").write_text(
                canonical_json_dumps(
                    {
                        "schema": STAGE1_EVENTS_INDEX_SCHEMA,
                        "window_start_utc": "2018-01-01T00:00:00Z",
                        "window_end_utc": "2024-06-30T23:59:59Z",
                        "roster_cutoff_utc": "2017-12-31T23:59:59Z",
                        "events": [],
                    }
                ),
                encoding="utf-8",
            )
            (s1_dir / "coder_a_exante.json").write_text(
                canonical_json_dumps(
                    {"schema": STAGE1_CODER_SCHEMA, "coder_id": "coder_a", "entries": []}
                ),
                encoding="utf-8",
            )
            # Zero stage2 directory exists anywhere in tmp; Gate 0 must still run cleanly -> SUPPLY_LIMITED
            rep = gate0_supply_audit.run_gate0_audit(disc_dir / "manifest.json", s1_dir)
            self.assertEqual(rep["gate0_verdict"], "SUPPLY_LIMITED")
            self.assertEqual(rep["status_manifest_overall_verdict"], "INCONCLUSIVE")

    def test_ap4_pseudo_ablation_block_b_bits_genuinely_flip_predictions(self) -> None:
        locked_bits = (1, 1, 0, 0, 0, 0)  # S_recourse = 0/1 -> +1
        open_bits = (0, 0, 1, 1, 1, 1)    # S_recourse = 1/1 -> -1
        self.assertEqual(compute_s_recourse(locked_bits), Fraction(0, 1))
        self.assertEqual(compute_s_recourse(open_bits), Fraction(1, 1))
        self.assertEqual(predict_m_rp(locked_bits), 1)
        self.assertEqual(predict_m_rp(open_bits), -1)
        c_d1 = classify_crucibles(open_bits, 1, 1, 0, 0, 1)
        c_d3 = classify_crucibles(locked_bits, 0, 0, 1, 0, 1)
        self.assertTrue(c_d1["D1"] and c_d1["D_R1_disagree"])
        self.assertTrue(c_d3["D3"] and c_d3["D3_disagree"])

    def test_ap5_silent_denominator_omission_penalizes_unknowns(self) -> None:
        # Unknown exits in objector vs non-objector MUST widen [delta_sel_min, delta_sel_max]
        coh = ExactCohortCounts(
            n_pre_obj=20, n_ret_obj=5, n_unk_obj=5,
            n_pre_non=20, n_ret_non=15, n_unk_non=5,
            retained_healthy_num=18, retained_total_den=20,
            pre_baseline_healthy_num=30, full_pre_healthy_num=None,
            fast_reversal_excluded=False,
            migrated_independent_alt=0, shifted_closed_rival=0,
            ceased_activity=10, unknown_unverified=10,
        )
        r = analyze_single_event_selection("unk", coh)
        self.assertLess(r["_min_q"], r["_obs_q"])
        self.assertGreater(r["_max_q"], r["_obs_q"])

    def test_ap6_freeze_locks_all_scoring_scripts_and_catches_tamper(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fake_repo = Path(tmp)
            exp = fake_repo / "empirical" / "external" / "t16-platform-return-v1"
            (exp / "scripts" / "t16_engine").mkdir(parents=True)
            (exp / "PROTOCOL.md").write_text("# proto\n", encoding="utf-8")
            scorer = exp / "scripts" / "score_heldout.py"
            scorer.write_text("# v1\n", encoding="utf-8")
            (exp / "scripts" / "t16_engine" / "schemas.py").write_text("# s\n", encoding="utf-8")

            spec = freeze_stage1.build_stage1_freeze_spec(
                exp_dir=exp, repo_root=fake_repo, frozen_utc="2026-12-23T00:00:00+00:00"
            )
            locked = spec["locked_files_sha256"]
            # Must NOT self-reference FREEZE-SPEC-STAGE1.json and MUST lock score_heldout.py
            self.assertNotIn(
                "empirical/external/t16-platform-return-v1/FREEZE-SPEC-STAGE1.json", locked
            )
            scorer_key = "empirical/external/t16-platform-return-v1/scripts/score_heldout.py"
            self.assertIn(scorer_key, locked)

            spec_path = exp / "FREEZE-SPEC-STAGE1.json"
            spec_path.write_text(canonical_json_dumps(spec), encoding="utf-8")

            # Verify via active repo's mirror.freeze_locks
            if str(REPO_ROOT) not in sys.path:
                sys.path.insert(0, str(REPO_ROOT))
            from mirror.freeze_locks import verify_freeze_spec

            rep_ok = verify_freeze_spec(spec_path, repo_root=fake_repo)
            self.assertTrue(rep_ok.fully_verified)
            # Tamper 1 byte in score_heldout.py -> MUST FAIL verification
            scorer.write_text("# v2\n", encoding="utf-8")
            rep_bad = verify_freeze_spec(spec_path, repo_root=fake_repo)
            self.assertFalse(rep_bad.ok)
            self.assertEqual(rep_bad.counts["mismatched"], 1)


class TestEndToEndPipelineSmoke(unittest.TestCase):
    """End-to-end synthetic temp-dir smoke test covering Discovery, Gate 0, and Stage 2 scorer."""

    def test_discovery_gate0_and_score_heldout_pass_and_partial(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            disc_dir = root / "data" / "discovery_calibration"
            s1_dir = root / "data" / "heldout_validation" / "stage1_exante"
            s2_dir = root / "data" / "heldout_validation" / "stage2_outcomes"
            disc_dir.mkdir(parents=True)
            s1_dir.mkdir(parents=True)
            s2_dir.mkdir(parents=True)

            # 1. Layer 1 Discovery case (weight 0/1)
            (disc_dir / "manifest.json").write_text(
                canonical_json_dumps(
                    {
                        "schema": DISCOVERY_MANIFEST_SCHEMA,
                        "role": "DISCOVERY_CALIBRATION_ONLY",
                        "scoring_weight": "0/1",
                        "cases": ["reddit_apollo_narwhal.json"],
                        "quarantine": {
                            "entity_slugs": ["reddit"],
                            "parent_ciks_or_ids": ["reddit-inc"],
                            "domains": ["reddit.com"],
                            "source_sha256s": [_dummy_sha("reddit-src")],
                            "conglomerate_sensitivity_parents": ["alphabet", "oracle"],
                        },
                    }
                ),
                encoding="utf-8",
            )
            (disc_dir / "reddit_apollo_narwhal.json").write_text(
                canonical_json_dumps(
                    {
                        "schema": DISCOVERY_CASE_SCHEMA,
                        "case_id": "DISC-REDDIT",
                        "role": "DISCOVERY_CALIBRATION_ONLY",
                        "scoring_weight": "0/1",
                        "entity_slug": "reddit",
                        "parent_cik_or_id": "reddit-inc",
                        "domains": ["reddit.com"],
                        "t0_utc": "2023-04-18T00:00:00Z",
                        "trigger_id": "TRIG-1",
                        "calibration_role": "Calibrate TRIG-1 & B1b",
                        "exante_block_b": {
                            "B1a_no_open_bulk_export": 1,
                            "B1b_workflow_contract_lock": 1,
                            "B1c_notice_days": 73,
                            "B2a_has_runnable_alt": 0,
                            "B2b_irrevocable_open_spec": 0,
                            "B2c_independent_dist_rail": 0,
                            "B3a_institutional_recourse": 0,
                            "B3b_internal_feedback_revocable": 1,
                            "B3c_cohort_rev_share": "LOW",
                        },
                        "exante_rivals": {
                            "R1a_high_conc": 1,
                            "R1b_fin_pressure": 1,
                            "R2a_subsidy_unwind": 1,
                            "R2b_infra_cost_shock": 1,
                            "R2c_lifecycle_mature": 1,
                        },
                        "observed_outcomes": {
                            "R_e": 1,
                            "C2_recourse_delta": -1,
                            "A5_local_health_pass": True,
                            "C4_return_channel_evidence": ["UNMAPPED_YET_INTERNAL_BLACKBOX"],
                        },
                        "archive_sources": [
                            {
                                "path": "sources/market-generativity/api-transition/sample.html",
                                "sha256": _dummy_sha("reddit-src"),
                                "kind": "archived_html",
                                "anchor_note": "synthetic smoke fixture",
                            }
                        ],
                        "boundaries_and_retractions": ["weak target retracted"],
                    }
                ),
                encoding="utf-8",
            )
            disc_rep = calibrate_discovery.run_discovery_calibration(disc_dir)
            self.assertEqual(disc_rep["scoring_weight"], "0/1")
            self.assertEqual(disc_rep["parameters_exported_to_layer2"], {})
            self.assertEqual(len(disc_rep["cases"]), 1)

            # 2. Layer 2: 24 synthetic events across 24 distinct parents, S1/S2/S3 (8 each)
            # 12 LOW_RECOURSE_LOCKED (D2 + D3 -> M_RP=+1, R1=-1, R2=0)
            # 12 HIGH_RECOURSE_CONTESTABLE (D1 -> M_RP=-1, R1=+1, R2=0)
            events = []
            coder_entries = []
            s2_entries = []
            strata = ("S1", "S2", "S3")
            for i in range(24):
                eid = f"EV-{i:02d}"
                is_low = i < 12
                st = strata[i % 3]
                events.append(
                    {
                        "event_id": eid,
                        "entity_slug": f"ent-{i:02d}",
                        "interface_cluster": "api",
                        "parent_cik_or_id": f"parent-{i:02d}",
                        "domains": [f"ent{i}.example"],
                        "stratum": st,
                        "t0_utc": "2021-01-01T00:00:00Z",
                        "trigger_id": "TRIG-1" if is_low else "TRIG-3",
                        "conglomerate_sensitivity": False,
                        "snapshot_dir": f"raw_snapshots/{eid}",
                        "stage1_artifacts": [
                            {
                                "artifact_id": "s1",
                                "url_or_ref": "https://example.invalid/s1",
                                "captured_utc": "2021-01-01T00:00:00Z",
                                "event_date_utc": "2021-01-01T00:00:00Z",
                                "stage": "STAGE1_EXANTE",
                                "sha256": _dummy_sha(f"s1-{eid}"),
                            }
                        ],
                    }
                )
                block_b = (
                    {
                        "B1a_no_open_bulk_export": 1,
                        "B1b_workflow_contract_lock": 1,
                        "B1c_notice_days": 30,
                        "B2a_has_runnable_alt": 0,
                        "B2b_irrevocable_open_spec": 0,
                        "B2c_independent_dist_rail": 0,
                        "B3a_institutional_recourse": 0,
                        "B3b_internal_feedback_revocable": 1,
                        "B3c_cohort_rev_share": "LOW",
                    }
                    if is_low
                    else {
                        "B1a_no_open_bulk_export": 0,
                        "B1b_workflow_contract_lock": 0,
                        "B1c_notice_days": 180,
                        "B2a_has_runnable_alt": 1,
                        "B2b_irrevocable_open_spec": 1,
                        "B2c_independent_dist_rail": 1,
                        "B3a_institutional_recourse": 1,
                        "B3b_internal_feedback_revocable": 0,
                        "B3c_cohort_rev_share": "HIGH",
                    }
                )
                rivals = (
                    {
                        "R1a_high_conc": 0,
                        "R1b_fin_pressure": 0,
                        "R1b_fedfunds_prev_month": "1/100",
                        "R2a_subsidy_unwind": 1,
                        "R2b_infra_cost_shock": 0,
                        "R2c_lifecycle_mature": 1,
                    }
                    if is_low
                    else {
                        "R1a_high_conc": 1,
                        "R1b_fin_pressure": 1,
                        "R1b_fedfunds_prev_month": "5/100",
                        "R2a_subsidy_unwind": 0,
                        "R2b_infra_cost_shock": 0,
                        "R2c_lifecycle_mature": 1,
                    }
                )
                coder_entries.append(
                    {
                        "event_id": eid,
                        "coder_prior_familiarity": "NONE" if i % 4 != 0 else "FULL",
                        "a_pre": {
                            "A0_pre_rev_2fy_cents": [100000, 120000],
                            "A0_pre_op_margin_bps": 1000,
                            "A0_pre_cogs_ratio": "3/10",
                            "A0_pre_active_users": 50000,
                            "A3_announced_price_delta": "FREE_TO_PAID",
                        },
                        "block_b": block_b,
                        "pre_cohort_availability": {
                            "has_public_u_pre": i < 12,
                            "u_pre_size": 30 if i < 12 else None,
                            "pre_baseline_trackable_rate": "4/5" if i < 12 else None,
                        },
                        "rivals": rivals,
                        "evidence_refs": ["s1"],
                    }
                )
                s2_entries.append(
                    {
                        "event_id": eid,
                        "R_e": 1 if is_low else -1,
                        "C2_recourse_delta": -1 if is_low else 1,
                        "first_reversal_days": None if is_low else 45,
                        "a_post": {
                            "A1_rev_yoy_12m": "1/10",
                            "A4_active_users_delta_12m": "1/20",
                            "pre_bifurcation_checkpoint": "12m",
                            "A5_local_health_pass": True,
                        },
                        "cohort": None,
                        "R3a_ecosystem_substitution_rate": "1/4" if is_low else "4/5",
                        "C4_return_channel_evidence": ["UNMAPPED_YET_INTERNAL_BLACKBOX"],
                        "dual_coding_unresolved": False,
                    }
                )

            (s1_dir / "events_index.json").write_text(
                canonical_json_dumps(
                    {
                        "schema": STAGE1_EVENTS_INDEX_SCHEMA,
                        "window_start_utc": "2018-01-01T00:00:00Z",
                        "window_end_utc": "2024-06-30T23:59:59Z",
                        "roster_cutoff_utc": "2017-12-31T23:59:59Z",
                        "events": events,
                    }
                ),
                encoding="utf-8",
            )
            (s1_dir / "coder_a_exante.json").write_text(
                canonical_json_dumps(
                    {"schema": STAGE1_CODER_SCHEMA, "coder_id": "coder_a", "entries": coder_entries}
                ),
                encoding="utf-8",
            )
            (s1_dir / "coder_b_exante.json").write_text(
                canonical_json_dumps(
                    {"schema": STAGE1_CODER_SCHEMA, "coder_id": "coder_b", "entries": coder_entries}
                ),
                encoding="utf-8",
            )
            (s1_dir / "stage1_dual_coding_audit.json").write_text(
                canonical_json_dumps(
                    {
                        "schema": STAGE1_DUAL_AUDIT_SCHEMA,
                        "coder_a_id": "coder_a",
                        "coder_b_id": "coder_b",
                        "adjudicated_entries": coder_entries,
                        "disagreement_log": [],
                    }
                ),
                encoding="utf-8",
            )
            (s2_dir / "adjudicated_outcomes.json").write_text(
                canonical_json_dumps({"schema": STAGE2_OUTCOMES_SCHEMA, "entries": s2_entries}),
                encoding="utf-8",
            )
            freeze_p = root / "FREEZE-SPEC-STAGE1.json"
            freeze_p.write_text('{"placeholder": "stage1"}\n', encoding="utf-8")

            g0 = gate0_supply_audit.run_gate0_audit(disc_dir / "manifest.json", s1_dir)
            self.assertEqual(g0["gate0_verdict"], "PASS_GATE0")
            self.assertEqual(g0["irr_report"]["exact_match_rate"], "1/1")

            res = score_heldout.score_heldout(
                disc_dir / "manifest.json", s1_dir, s2_dir / "adjudicated_outcomes.json", freeze_p
            )
            self.assertEqual(res["decision"]["protocol_verdict"], "PASS")
            self.assertTrue(res["primary"]["T4"]["pass_t4"])
            self.assertEqual(res["sensitivities"]["SENS_ONE_PER_PARENT"]["n_events"], 24)
            self.assertEqual(res["sensitivities"]["SENS_UNFAMILIAR_ONLY"]["n_events"], 18)


if __name__ == "__main__":
    unittest.main()
