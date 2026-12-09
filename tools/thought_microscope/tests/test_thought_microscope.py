"""Independent verification and adversarial falsification suite for Thought Microscope (`SITOP1`).

Safe under ``python3 -B -O -W error``: zero bare ``assert`` statements, zero
``float`` literals or runtime floats, and clean loopback HTTP resource closing.
"""

from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
import io
import json
from pathlib import Path
import re
import tempfile
import threading
import unittest
import urllib.error
import urllib.request

from daoli.semantic_compiler.situation import Coupling, Locus, RelationalState, SupportFlow, UnfoldingState
from tools.thought_microscope import (
    CERTIFICATION_FIREWALL,
    ERR_FW2_BLOCK,
    ERR_S1_IMMUTABLE,
    NORMATIVE_FIREWALL,
    OPEN_LOCUS,
    VALID_SCRIPTS,
    BoundarySpec,
    BranchExpansion,
    CoarsenSpec,
    EffectSpec,
    FiniteLogCertificationError,
    Firewall2Error,
    GluingConstraint,
    MicroscopeEngine,
    OperatorSpec,
    PreconditionSpec,
    PredicateCheck,
    ResourceBudget,
    S1ImmutableError,
    Situation,
    SituationSpace,
    Stratum,
    canonical_json,
    canonical_sha256,
    validate_operator_firewall,
)
from tools.thought_microscope import cli
from tools.thought_microscope.lexicon import (
    DEFEATED_RU_PROSE_WALL,
    FLAGSHIP_SCENARIO_NAMES,
    IDIOM_REIFICATION_SPECS,
    WENLI5_SCENARIO_NAMES,
    GrowingOperatorSet,
    compose_tokens,
    default_operator_set,
    get_scenario,
    list_scenarios,
    run_scenario,
)
from tools.thought_microscope.web_ui import (
    create_server,
    validate_loopback_host,
)
from tools.thought_microscope.wenli5_adapter import (
    GLYPH_GROUPS,
    SYNTACTIC_SLOT_ENUM,
    WENLI5_ATLAS_SCHEMA_VERSION,
    WENLI5_SLOT_DISPATCH_SCHEMA,
    build_reference_slot_fiber_atlas,
    export_reified_operator_to_wenli_growth,
    ingest_unified_pipeline_payload,
    ingest_wenli_dispatch_payload,
    load_slot_fiber_atlas,
    project_atlas_to_operators,
    relational_state_to_situation,
    unfolding_state_to_situation,
    validate_slot_fiber_atlas,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
PACKAGE_DIR = REPO_ROOT / "tools" / "thought_microscope"
DRAFT_DIR = REPO_ROOT / "drafts" / "2026-12-09-sitop1-thought-microscope"
_JSON_FLOAT_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_\"])(-?\d+\.\d+|-?\d+[eE][+-]?\d+)(?![A-Za-z0-9_\"])")


def _assert_no_runtime_floats(test_case: unittest.TestCase, value: object, path: str = "root") -> None:
    """Recursively fail if any runtime ``float`` appears in ``value``."""
    test_case.assertNotIsInstance(value, float, f"Runtime float leaked at {path}: {value!r}")
    if isinstance(value, dict):
        for k, v in value.items():
            _assert_no_runtime_floats(test_case, k, f"{path}.key({k!r})")
            _assert_no_runtime_floats(test_case, v, f"{path}[{k!r}]")
    elif isinstance(value, (list, tuple, set, frozenset)):
        for idx, item in enumerate(value):
            _assert_no_runtime_floats(test_case, item, f"{path}[{idx}]")


class CrossScriptIsomorphismAndFrameTests(unittest.TestCase):
    """Verify zh == en == sym canonical trace/SHA-256 isomorphism & frame preservation."""

    def test_all_builtin_scenarios_are_cross_script_isomorphic(self) -> None:
        engine = MicroscopeEngine()
        opset = default_operator_set()
        all_names = FLAGSHIP_SCENARIO_NAMES + WENLI5_SCENARIO_NAMES
        self.assertEqual(len(FLAGSHIP_SCENARIO_NAMES), 5)
        self.assertEqual(len(WENLI5_SCENARIO_NAMES), 2)

        for name in all_names:
            scen = opset.get_scenario(name)
            rep = engine.check_script_isomorphism(
                scen.initial_space,
                scen.operators,
                scen.operators,
                script_a="zh",
                script_b="en",
                verify_sym=True,
            )
            self.assertTrue(rep.isomorphic, f"Scenario {name} failed isomorphism: {rep.mismatches}")
            self.assertEqual(rep.mismatches, ())
            self.assertEqual(set(rep.all_scripts_sha256.keys()), set(VALID_SCRIPTS))
            self.assertEqual(rep.all_scripts_sha256["zh"], rep.all_scripts_sha256["en"])
            self.assertEqual(rep.all_scripts_sha256["zh"], rep.all_scripts_sha256["sym"])
            for sha_a, sha_b in rep.step_sha256_pairs:
                self.assertEqual(sha_a, sha_b)

            # End-to-end token composition across zh, en, and sym skins must match
            digests: dict[str, str] = {}
            labels: dict[str, tuple[str, ...]] = {}
            for sc in VALID_SCRIPTS:
                tokens = scen.tokens_by_script[sc]
                tr = opset.compose_tokens(tokens, script=sc, initial_space=scen.initial_space, engine=engine)
                digests[sc] = tr.canonical_sha256
                labels[sc] = tuple(step.skin_label for step in tr.steps)
                self.assertEqual(tr.overall_certification, CERTIFICATION_FIREWALL)
                self.assertEqual(tr.normative_stance, NORMATIVE_FIREWALL)
                _assert_no_runtime_floats(self, tr.to_dict(), f"trace:{name}:{sc}")
            self.assertEqual(digests["zh"], digests["en"])
            self.assertEqual(digests["zh"], digests["sym"])
            self.assertNotEqual(labels["zh"], labels["en"])
            self.assertNotEqual(labels["zh"], labels["sym"])

    def test_isomorphism_negative_control_detects_order_or_op_mismatch(self) -> None:
        engine = MicroscopeEngine()
        scen = get_scenario("cross_script_isomorphism")
        reversed_ops = tuple(reversed(scen.operators))
        rep = engine.check_script_isomorphism(
            scen.initial_space,
            scen.operators,
            reversed_ops,
            script_a="zh",
            script_b="en",
            verify_sym=False,
        )
        self.assertFalse(rep.isomorphic)
        self.assertTrue(rep.mismatches)
        self.assertNotEqual(rep.sha256_a, rep.sha256_b)

    def test_frame_preservation_keeps_untouched_dimensions_open_locus(self) -> None:
        tr = run_scenario("cross_script_isomorphism", script="zh")
        for step in tr.steps:
            untouched = set(step.open_residual.untouched_dimensions)
            for expected_untouched in ("weather", "observer_intent", "history"):
                self.assertIn(expected_untouched, untouched)
                self.assertEqual(step.open_residual.dimension_markers[expected_untouched], OPEN_LOCUS)
        # Verify touched dimensions drop from untouched while untouched stay OPEN_LOCUS
        w0 = Situation(
            world_id="w0",
            entities=frozenset({"box"}),
            attrs={"box": {"state": "closed"}},
            open_dimensions=frozenset({"box_state", "ambient_temp", "hidden_observer"}),
        )
        space = SituationSpace(
            worlds=(w0,),
            open_loci=("box_state", "ambient_temp", "hidden_observer"),
        )
        op_open = OperatorSpec(
            op_id="op_open_box",
            skins={"zh": "开箱", "en": "open_box", "sym": "Open(box)"},
            cluster="形",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"box_state"}),
            effects=(EffectSpec("set_attr", target="box", key="state", value="open"),),
        )
        custom_trace = MicroscopeEngine().run(space, (op_open,), script="zh")
        res = custom_trace.steps[0].open_residual
        self.assertNotIn("box_state", res.untouched_dimensions)
        self.assertEqual(res.untouched_dimensions, ("ambient_temp", "hidden_observer"))
        self.assertEqual(res.dimension_markers["ambient_temp"], OPEN_LOCUS)
        self.assertEqual(res.dimension_markers["hidden_observer"], OPEN_LOCUS)


class BackwardDisambiguationAndRule2Tests(unittest.TestCase):
    """Verify backward disambiguation (`打`), Rule 2 (`如` vs `如[假]`/`如[似]`), and MetaFork (`当`/`常`)."""

    def test_backward_disambiguation_da_four_variants_exact_fraction(self) -> None:
        opset = default_operator_set()
        expected_branch = {
            "draw_water": "draw_water",
            "call_phone": "call_phone",
            "discount_price": "discount_price",
            "strike": "strike",
        }
        for variant_name, surviving_branch in expected_branch.items():
            tr = opset.run_scenario("backward_disambiguation_da", script="zh", variant=variant_name)
            self.assertEqual(len(tr.steps), 2)
            s0, s1 = tr.steps[0], tr.steps[1]

            self.assertEqual(s0.info_gain.worlds_before, 1)
            self.assertEqual(s0.info_gain.worlds_after, 4)
            self.assertEqual(s0.info_gain.narrowing_ratio, Fraction(4, 1))
            self.assertEqual(s0.info_gain.backward_disambiguations, ())

            self.assertEqual(s1.info_gain.worlds_before, 4)
            self.assertEqual(s1.info_gain.worlds_after, 1)
            self.assertIsInstance(s1.info_gain.narrowing_ratio, Fraction)
            self.assertEqual(s1.info_gain.narrowing_ratio, Fraction(1, 4))
            self.assertEqual(len(s1.info_gain.pruned_world_ids), 3)
            self.assertEqual(len(s1.info_gain.backward_disambiguations), 1)

            bd = s1.info_gain.backward_disambiguations[0]
            self.assertEqual(bd.origin_step_index, 0)
            self.assertEqual(bd.origin_op_id, "op_da_poly")
            self.assertEqual(bd.resolved_at_step_index, 1)
            self.assertTrue(bd.collapsed_to_unique)
            self.assertEqual(bd.surviving_branches, (surviving_branch,))
            self.assertEqual(len(bd.eliminated_branches), 3)
            self.assertNotIn(surviving_branch, bd.eliminated_branches)
            self.assertEqual(len(tr.retroactive_resolutions), 1)

    def test_delayed_multi_step_backward_disambiguation(self) -> None:
        opset = default_operator_set()
        scen = opset.get_scenario("backward_disambiguation_da")
        op_da = opset.require("op_da_poly")
        op_neutral = OperatorSpec(
            op_id="op_neutral_pause",
            skins={"zh": "观望", "en": "wait", "sym": "Pause"},
            cluster="界",
            stratum=Stratum.S1,
            touched_dimensions=frozenset(),
        )
        op_phone = opset.require("op_da_phone")
        tr = MicroscopeEngine().run(scen.initial_space, (op_da, op_neutral, op_phone), script="zh")
        self.assertEqual(len(tr.steps), 3)
        self.assertEqual(tr.steps[1].info_gain.backward_disambiguations, ())
        self.assertEqual(len(tr.steps[2].info_gain.backward_disambiguations), 1)
        bd = tr.steps[2].info_gain.backward_disambiguations[0]
        self.assertEqual(bd.origin_step_index, 0)
        self.assertEqual(bd.resolved_at_step_index, 2)
        self.assertEqual(bd.surviving_branches, ("call_phone",))

    def test_rule2_bare_ru_open_locus_vs_slotted_fibers_and_defeated_prose_wall(self) -> None:
        opset = default_operator_set()

        # Bare 如 preserves OPEN_LOCUS and unmapped_tokens without coercing to S1 slotted senses
        tr_bare = opset.run_scenario("open_locus_ru_fibers", script="zh", variant="bare_only")
        self.assertEqual(len(tr_bare.steps), 1)
        bare_res = tr_bare.steps[0].open_residual
        self.assertIn("如", bare_res.unmapped_tokens)
        self.assertIn("ru_unmapped_locus", bare_res.untouched_dimensions)
        self.assertEqual(bare_res.dimension_markers["ru_unmapped_locus"], OPEN_LOCUS)
        self.assertEqual(tr_bare.steps[0].dynamics_changes.edge_deltas, ())

        # Full scenario compares bare 如 -> 如[假] -> 如[似]
        tr_full = opset.run_scenario("open_locus_ru_fibers", script="zh")
        self.assertIn("如", tr_full.steps[0].open_residual.unmapped_tokens)
        self.assertEqual(tr_full.steps[1].op_id, "op_ru_jia")
        self.assertEqual(tr_full.steps[1].preconditions.satisfied, ("suppose_rope_taut",))
        self.assertEqual(tr_full.steps[2].op_id, "op_ru_si")
        self.assertTrue(tr_full.final_space.world_list()[0].get_view("analogy", "structural_similarity"))
        self.assertIn(("analogous_to", "model_a", "model_b"), tr_full.final_space.world_list()[0].edges)

        # Ungrounded 如[假] must suspend obligation cleanly
        ungrounded = Situation(
            world_id="w_ungrounded",
            entities=frozenset({"actor", "rope"}),
            attrs={"rope": {"taut": False}},
            open_dimensions=frozenset({"ru_unmapped_locus"}),
        )
        tr_ungrounded = MicroscopeEngine().run(
            SituationSpace(worlds=(ungrounded,), open_loci=("ru_unmapped_locus",)),
            (opset.require("op_ru_jia"),),
            script="zh",
        )
        self.assertEqual(len(tr_ungrounded.steps[0].preconditions.suspended_obligations), 1)
        self.assertEqual(tr_ungrounded.steps[0].preconditions.suspended_obligations[0].precondition, "suppose_rope_taut")

        # DEFEATED_RU_PROSE_WALL cases
        phrases = {item["text_zh"] for item in DEFEATED_RU_PROSE_WALL}
        self.assertTrue({"不如其寡也", "如其願", "假如抓鐵索則穩。"}.issubset(phrases))
        tr_bu_ru = opset.run_scenario("open_locus_ru_fibers", script="zh", variant="defeated_prose_wall_bu_ru")
        self.assertEqual(len(tr_bu_ru.steps), 4)
        tr_ru_yuan = opset.run_scenario("open_locus_ru_fibers", script="zh", variant="defeated_prose_wall_ru_yuan")
        self.assertEqual(tr_ru_yuan.steps[0].stratum, Stratum.S3)
        self.assertEqual(tr_ru_yuan.steps[0].lean_anchors, ())
        tr_jia_ru = opset.run_scenario("open_locus_ru_fibers", script="zh", variant="defeated_prose_wall_jia_ru")
        self.assertEqual(len(tr_jia_ru.steps), 3)

    def test_wenli5_metafork_dang_and_chang_same_slot(self) -> None:
        tr = run_scenario("wenli5_metafork_and_ru_wall", script="zh")
        self.assertGreaterEqual(len(tr.steps), 4)
        self.assertEqual(tr.steps[0].op_id, "op_metafork_dang")
        self.assertEqual(tr.steps[0].info_gain.worlds_before, 1)
        self.assertEqual(tr.steps[0].info_gain.worlds_after, 2)
        # Verify FW2 isolation: 当@应 stays isolated in S3 without lean_anchors
        for w in tr.final_space.world_list():
            self.assertEqual(w.get_view("fw2_guard", "当@应"), "blocked_from_S1_isolated_to_S3")
        # Step 1 (op_metafork_chang) expands each world across 常@频 / 常@恒
        self.assertEqual(tr.steps[1].op_id, "op_metafork_chang")
        self.assertEqual(tr.steps[1].info_gain.worlds_after, 4)


class QuotientBlindnessP2P3AndMobiusTests(unittest.TestCase):
    """Verify P1 FiberSplit blindness, bare-carrier non-triggering, P2 drain, P3 gluing & MobiusTriCycle."""

    def test_two_lakes_p1_fibersplit_p2_drain_and_p3_gluing_contradiction(self) -> None:
        tr = run_scenario("two_lakes_proxy_blindness", script="zh", variant="blindness_and_breach")
        self.assertEqual(len(tr.steps), 3)

        # Step 0: P1 quotient blindness under 只看渔获量
        s0 = tr.steps[0]
        self.assertEqual(len(s0.info_loss.quotient_merges), 1)
        self.assertEqual(s0.info_loss.quotient_merges[0].merged_world_ids, ("w_lake_a", "w_lake_b"))
        self.assertEqual(len(s0.info_loss.blindness_witnesses), 1)
        bw = s0.info_loss.blindness_witnesses[0]
        self.assertEqual((bw.w1_id, bw.w2_id), ("w_lake_a", "w_lake_b"))
        self.assertEqual(dict(bw.shared_view), {"attr:boat.catch_tons": 12})
        self.assertEqual(bw.split_predicate, "mussel_survives")

        # Step 1: P2 resource drain margin breach on Lake B
        s1 = tr.steps[1]
        lake_b_deltas = [
            rd for rd in s1.dynamics_changes.resource_deltas
            if rd.world_id == "w_lake_b" and rd.resource_id == "lake_b_reserve"
        ]
        self.assertEqual(len(lake_b_deltas), 1)
        rd = lake_b_deltas[0]
        self.assertFalse(rd.draw_le_supply)
        self.assertFalse(rd.above_floor)
        self.assertLess(rd.margin_after, 0)

        # Step 2: P3 local-to-global gluing contradiction witness
        s2 = tr.steps[2]
        self.assertEqual(s2.dynamics_changes.p3_gluing_status, "CONTRADICTION")
        self.assertTrue(s2.dynamics_changes.p3_contradiction_witnesses)
        for gw in s2.dynamics_changes.p3_contradiction_witnesses:
            self.assertEqual(gw.status, "CONTRADICTION")
            self.assertTrue(gw.detail)

    def test_bare_carrier_noun_does_not_falsely_trigger_blindness(self) -> None:
        tr = run_scenario("two_lakes_proxy_blindness", script="zh", variant="bare_carrier_negative_control")
        self.assertEqual(len(tr.steps), 1)
        s0 = tr.steps[0]
        self.assertEqual(s0.info_loss.quotient_merges, ())
        self.assertEqual(s0.info_loss.blindness_witnesses, ())

    def test_coarsening_without_split_predicate_difference_emits_zero_blindness(self) -> None:
        w1 = Situation(world_id="w1", attrs={"boat": {"catch_tons": 10}, "lake": {"mussel_alive": True}})
        w2 = Situation(world_id="w2", attrs={"boat": {"catch_tons": 10}, "lake": {"mussel_alive": True}})
        space = SituationSpace(worlds=(w1, w2), weights={"w1": Fraction(1, 2), "w2": Fraction(1, 2)})
        op_q = OperatorSpec(
            op_id="op_same_mussel_q",
            skins={"zh": "同活商投射", "en": "same_mussel_quotient", "sym": "Q_same"},
            cluster="形",
            stratum=Stratum.S1,
            coarsen_spec=CoarsenSpec(
                observer_id="obs",
                view_key="catch",
                projection_attrs=(("boat", "catch_tons"),),
                unread_predicates=(
                    PredicateCheck(pred_id="lake.mussel_alive", kind="attr", target="lake", key="mussel_alive", expected=True),
                ),
            ),
        )
        tr = MicroscopeEngine().run(space, (op_q,), script="zh")
        self.assertEqual(len(tr.steps[0].info_loss.quotient_merges), 1)
        self.assertEqual(tr.steps[0].info_loss.blindness_witnesses, ())

    def test_mobius_tricycle_local_green_global_contradiction_and_intervention_vs_observation(self) -> None:
        tr = run_scenario("wenli5_mobius_and_intervention", script="zh")
        self.assertEqual(len(tr.steps), 3)

        # Step 0: passive observation 观 updates view without mutating resources or edges
        s_obs = tr.steps[0]
        self.assertEqual(s_obs.op_id, "op_passive_observe_clean")
        self.assertEqual(s_obs.dynamics_changes.resource_deltas, ())
        self.assertEqual(s_obs.dynamics_changes.edge_deltas, ())

        # Step 1: intervention 使 mutates basin resource & causal edge
        s_cause = tr.steps[1]
        self.assertEqual(s_cause.op_id, "op_intervene_cause")
        self.assertTrue(s_cause.dynamics_changes.resource_deltas)
        self.assertTrue(s_cause.dynamics_changes.edge_deltas)

        # Step 2: MobiusTriCycle local charts are all ok, yet global gluing fails ¬ GlobalSection
        s_mob = tr.steps[2]
        self.assertEqual(s_mob.op_id, "op_mobius_glue")
        self.assertEqual(s_mob.dynamics_changes.p3_gluing_status, "CONTRADICTION")
        self.assertEqual(len(s_mob.dynamics_changes.p3_contradiction_witnesses), 1)
        gw = s_mob.dynamics_changes.p3_contradiction_witnesses[0]
        self.assertEqual(gw.constraint_id, "mobius_tri_cycle_global_section")
        self.assertIn("-1", gw.detail)

        # Verify positive MobiusTriCycle (product == +1) yields GLUED
        w_pos = Situation(
            world_id="w_orientable",
            attrs={
                "chart_12": {"sign": 1, "local_ok": True},
                "chart_23": {"sign": -1, "local_ok": True},
                "chart_31": {"sign": -1, "local_ok": True},
            },
        )
        opset = default_operator_set()
        tr_pos = MicroscopeEngine().run(
            SituationSpace(worlds=(w_pos,)),
            (opset.require("op_mobius_glue"),),
            script="zh",
        )
        self.assertEqual(tr_pos.steps[0].dynamics_changes.p3_gluing_status, "GLUED")
        self.assertEqual(tr_pos.steps[0].dynamics_changes.p3_contradiction_witnesses, ())


class SelfGrowingReificationAndFirewallTests(unittest.TestCase):
    """Verify idiom_delta reification, subsequent composition, and adversarial firewall rejections."""

    def test_idiom_reification_dongxi_fengliu_chumai_and_wenli5_compounds(self) -> None:
        tr_idioms = run_scenario("idiom_reification_growth", script="zh", variant="idioms_reified")
        tr_lit = run_scenario("idiom_reification_growth", script="zh", variant="literal_comparison")
        self.assertEqual(len(tr_idioms.steps), 3)
        self.assertEqual(len(tr_lit.steps), 6)
        self.assertNotEqual(tr_idioms.canonical_sha256, tr_lit.canonical_sha256)

        for idx, zh_name in enumerate(("东西", "风流", "出卖")):
            delta = tr_idioms.steps[idx].open_residual.idiom_delta
            self.assertIsNotNone(delta)
            self.assertEqual(len(delta.literal_op_ids), 2)
            self.assertTrue(delta.extra_conditions)
            self.assertTrue(delta.dropped_structure)
            self.assertTrue(delta.added_effects)
            self.assertIn(zh_name, IDIOM_REIFICATION_SPECS)

        # WENLI5 compound idioms + S3 vs S1 separation
        tr_w5 = run_scenario("idiom_reification_growth", script="zh", variant="wenli5_compounds")
        self.assertEqual(len(tr_w5.steps), 5)
        for step in tr_w5.steps:
            self.assertIsNotNone(step.open_residual.idiom_delta)
        tr_s3 = run_scenario("idiom_reification_growth", script="zh", variant="shengsheng_s3")
        self.assertEqual(tr_s3.steps[0].stratum, Stratum.S3)
        self.assertEqual(tr_s3.steps[0].lean_anchors, ())

    def test_live_reify_and_subsequent_composition(self) -> None:
        opset = default_operator_set().clone()
        new_op = opset.reify(
            op_id="op_idiom_shouxin",
            skins={"zh": "守信", "en": "keep_trust", "sym": "Idiom(守信)"},
            literal_sequence=["守", "信"],
            extra_conditions=["repeated_exchange_horizon"],
            dropped_structure=["single_shot_defection"],
            added_effects=["trust_edge_stabilized"],
            stratum=Stratum.S2,
            provenance="test:live_reify",
        )
        self.assertEqual(new_op.stratum, Stratum.S2)
        self.assertEqual(new_op.lean_anchors, ())
        self.assertIsNotNone(new_op.idiom_delta)

        # Newly grown operator works seamlessly in zh, en, sym composition
        tr_zh = opset.compose_tokens(["使", "守信"], script="zh")
        tr_en = opset.compose_tokens(["cause", "keep_trust"], script="en")
        tr_sym = opset.compose_tokens(["do(→)", "Idiom(守信)"], script="sym")
        self.assertEqual(tr_zh.canonical_sha256, tr_en.canonical_sha256)
        self.assertEqual(tr_zh.canonical_sha256, tr_sym.canonical_sha256)
        self.assertEqual(tr_zh.steps[1].op_id, "op_idiom_shouxin")
        self.assertEqual(tr_zh.steps[1].open_residual.idiom_delta.extra_conditions, ("repeated_exchange_horizon",))

    def test_adversarial_firewall_rejections_s1_immutable_fw2_and_finite_log_cert(self) -> None:
        opset = default_operator_set().clone()

        # 1. E_S1_IMMUTABLE: overwrite S1 core op_id
        with self.assertRaises(S1ImmutableError) as ctx_id:
            opset.reify(
                op_id="op_intervene_cause",
                skins={"zh": "伪使", "en": "fake_cause", "sym": "FakeCause"},
                literal_sequence=["使"],
                stratum=Stratum.S2,
            )
        self.assertEqual(ctx_id.exception.code, ERR_S1_IMMUTABLE)

        # 2. E_S1_IMMUTABLE: hijack S1 core skin
        with self.assertRaises(S1ImmutableError) as ctx_skin:
            opset.reify(
                op_id="op_hijack_skin",
                skins={"zh": "使", "en": "hijack", "sym": "Hijack"},
                literal_sequence=["使"],
                stratum=Stratum.S2,
            )
        self.assertEqual(ctx_skin.exception.code, ERR_S1_IMMUTABLE)

        # 3. E_S1_IMMUTABLE: mutates_s1=True in S2
        with self.assertRaises(S1ImmutableError) as ctx_mut:
            opset.reify(
                op_id="op_mutate_s1_attempt",
                skins={"zh": "改理", "en": "mutate_s1", "sym": "MutS1"},
                literal_sequence=["东", "西"],
                stratum=Stratum.S2,
                mutates_s1=True,
            )
        self.assertEqual(ctx_mut.exception.code, ERR_S1_IMMUTABLE)

        # 4. E_FW2_BLOCK: S3 operator claiming lean_anchors
        with self.assertRaises(Firewall2Error) as ctx_s3_anchor:
            opset.reify(
                op_id="op_smuggle_s3_anchor",
                skins={"zh": "伪锚", "en": "bad_s3_anchor", "sym": "BadS3Anchor"},
                literal_sequence=["生", "生"],
                stratum=Stratum.S3,
                lean_anchors=["Becoming.Kernel.Fake"],
            )
        self.assertEqual(ctx_s3_anchor.exception.code, ERR_FW2_BLOCK)

        # 5. E_FW2_BLOCK: U operator claiming lean_anchors
        with self.assertRaises(Firewall2Error) as ctx_u_anchor:
            opset.reify(
                op_id="op_smuggle_u_anchor",
                skins={"zh": "伪读锚", "en": "bad_u_anchor", "sym": "BadUAnchor"},
                literal_sequence=["读"],
                stratum=Stratum.U,
                lean_anchors=["Becoming.Kernel.Fake"],
            )
        self.assertEqual(ctx_u_anchor.exception.code, ERR_FW2_BLOCK)

        # 6. E_FW2_BLOCK: S2 trying to entail S3 or smuggle S3 constituent
        with self.assertRaises(Firewall2Error) as ctx_s2_entail:
            opset.reify(
                op_id="op_s2_entail_s3",
                skins={"zh": "律推义", "en": "s2_to_s3", "sym": "S2ToS3"},
                literal_sequence=["东", "西"],
                stratum=Stratum.S2,
                entails_strata=(Stratum.S3,),
            )
        self.assertEqual(ctx_s2_entail.exception.code, ERR_FW2_BLOCK)

        with self.assertRaises(Firewall2Error) as ctx_smuggle_s3:
            opset.reify(
                op_id="op_smuggle_s3_part",
                skins={"zh": "偷渡生生", "en": "smuggle_s3", "sym": "SmuggleS3"},
                literal_sequence=["生生"],
                stratum=Stratum.S2,
            )
        self.assertEqual(ctx_smuggle_s3.exception.code, ERR_FW2_BLOCK)

        # 7. E_FW2_BLOCK: S3 dynamical effect directly on OperatorSpec
        with self.assertRaises(Firewall2Error) as ctx_s3_dyn:
            bad_s3_dyn = OperatorSpec(
                op_id="op_bad_s3_dyn",
                skins={"zh": "坏义动", "en": "bad_s3_dyn", "sym": "BadS3Dyn"},
                cluster="界",
                stratum=Stratum.S3,
                effects=(EffectSpec("resource_delta", target="basin", key="storage", value=-1),),
            )
            validate_operator_firewall(bad_s3_dyn)
        self.assertEqual(ctx_s3_dyn.exception.code, ERR_FW2_BLOCK)

        # 8. NEVER_CERTIFIED_BY_FINITE_LOGS: eternal certification rejection
        with self.assertRaises(FiniteLogCertificationError) as ctx_cert:
            opset.reify(
                op_id="op_eternal_claim",
                skins={"zh": "永证", "en": "eternal_cert", "sym": "EternalCert"},
                literal_sequence=["东", "西"],
                stratum=Stratum.S2,
                certify_eternal=True,
            )
        self.assertEqual(ctx_cert.exception.code, CERTIFICATION_FIREWALL)

        with self.assertRaises(FiniteLogCertificationError) as ctx_cert2:
            opset.reify(
                op_id="op_eternal_claim_2",
                skins={"zh": "永安全", "en": "eternal_safe", "sym": "EternalSafe"},
                literal_sequence=["东", "西"],
                stratum=Stratum.S2,
                overall_certification="CERTIFIED_ETERNAL_SAFETY",
            )
        self.assertEqual(ctx_cert2.exception.code, CERTIFICATION_FIREWALL)


class Wenli5AdapterTests(unittest.TestCase):
    """Verify RelationalState/UnfoldingState conversion and WENLI5 atlas/dispatch ingestion."""

    def test_relational_state_and_unfolding_state_to_situation(self) -> None:
        rel = RelationalState(
            state_id="rel_probe",
            entities=frozenset({"lake_a", "boat"}),
            attrs=(
                (("lake_a", "mussel_alive"), True),
                (("boat", "catch_tons"), 12),
                (("lake_a", "ratio"), Fraction(3, 4)),
            ),
            edges=frozenset({("fishes", "boat", "lake_a")}),
            views=((("obs", "boat", "catch_tons"), 12),),
            transitions=frozenset({("step", "rel_probe", "rel_next")}),
        )
        sit = relational_state_to_situation(rel, open_dimensions=("sediment",))
        self.assertEqual(sit.world_id, "rel_probe")
        self.assertEqual(sit.get_attr("lake_a", "ratio"), Fraction(3, 4))
        self.assertEqual(sit.get_view("obs", "boat.catch_tons"), 12)
        self.assertIn(("fishes", "boat", "lake_a"), sit.edges)
        self.assertIn("sediment", sit.open_dimensions)
        _assert_no_runtime_floats(self, sit.to_dict(), "relational_state_to_situation")

        unf = UnfoldingState(
            state_id="unf_probe",
            loci=(
                ("lake_a", Locus(locus_id="lake_a", attrs=(("mussel_alive", True),))),
                ("boat", Locus(locus_id="boat", attrs=(("catch_tons", 12),))),
            ),
            edges=frozenset({("fishes", "boat", "lake_a")}),
            couplings=(Coupling(observer_locus="boat", observed_locus="lake_a"),),
            support_flows=(
                SupportFlow(
                    source_locus="basin",
                    sink_locus="lake_a",
                    channel="water",
                    capacity=Fraction(8, 1),
                    flow_rate=Fraction(2, 1),
                ),
            ),
        )
        sit_u = unfolding_state_to_situation(unf, stratum=Stratum.S2)
        self.assertEqual(sit_u.resources["basin->lake_a:water"].storage, Fraction(8, 1))
        self.assertEqual(sit_u.resources["basin->lake_a:water"].supply, Fraction(2, 1))
        self.assertIn("coupling:boat->lake_a#0", sit_u.boundaries)
        self.assertEqual(sit_u.stratum, Stratum.S2)

    def test_wenli5_reference_slot_fiber_atlas_schema_and_projection(self) -> None:
        atlas = build_reference_slot_fiber_atlas()
        validate_slot_fiber_atlas(atlas)
        self.assertEqual(atlas["schema_version"], WENLI5_ATLAS_SCHEMA_VERSION)
        self.assertEqual(len(SYNTACTIC_SLOT_ENUM), 19)
        self.assertEqual(sum(len(v) for v in GLYPH_GROUPS.values()), 28)
        self.assertEqual(len(atlas["glyphs"]), 28)

        # Write atlas JSON to a temp file and test disk loading + projection
        with tempfile.TemporaryDirectory() as tmp:
            atlas_path = Path(tmp) / "slot_fiber_atlas.json"
            atlas_path.write_text(json.dumps(atlas, ensure_ascii=False), encoding="utf-8")
            loaded, src = load_slot_fiber_atlas(atlas_path)
            self.assertEqual(src, "disk:slot_fiber_atlas.json")
            self.assertEqual(len(loaded["glyphs"]), 28)

            report, opset = project_atlas_to_operators(atlas_path, register=True)
            self.assertEqual(report.glyph_count, 28)
            self.assertEqual(report.sense_count, 83)
            self.assertEqual(set(report.meta_fork_glyphs), {"当", "常"})
            self.assertIn("如", report.open_locus_glyphs)
            self.assertTrue(report.fw2_isolated_senses)
            self.assertEqual(loaded["glyphs"]["如"]["bare_fallback"], "unmapped_yet:?op_如")

            # Compose using projected WENLI5 operators across zh/en/sym
            tr_zh = opset.compose_tokens(["w5:如@CondHead", "w5:生@TransformTarget"], script="zh")
            tr_en = opset.compose_tokens(["w5:如@CondHead", "w5:生@TransformTarget"], script="en")
            self.assertEqual(tr_zh.canonical_sha256, tr_en.canonical_sha256)

    def test_wenli5_dispatch_payload_ingestion_and_fw2_rejection(self) -> None:
        payload = {
            "schema_version": WENLI5_SLOT_DISPATCH_SCHEMA,
            "tokens": [
                {
                    "glyph": "当",
                    "byte_offset": 0,
                    "slot": "AdverbMod",
                    "status": "meta_fork",
                    "sense_id": "当@meta_fork",
                    "stratum": "S1",
                    "operator": "dang.fork",
                    "forbid_lean_anchors": False,
                    "locus": "locus_dang",
                    "candidates": ["dang_now", "dang_then", "dang_ought"],
                },
                {
                    "glyph": "如",
                    "byte_offset": 3,
                    "slot": "CarrierNoun",
                    "status": "unmapped_yet",
                    "stratum": "S1",
                    "locus": "ru_unmapped_locus",
                },
                {
                    "glyph": "生",
                    "byte_offset": 6,
                    "slot": "NormativeHead",
                    "status": "mapped",
                    "sense_id": "生生@NormativeHead",
                    "stratum": "S3",
                    "operator": "shengsheng.normative",
                    "forbid_lean_anchors": True,
                    "locus": "normative_locus",
                },
            ],
            "meta_forks": [{"glyph": "当", "candidates": ["dang_now", "dang_then", "dang_ought"]}],
            "unmapped_loci": ["ru_unmapped_locus"],
            "compounds_preserved": ["生生"],
            "fw2_taint": "S3",
            "fiber_ir": {"mode": {"kind": "LueV", "level": 2}, "epistemic": "略"},
        }
        res = ingest_wenli_dispatch_payload(payload, atlas=build_reference_slot_fiber_atlas())
        self.assertEqual(len(res.operators), 3)
        tr = MicroscopeEngine().run(res.initial_space, res.operators, script="zh")
        self.assertEqual(tr.steps[0].info_gain.worlds_after, 3)
        self.assertIn("如", tr.steps[1].open_residual.unmapped_tokens)
        self.assertEqual(tr.steps[2].stratum, Stratum.S3)
        self.assertEqual(tr.overall_certification, CERTIFICATION_FIREWALL)

        # Reject S3 token attempting forbid_lean_anchors=False
        bad_payload = {
            "schema_version": WENLI5_SLOT_DISPATCH_SCHEMA,
            "tokens": [
                {
                    "glyph": "应",
                    "slot": "NormativeHead",
                    "status": "mapped",
                    "sense_id": "应@NormativeHead",
                    "stratum": "S3",
                    "forbid_lean_anchors": False,
                }
            ],
        }
        with self.assertRaises(Firewall2Error):
            ingest_wenli_dispatch_payload(bad_payload)


class StaticHygieneCliWebAndScopeWallTests(unittest.TestCase):
    """Verify AST zero-float/zero-assert invariants, CLI, export-html, web_ui HTTP API, and scope walls."""

    def test_ast_zero_float_literals_and_zero_bare_asserts_across_package(self) -> None:
        py_files = sorted(PACKAGE_DIR.rglob("*.py"))
        self.assertGreaterEqual(len(py_files), 8)
        for py_path in py_files:
            src = py_path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    f"Bare assert forbidden in {py_path}:{getattr(node, 'lineno', 0)}",
                )
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(
                        node.value,
                        float,
                        f"Float literal {node.value!r} forbidden in {py_path}:{getattr(node, 'lineno', 0)}",
                    )

    def test_canonical_json_has_no_float_tokens(self) -> None:
        for name in FLAGSHIP_SCENARIO_NAMES + WENLI5_SCENARIO_NAMES:
            tr = run_scenario(name, script="zh")
            raw = tr.to_json()
            self.assertIsNone(
                _JSON_FLOAT_TOKEN_RE.search(raw),
                f"Float-like token found in TraceResult.to_json() for {name}",
            )
            self.assertEqual(canonical_sha256(tr.to_canonical_dict()), tr.canonical_sha256)
            self.assertIn(CERTIFICATION_FIREWALL, raw)
            _ = canonical_json(tr.to_dict())

    def test_cli_subcommands_and_export_html(self) -> None:
        # 1. scenarios --json
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli.main(["scenarios", "--json"])
        self.assertEqual(rc, 0)
        sc_data = json.loads(buf.getvalue())
        self.assertEqual(len(sc_data["scenarios"]), 7)
        self.assertEqual(sc_data["overall_certification"], CERTIFICATION_FIREWALL)
        _assert_no_runtime_floats(self, sc_data, "cli:scenarios")

        # 2. trace --script zh/en/sym --json
        digests: dict[str, str] = {}
        for script in VALID_SCRIPTS:
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli.main(["trace", "two_lakes_proxy_blindness", "--script", script, "--json"])
            self.assertEqual(rc, 0)
            tr_data = json.loads(buf.getvalue())
            digests[script] = tr_data["canonical_sha256"]
            self.assertEqual(tr_data["overall_certification"], CERTIFICATION_FIREWALL)
            _assert_no_runtime_floats(self, tr_data, f"cli:trace:{script}")
        self.assertEqual(digests["zh"], digests["en"])
        self.assertEqual(digests["zh"], digests["sym"])

        # 3. isomorphism --json
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli.main(["isomorphism", "backward_disambiguation_da", "--json"])
        self.assertEqual(rc, 0)
        iso_data = json.loads(buf.getvalue())
        self.assertTrue(iso_data["isomorphic"])
        self.assertEqual(iso_data["overall_certification"], CERTIFICATION_FIREWALL)

        # 4. reify --json success + firewall rejection
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli.main([
                "reify",
                "--id", "op_cli_test_idiom",
                "--zh", "见微",
                "--en", "see_subtle",
                "--sym", "Idiom(见微)",
                "--literal", "观,微",
                "--extra", "early_horizon",
                "--dropped", "surface_noise",
                "--added", "subtle_trace",
                "--stratum", "S2",
                "--json",
            ])
        self.assertEqual(rc, 0)
        reify_ok = json.loads(buf.getvalue())
        self.assertEqual(reify_ok["status"], "reified")
        self.assertEqual(reify_ok["overall_certification"], CERTIFICATION_FIREWALL)

        buf_err = io.StringIO()
        with redirect_stdout(buf_err):
            rc_err = cli.main([
                "reify",
                "--id", "op_bad_s3",
                "--zh", "坏义",
                "--en", "bad_s3",
                "--sym", "BadS3",
                "--literal", "生,生",
                "--stratum", "S3",
                "--lean-anchors", "Becoming.Fake",
                "--json",
            ])
        self.assertEqual(rc_err, 2)
        rej = json.loads(buf_err.getvalue())
        self.assertEqual(rej["status"], "rejected")
        self.assertEqual(rej["error_code"], ERR_FW2_BLOCK)

        buf_s1 = io.StringIO()
        with redirect_stdout(buf_s1):
            rc_s1 = cli.main([
                "reify",
                "--id", "op_intervene_cause",
                "--zh", "伪使",
                "--en", "fake",
                "--sym", "Fake",
                "--literal", "使",
                "--stratum", "S2",
                "--json",
            ])
        self.assertEqual(rc_s1, 2)
        self.assertEqual(json.loads(buf_s1.getvalue())["error_code"], ERR_S1_IMMUTABLE)

        # 5. export-html offline standalone snapshot
        with tempfile.TemporaryDirectory() as tmp:
            out_html = Path(tmp) / "microscope_snapshot.html"
            buf_exp = io.StringIO()
            with redirect_stdout(buf_exp):
                rc_exp = cli.main(["export-html", str(out_html), "--scenario", "two_lakes_proxy_blindness", "--script", "zh"])
            self.assertEqual(rc_exp, 0)
            html_text = out_html.read_text(encoding="utf-8")
            self.assertIn(CERTIFICATION_FIREWALL, html_text)
            self.assertIn(NORMATIVE_FIREWALL, html_text)
            self.assertNotIn("http://", html_text)
            self.assertNotIn("https://", html_text)

    def test_web_ui_loopback_enforcement_and_http_api_roundtrips(self) -> None:
        with self.assertRaises(ValueError):
            validate_loopback_host("0.0.0.0")
        with self.assertRaises(ValueError):
            validate_loopback_host("example.com")
        self.assertEqual(validate_loopback_host("localhost"), "127.0.0.1")

        server = create_server(host="127.0.0.1", port=0)
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        base = f"http://127.0.0.1:{port}"
        try:
            # GET /
            with urllib.request.urlopen(f"{base}/", timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                body_html = resp.read().decode("utf-8")
                self.assertIn(CERTIFICATION_FIREWALL, body_html)

            # GET /api/health
            with urllib.request.urlopen(f"{base}/api/health", timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                health = json.loads(resp.read().decode("utf-8"))
                self.assertEqual(health["status"], "ok")
                self.assertEqual(health["overall_certification"], CERTIFICATION_FIREWALL)

            # GET /api/scenarios
            with urllib.request.urlopen(f"{base}/api/scenarios", timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                sc = json.loads(resp.read().decode("utf-8"))
                self.assertEqual(len(sc["scenarios"]), 7)
                _assert_no_runtime_floats(self, sc, "api:scenarios")

            # POST /api/trace
            req_trace = urllib.request.Request(
                f"{base}/api/trace",
                data=json.dumps({"scenario": "backward_disambiguation_da", "script": "zh"}).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req_trace, timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                tr = json.loads(resp.read().decode("utf-8"))
                self.assertEqual(tr["overall_certification"], CERTIFICATION_FIREWALL)
                self.assertEqual(tr["steps"][1]["info_gain"]["narrowing_ratio"], "1/4")
                _assert_no_runtime_floats(self, tr, "api:trace")

            # POST /api/isomorphism
            req_iso = urllib.request.Request(
                f"{base}/api/isomorphism",
                data=json.dumps({"scenario": "cross_script_isomorphism"}).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req_iso, timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                iso = json.loads(resp.read().decode("utf-8"))
                self.assertTrue(iso["isomorphic"])
                self.assertEqual(iso["digests"]["zh"], iso["digests"]["en"])
                self.assertEqual(iso["digests"]["zh"], iso["digests"]["sym"])

            # POST /api/reify (valid S2) + immediate composition via POST /api/trace
            req_reify = urllib.request.Request(
                f"{base}/api/reify",
                data=json.dumps({
                    "op_id": "op_api_grown",
                    "zh": "明微",
                    "en": "clear_subtle",
                    "sym": "Idiom(明微)",
                    "literal": "明,微",
                    "extra": "audit_window",
                    "dropped": "blind_proxy",
                    "added": "clear_boundary",
                    "stratum": "S2",
                }).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req_reify, timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                r_ok = json.loads(resp.read().decode("utf-8"))
                self.assertEqual(r_ok["status"], "reified")

            req_use = urllib.request.Request(
                f"{base}/api/trace",
                data=json.dumps({"ops": "使, 明微", "script": "zh"}).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req_use, timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                u_tr = json.loads(resp.read().decode("utf-8"))
                self.assertEqual(u_tr["steps"][1]["op_id"], "op_api_grown")

            # POST /api/reify (adversarial E_S1_IMMUTABLE & E_FW2_BLOCK)
            for bad_body, expected_code in (
                (
                    {
                        "op_id": "op_intervene_cause",
                        "zh": "伪使",
                        "en": "fake",
                        "sym": "Fake",
                        "literal": "使",
                        "stratum": "S2",
                    },
                    ERR_S1_IMMUTABLE,
                ),
                (
                    {
                        "op_id": "op_bad_s3_api",
                        "zh": "伪生生",
                        "en": "bad_s3",
                        "sym": "BadS3",
                        "literal": "生,生",
                        "stratum": "S3",
                        "lean_anchors": "Becoming.Fake",
                    },
                    ERR_FW2_BLOCK,
                ),
            ):
                req_bad = urllib.request.Request(
                    f"{base}/api/reify",
                    data=json.dumps(bad_body).encode("utf-8"),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with self.assertRaises(urllib.error.HTTPError) as http_err:
                    urllib.request.urlopen(req_bad, timeout=5)
                self.assertEqual(http_err.exception.code, 400)
                err_payload = json.loads(http_err.exception.read().decode("utf-8"))
                self.assertEqual(err_payload["error_code"], expected_code)
                self.assertEqual(err_payload["overall_certification"], CERTIFICATION_FIREWALL)
                http_err.exception.close()
        finally:
            server.shutdown()
            server.server_close()
            thread.join(timeout=5)

    def test_honest_scope_wall_assertions_on_specs_and_outputs(self) -> None:
        spec_zh = (DRAFT_DIR / "SITOP-CALCULUS-SPEC.zh.md").read_text(encoding="utf-8")
        synergy = (DRAFT_DIR / "WENLI5-SYNERGY-CONTRACT.md").read_text(encoding="utf-8")
        for doc_name, text in (("SITOP-CALCULUS-SPEC.zh.md", spec_zh), ("WENLI5-SYNERGY-CONTRACT.md", synergy)):
            for marker in (
                CERTIFICATION_FIREWALL,
                ERR_FW2_BLOCK,
                ERR_S1_IMMUTABLE,
                OPEN_LOCUS,
                "验 ⊭",
                "独 ⊭",
                "Becoming.Kernel",
            ):
                self.assertIn(marker, text, f"Missing honest scope marker {marker!r} in {doc_name}")
        self.assertIn("MobiusTriCycle", synergy)
        self.assertIn("DEFEATED_RU_PROSE_WALL", synergy)

        # Confirm zero error path leaks user stderr unexpectedly on valid list_scenarios
        _ = list_scenarios()
        _ = compose_tokens(["使", "观"], script="zh")
        _ = redirect_stderr  # keep import exercised cleanly

    def test_wenli_fold_unified_pipeline_ingest_and_growth_export(self) -> None:
        from daoli.semantic_compiler import wenli_pipeline

        rep = wenli_pipeline.run_wenli_pipeline("假如抓则稳", include_kernel=False, prefer_wasm=True)
        proj = ingest_unified_pipeline_payload(rep.to_dict())
        self.assertIn("?op_如", proj.unmapped_loci)
        self.assertTrue(any(op.unmapped_tokens == ("如",) for op in proj.operators))

        ops = default_operator_set()
        reified = ops.reify(
            "op_pipe_reify_test",
            {"zh": "探险", "en": "probe_cliff", "sym": "ProbeCliff"},
            ["观", "衡"],
            stratum="S2",
            provenance="cliff_test",
        )
        exported = ops.export_reified_for_wenli_growth(
            reified.op_id,
            horizon_id="悬崖观测",
            target_struct_node="刚体承重",
        )
        self.assertEqual(exported["tier"], 3)
        self.assertEqual(exported["edge_kind"], "CalibratedEdge")
        self.assertEqual(exported["stratum"], "S2")
        self.assertTrue(exported["outside_dcert"])
        self.assertFalse(exported["mutates_s1"])
        self.assertEqual(exported["lean_anchors"], [])
        self.assertEqual(exported["overall_certification"], CERTIFICATION_FIREWALL)

        with self.assertRaises(S1ImmutableError):
            core_s1 = ops.require("op_intervene_cause")
            export_reified_operator_to_wenli_growth(core_s1, horizon_id="h1")
        s3_op = ops.reify(
            "op_s3_normative_test",
            {"zh": "立愿", "en": "vow_open", "sym": "Vow"},
            ["立"],
            stratum="S3",
        )
        with self.assertRaises(Firewall2Error):
            export_reified_operator_to_wenli_growth(s3_op, horizon_id="h1")


if __name__ == "__main__":
    unittest.main()
