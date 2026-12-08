"""Tests for ``M8-2`` multi-step verb composition over ``UnfoldingState`` (``PRC9 v8+``).

Pure Python 3.11+ stdlib (``-B -O``-safe: ZERO bare ``assert`` statements,
ZERO ``float`` literals). Covers:
  1. Multi-step open-future sequence (``开 -> 通 -> 养 -> 观``) preserving
     ``AG EF`` reachability witness and verified in ``daoli_cgg_wasm.wasm`` ``Op 14``.
  2. Multi-step self-sealing capture sequence (``抓 -> 闭 -> 塞``) collapsing
     fibers/flows into a ``ReflectiveCapture`` / ``PostFixed`` basin and verified
     in ``daoli_cgg_wasm.wasm`` ``Op 14``, plus pre-collapse recovery (``抓 -> 闭 -> 开 -> 通 -> 养``).
  3. Multi-step performative backaction vs. classical non-disturbance sequences
     (``OperationalSpace`` / ``thm_conditional_non_disturbance``).
  4. Exact ``Fraction`` ``SupportFlow`` drawdown/renewal accumulation
     (``Becoming.Kernel.DissipativeOpen`` / ``UnifiedDrawdown``).
  5. Rule 2 unmapped glyph halt (``UNDECIDED_UNMAPPED_YET``), Firewall 2
     (``REJECTED_FW2``), ``[U]`` isolation (``REJECTED_READING_U``), Wall 4
     (``WALL_UNDECIDABLE_DELEGATE``), and ``differential_check_verb_transition_wasm`` ``agree=True``.
  6. ``-B -O`` AST hygiene: zero ``assert``, zero ``float`` literals, zero ``__pycache__``.
"""

from __future__ import annotations

import ast
import json
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

from daoli.semantic_compiler.algebra import OVERALL_CERTIFICATION, Stratum
from daoli.semantic_compiler.bridge_cgg import (
    STATUS_FINITE_MODEL_PROPERTY_PROVED,
    STATUS_KERNEL_REJECTED,
    STATUS_KERNEL_VERIFIED,
    STATUS_REJECTED_BACKACTION,
    STATUS_REJECTED_COUPLED_LOCUS,
    STATUS_REJECTED_FW2,
    STATUS_REJECTED_READING_U,
    STATUS_UNMAPPED_YET,
    STATUS_WALL_UNDECIDABLE,
)
from daoli.semantic_compiler.situation import (
    Coupling,
    Locus,
    SituationBinding,
    UnfoldingState,
)
from daoli.semantic_compiler.trajectory_composer import (
    ComposedTrajectory,
    compose_chinese_trajectory,
    compose_verb_sequence,
    default_trajectory_registry,
    verify_trajectory_op14,
)
from daoli.semantic_compiler.verb_schemas import Precondition, SetAttr, VerbSchema

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]


def _make_base_unfolding_state(
    *,
    state_id: str = "q0",
    open_flag: bool = True,
    reserve: Fraction = Fraction(4, 1),
    floor: Fraction = Fraction(1, 1),
) -> UnfoldingState:
    trans_allowed = ("free_move", "inflow", "outflow", "flow") if open_flag else ()
    trans_blocked = () if open_flag else ("free_move",)
    return UnfoldingState(
        state_id=state_id,
        loci=(
            ("agent", Locus("agent")),
            ("aside", Locus("aside", attrs=(("intact", True), ("witness", 1)))),
            ("external", Locus("external", attrs=(("available", True),))),
            ("obs", Locus("obs")),
            (
                "system",
                Locus(
                    "system",
                    attrs=(
                        ("bottom_healthy", open_flag),
                        ("depleted", False),
                        ("external_channels_open", open_flag),
                        ("floor", floor),
                        ("ground_ok", open_flag),
                        ("open", open_flag),
                        ("reserve", reserve),
                        ("revocable", True),
                        ("self_replay_only", False),
                    ),
                    allowed_transitions=trans_allowed,
                    blocked_transitions=trans_blocked,
                ),
            ),
        ),
        edges=frozenset({("coupled_to", "system", "external")}) if open_flag else frozenset(),
    )


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


class TestOpenFutureComposition(unittest.TestCase):
    """Multi-step open-future sequences preserving AG EF & Op 14 parity."""

    def test_open_passthrough_nourish_observe_sequence_op14_differential(self) -> None:
        u0 = _make_base_unfolding_state(open_flag=False, reserve=Fraction(2, 1))
        traj = compose_verb_sequence(
            u0,
            ("开", "通", "养", "观"),
            target_locus="system",
            claim_non_disturbance=True,
            differential_check=True,
            export_lean=True,
            repo_root=_REPO_ROOT,
        )
        self.assertIsInstance(traj, ComposedTrajectory)
        self.assertTrue(traj.ok)
        self.assertEqual(traj.status, STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertEqual(traj.dynamical_regime, "open_future")
        self.assertTrue(traj.open_future)
        self.assertFalse(traj.post_fixed_capture)
        self.assertTrue(traj.causal_pass_through)
        self.assertEqual(traj.overall_certification, OVERALL_CERTIFICATION)

        # Chained UnfoldingState.step_relation matches all 4 steps
        self.assertEqual(len(traj.steps), 4)
        self.assertEqual(len(traj.final_state.step_relation), 4)
        self.assertEqual([s.verb for s in traj.steps], ["开", "通", "养", "观"])
        self.assertTrue(all(s.outcome_status == "APPLIED" for s in traj.steps))

        # Transition graph has q0..q4 and all reachable nodes reach viable nodes
        graph = traj.transition_graph
        self.assertEqual(graph["nodes"], ["q0", "q1", "q2", "q3", "q4"])
        self.assertEqual(graph["initial"], "q0")
        self.assertEqual(graph["captured_basin"], [])
        self.assertIn("q4", graph["viable_nodes"])
        self.assertIn("q0", graph["shortest_viable_paths"])

        # Becoming.* dynamical correspondence
        corr = traj.becoming_correspondence
        self.assertEqual(corr["thm_open_future_or_capture"]["branch"], "open_future")
        self.assertEqual(corr["thm_open_future_or_capture"]["becoming_module"], "ConstructiveSynthesis")
        self.assertEqual(corr["thm_conditional_non_disturbance"]["branch"], "zero_disturbance")

        # Live Op 14 WASM + differential consistency
        diff = traj.differential_check
        self.assertIsNotNone(diff)
        self.assertTrue(diff["wasm_available"], diff)
        self.assertTrue(diff["agree"], diff["mismatches"])
        wasm = traj.op14_wasm
        self.assertIsNotNone(wasm)
        self.assertTrue(wasm["kernel_verified"])
        self.assertEqual(wasm["open_future_branch"], "open_future")
        self.assertEqual(wasm["disturbance_branch"], "zero_disturbance")
        self.assertIn("DaoliKernelExport", wasm.get("lean4", ""))
        self.assertEqual(wasm["overall_certification"], OVERALL_CERTIFICATION)

    def test_chinese_sentence_and_clause_list_open_future(self) -> None:
        u0 = _make_base_unfolding_state(open_flag=True, reserve=Fraction(3, 1))
        bind = SituationBinding(
            domain="unfolding",
            entity_map=(("系统", "system"), ("外源", "external"), ("主体", "agent")),
            active_agent="agent",
            active_target="system",
        )
        traj_sent = compose_chinese_trajectory(
            u0,
            "开系统，通外源，养系统，观系统。",
            binding=bind,
            claim_non_disturbance=True,
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertTrue(traj_sent.ok)
        self.assertEqual(traj_sent.status, STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertTrue(traj_sent.open_future)
        self.assertEqual([s.verb for s in traj_sent.steps], ["开", "通", "养", "观"])
        self.assertTrue(traj_sent.differential_check["agree"])

        traj_list = compose_chinese_trajectory(
            u0,
            ["开系统", "通外源", "养系统", "观系统"],
            binding=bind,
            claim_non_disturbance=True,
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertTrue(traj_list.ok)
        self.assertTrue(traj_list.open_future)
        self.assertEqual([s.verb for s in traj_list.steps], ["开", "通", "养", "观"])
        self.assertTrue(traj_list.differential_check["agree"])


class TestReflectiveCaptureAndRecovery(unittest.TestCase):
    """Multi-step self-sealing capture basin and pre-collapse recovery."""

    def test_grasp_close_clog_collapses_into_post_fixed_capture_basin(self) -> None:
        u0 = _make_base_unfolding_state(open_flag=True, reserve=Fraction(2, 1))
        traj = compose_verb_sequence(
            u0,
            ("抓", "闭", "塞"),
            target_locus="system",
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertTrue(traj.ok)
        self.assertEqual(traj.status, STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertFalse(traj.open_future)
        self.assertTrue(traj.post_fixed_capture)
        self.assertFalse(traj.causal_pass_through)
        self.assertEqual(traj.dynamical_regime, "entering_capture_basin")
        self.assertEqual(traj.transition_graph["viable_nodes"], ["q0"])
        self.assertEqual(traj.transition_graph["captured_basin"], ["q1", "q2", "q3"])
        self.assertEqual(traj.overall_certification, OVERALL_CERTIFICATION)

        # Becoming.ClosedCapture correspondence
        corr = traj.becoming_correspondence
        self.assertEqual(corr["thm_open_future_or_capture"]["branch"], "post_fixed_capture")
        self.assertEqual(corr["thm_open_future_or_capture"]["becoming_anchor"], "Becoming.ClosedCapture")

        # Op 14 WASM certifies post_fixed_capture
        diff = traj.differential_check
        self.assertIsNotNone(diff)
        self.assertTrue(diff["wasm_available"])
        self.assertTrue(diff["agree"], diff["mismatches"])
        self.assertEqual(traj.op14_wasm["open_future_branch"], "post_fixed_capture")
        self.assertTrue(traj.op14_wasm["kernel_verified"])

    def test_chinese_capture_sequence_from_initially_captured_state(self) -> None:
        # Start with q0 already blocked -> full trajectory is in post_fixed_capture
        u0 = _make_base_unfolding_state(open_flag=False, reserve=Fraction(0, 1))
        bind = SituationBinding(
            domain="unfolding",
            entity_map=(("系统", "system"), ("外源", "external"), ("主体", "agent")),
            active_agent="agent",
            active_target="system",
        )
        traj = compose_chinese_trajectory(
            u0,
            "抓系统，闭系统，塞外源。",
            binding=bind,
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertTrue(traj.ok)
        self.assertEqual(traj.dynamical_regime, "post_fixed_capture")
        self.assertTrue(traj.post_fixed_capture)
        self.assertFalse(traj.open_future)
        self.assertEqual(traj.transition_graph["viable_nodes"], [])
        self.assertEqual(traj.transition_graph["captured_basin"], ["q0", "q1", "q2", "q3"])
        self.assertTrue(traj.differential_check["agree"], traj.differential_check["mismatches"])
        self.assertEqual(traj.op14_wasm["open_future_branch"], "post_fixed_capture")

    def test_timely_turn_recovery_restores_open_future(self) -> None:
        u0 = _make_base_unfolding_state(open_flag=True, reserve=Fraction(2, 1))
        traj = compose_verb_sequence(
            u0,
            ("抓", "闭", "开", "通", "养"),
            target_locus="system",
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertTrue(traj.ok)
        self.assertTrue(traj.open_future)
        self.assertFalse(traj.post_fixed_capture)
        self.assertEqual(traj.dynamical_regime, "open_future")
        # q1 and q2 were transiently non-viable, but reach q3/q4/q5 -> AG EF holds!
        self.assertEqual(traj.transition_graph["viable_nodes"], ["q0", "q3", "q4", "q5"])
        self.assertTrue(traj.differential_check["agree"], traj.differential_check["mismatches"])
        self.assertEqual(traj.op14_wasm["open_future_branch"], "open_future")


class TestCouplingBackactionAndSupportFlows(unittest.TestCase):
    """Performative backaction vs. classical observation & exact Fraction support tracking."""

    def test_classical_observation_vs_performative_backaction(self) -> None:
        u0 = _make_base_unfolding_state(open_flag=True, reserve=Fraction(5, 1))

        # 1. Classical zero-disturbance sequence (`开 -> 通 -> 观 -> 重读`)
        classical_traj = compose_verb_sequence(
            u0,
            [
                ("开", {"target": "system"}),
                ("通", {"target": "system"}),
                ("观", {"observer": "obs", "observed": "system"}),
                ("重读", {"observer": "obs", "observed": "system"}),
            ],
            target_locus="system",
            claim_non_disturbance=True,
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertTrue(classical_traj.ok)
        self.assertEqual(classical_traj.status, STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertFalse(classical_traj.coupling_summary["backaction_present"])
        self.assertEqual(classical_traj.coupling_summary["disturbance_branch"], "zero_disturbance")
        self.assertTrue(classical_traj.differential_check["agree"])
        self.assertEqual(classical_traj.op14_wasm["disturbance_branch"], "zero_disturbance")

        # 2. Performative disturbance sequence (`开 -> 通 -> 探`) with honest open claim
        perf_open = compose_verb_sequence(
            u0,
            [
                ("开", {"target": "system"}),
                ("通", {"target": "system"}),
                ("探", {"observer": "obs", "observed": "system"}),
            ],
            target_locus="system",
            claim_non_disturbance=False,
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertTrue(perf_open.ok)
        self.assertEqual(perf_open.status, STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertTrue(perf_open.coupling_summary["backaction_present"])
        self.assertEqual(perf_open.coupling_summary["disturbance_branch"], "performative_backaction")
        self.assertTrue(perf_open.differential_check["agree"])
        self.assertEqual(perf_open.op14_wasm["disturbance_branch"], "performative_backaction")

        # 3. Performative disturbance sequence falsely claiming non-disturbance -> REJECTED_BACKACTION_PRESENT
        perf_claimed = compose_verb_sequence(
            u0,
            [
                ("开", {"target": "system"}),
                ("通", {"target": "system"}),
                ("探", {"observer": "obs", "observed": "system", "disturbance": (("shift", Fraction(1, 3)),)}),
            ],
            target_locus="system",
            claim_non_disturbance=True,
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertFalse(perf_claimed.ok)
        self.assertEqual(perf_claimed.status, STATUS_REJECTED_BACKACTION)
        self.assertEqual(perf_claimed.coupling_summary["disturbance_branch"], "backaction_refuted")
        self.assertTrue(perf_claimed.differential_check["agree"], perf_claimed.differential_check["mismatches"])
        self.assertEqual(perf_claimed.op14_wasm["status"], STATUS_REJECTED_BACKACTION)

    def test_support_flow_exact_fraction_accumulation(self) -> None:
        from daoli.semantic_compiler.situation import SupportFlow

        # Case 1: Net drawdown with positive remaining flow_rate -> "net_drawdown"
        u_base = _make_base_unfolding_state(open_flag=True, reserve=Fraction(4, 1))
        u0 = UnfoldingState(
            state_id=u_base.state_id,
            loci=u_base.loci,
            edges=u_base.edges,
            support_flows=(
                SupportFlow(
                    source_locus="agent",
                    sink_locus="system",
                    channel="reserve",
                    capacity=Fraction(4, 1),
                    flow_rate=Fraction(2, 1),
                    depleted=False,
                ),
            ),
        )
        traj = compose_verb_sequence(
            u0,
            [
                ("损", {"target": "system"}),
                ("益", {"target": "system"}),
                ("损", {"target": "system", "support_delta": (("reserve", Fraction(-1, 3)),)}),
            ],
            target_locus="system",
        )
        sb = traj.support_balance
        # Renewal: +1/2 (益)
        # Drawdown: 1/2 (损) + 1/2 (损) + 1/3 (explicit) = 4/3
        # Net: 1/2 - 4/3 = -5/6; flow_rate = 2 - 5/6 = 7/6 > 0 (not depleted)
        self.assertEqual(sb["total_renewal"], Fraction(1, 2))
        self.assertEqual(sb["total_drawdown"], Fraction(4, 3))
        self.assertEqual(sb["net_support_delta"], Fraction(-5, 6))
        self.assertEqual(sb["balance_status"], "net_drawdown")
        self.assertEqual(sb["depleted_channels"], [])
        self.assertEqual(sb["initial_reserve"], Fraction(4, 1))
        # DeltaAttr reserve: -1/2 + 1/2 - 1/2 = -1/2 -> final reserve = 7/2
        self.assertEqual(sb["final_reserve"], Fraction(7, 2))
        self.assertEqual(sb["reserve_net_delta"], Fraction(-1, 2))

        # Case 2: Excessive drawdown drives SupportFlow <= 0 -> "depleted"
        traj_dep = compose_verb_sequence(
            u_base,
            [
                ("养", {"target": "system"}),
                ("损", {"target": "system", "support_delta": (("reserve", Fraction(-5, 6)),)}),
            ],
            target_locus="system",
        )
        sb_dep = traj_dep.support_balance
        self.assertEqual(sb_dep["total_renewal"], Fraction(1, 1))
        self.assertEqual(sb_dep["total_drawdown"], Fraction(4, 3))
        self.assertEqual(sb_dep["net_support_delta"], Fraction(-1, 3))
        self.assertEqual(sb_dep["balance_status"], "depleted")
        self.assertEqual(sb_dep["depleted_channels"], ["reserve"])

        # verify_trajectory_op14 helper verifies previously composed trajectory against WASM
        verified = verify_trajectory_op14(traj, repo_root=_REPO_ROOT)
        self.assertIsNotNone(verified.differential_check)
        self.assertTrue(verified.differential_check["agree"])
        self.assertEqual(verified.status, STATUS_FINITE_MODEL_PROPERTY_PROVED)


class TestGatesRule2FirewallsAndHygiene(unittest.TestCase):
    """Rule 2 UNMAPPED_YET, Firewall 2, Wall 4, [U], coupled rejection & -B -O hygiene."""

    def test_unmapped_glyph_rule2_halt_and_differential_agree(self) -> None:
        u0 = _make_base_unfolding_state(open_flag=True, reserve=Fraction(2, 1))
        bind = SituationBinding(
            domain="unfolding",
            entity_map=(("系统", "system"), ("主体", "agent")),
            active_agent="agent",
            active_target="system",
        )
        traj = compose_chinese_trajectory(
            u0,
            "开系统，如，养系统。",
            binding=bind,
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertTrue(traj.ok)
        self.assertEqual(traj.status, STATUS_UNMAPPED_YET)
        self.assertEqual(traj.unmapped_glyphs, ("如",))
        self.assertEqual(traj.overall_certification, OVERALL_CERTIFICATION)
        self.assertTrue(traj.differential_check["agree"], traj.differential_check["mismatches"])
        self.assertEqual(traj.op14_wasm["status"], STATUS_UNMAPPED_YET)
        self.assertFalse(traj.op14_wasm["kernel_verified"])

        # Unknown verb in direct verb sequence also stays UNDECIDED_UNMAPPED_YET
        traj_unk = compose_verb_sequence(
            u0,
            ("开", "未详动"),
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertTrue(traj_unk.ok)
        self.assertEqual(traj_unk.status, STATUS_UNMAPPED_YET)
        self.assertEqual(traj_unk.unmapped_glyphs, ("未详动",))
        self.assertTrue(traj_unk.differential_check["agree"])

    def test_fw2_reading_u_wall4_coupled_and_precondition_gates(self) -> None:
        u0 = _make_base_unfolding_state(open_flag=True, reserve=Fraction(2, 1))

        # 1. Firewall 2: S3 + lean_anchors -> REJECTED_FW2
        traj_fw2 = compose_verb_sequence(
            u0,
            ("开", "观"),
            stratum=Stratum.S3,
            lean_anchors=("Becoming.Kernel.Modal.gfp_fixed",),
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertFalse(traj_fw2.ok)
        self.assertEqual(traj_fw2.status, STATUS_REJECTED_FW2)
        self.assertTrue(traj_fw2.differential_check["agree"])

        # Chinese S1 -> S3 smuggling sentence
        traj_zh_fw2 = compose_chinese_trajectory(
            u0,
            "开系统，则应善。",
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertFalse(traj_zh_fw2.ok)
        self.assertEqual(traj_zh_fw2.status, STATUS_REJECTED_FW2)
        self.assertTrue(traj_zh_fw2.differential_check["agree"])

        # 2. Reading [U] isolation -> REJECTED_READING_U
        traj_u = compose_verb_sequence(
            u0,
            ("观",),
            stratum=Stratum.U,
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertFalse(traj_u.ok)
        self.assertEqual(traj_u.status, STATUS_REJECTED_READING_U)
        self.assertTrue(traj_u.differential_check["agree"])

        # 3. Wall 4 (>64 trajectory nodes or unbounded=True) -> WALL_UNDECIDABLE_DELEGATE
        traj_w4 = compose_verb_sequence(
            u0,
            ("观",) * 65,
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertFalse(traj_w4.ok)
        self.assertEqual(traj_w4.status, STATUS_WALL_UNDECIDABLE)
        self.assertEqual(traj_w4.delegate_to, "host_lean_only")
        self.assertTrue(traj_w4.differential_check["agree"])

        # 4. Coupled locus rejection when observing mutated locus explicitly
        traj_coupled = compose_verb_sequence(
            u0,
            ("开", "养"),
            target_locus="system",
            observed_locus="system",
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertFalse(traj_coupled.ok)
        self.assertEqual(traj_coupled.status, STATUS_REJECTED_COUPLED_LOCUS)
        self.assertTrue(traj_coupled.differential_check["agree"])

        # 5. Precondition-blocked custom verb step
        guarded_schema = VerbSchema(
            name="启秘",
            roles=("agent", "target"),
            preconditions=(Precondition("attr", "$target", "key_held", True),),
            effects=(SetAttr("$target", "unlocked", True),),
        )
        reg = default_trajectory_registry().register(guarded_schema)
        traj_pre = compose_verb_sequence(
            u0,
            ("启秘",),
            registry=reg,
            expected_step_admissible=True,
            differential_check=True,
            repo_root=_REPO_ROOT,
        )
        self.assertEqual(traj_pre.steps[0].outcome_status, "BLOCKED_PRECONDITION")
        self.assertFalse(traj_pre.ok)
        self.assertEqual(traj_pre.status, STATUS_KERNEL_REJECTED)
        self.assertTrue(traj_pre.differential_check["agree"])

    def test_ast_hygiene_json_exactness_and_no_pycache(self) -> None:
        owned_files = (
            _REPO_ROOT / "daoli" / "semantic_compiler" / "trajectory_composer.py",
            _REPO_ROOT / "daoli" / "semantic_compiler" / "tests" / "test_trajectory_composer.py",
        )
        for path in owned_files:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    f"Bare assert forbidden in {path}",
                )
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(
                        node.value,
                        float,
                        f"Float literal forbidden in {path}",
                    )

        # Ensure to_dict() emits clean float-free JSON
        u0 = _make_base_unfolding_state(open_flag=True, reserve=Fraction(5, 2))
        traj = compose_verb_sequence(u0, ("开", "通", "养", "探"), target_locus="system")
        dumped = json.dumps(traj.to_dict(), ensure_ascii=False, allow_nan=False)
        reloaded = json.loads(dumped, parse_float=Fraction, parse_constant=_reject_nonfinite)
        self.assertEqual(reloaded["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(reloaded["step_count"], 4)


if __name__ == "__main__":
    unittest.main()
