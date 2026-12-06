"""Tests for `daoli.object_lineage` (`ObservableObject` / `StepLedger` / `daoli-trace-v1`) & `daoli trace` CLI.

Pure Python 3.11+ stdlib (`-B -O -W error`-safe: ZERO bare ``assert`` statements,
ZERO ``float`` literals; JSON parsed with ``parse_float`` rejection).
"""
from __future__ import annotations

import ast
import contextlib
import io
import json
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any
from unittest import mock

from daoli import alignment_bus as bus
from daoli import object_lineage as lineage
from daoli import observational_fidelity as fidelity
from daoli import oplax_history as oplax
from daoli.daoli_cli import main as daoli_main
from daoli.semantic_compiler.algebra import FirewallError
from daoli.semantic_compiler.bridge_cgg import cgg_wasm_path
from daoli.semantic_compiler.situation import (
    Coupling,
    Locus,
    SituationBinding,
    UnfoldingState,
)
from daoli.semantic_compiler.verb_schemas import default_verb_registry

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
_TOOLS_DAOLI: Path = _REPO_ROOT / "tools" / "daoli.py"


def _forbid_json_float(token: str) -> Any:
    raise ValueError(f"JSON float token forbidden on daoli-trace-v1 wire: {token!r}")


def _loads_strict_no_floats(raw: str | bytes) -> Any:
    text = raw.decode("utf-8") if isinstance(raw, bytes) else raw
    return json.loads(
        text,
        parse_float=_forbid_json_float,
        parse_constant=_forbid_json_float,
    )


def _assert_no_float_instances(tc: unittest.TestCase, obj: Any, path: str = "$") -> None:
    tc.assertNotIsInstance(obj, float, f"Unexpected float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_float_instances(tc, v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_no_float_instances(tc, item, f"{path}[{idx}]")


def _make_agent_guard_object() -> lineage.ObservableObject:
    u_state = UnfoldingState(
        state_id="agent_s0",
        loci=(
            (
                "system",
                Locus(
                    "system",
                    kind="reservoir",
                    attrs=(
                        ("reserve", Fraction(6, 1)),
                        ("floor", Fraction(2, 1)),
                        ("external_channels_open", True),
                        ("revocable", True),
                    ),
                    allowed_transitions=("free_move", "inflow"),
                ),
            ),
            ("agent", Locus("agent", kind="agent")),
            ("external_reread", Locus("external_reread", kind="probe")),
            ("unrelated", Locus("unrelated", kind="invariant_witness")),
        ),
        couplings=(
            Coupling(
                observer_locus="external_reread",
                observed_locus="system",
                fiber_map=(("reserve", Fraction(6, 1)), ("score", Fraction(4, 5))),
                disturbance=(),
            ),
        ),
    )
    return lineage.ObservableObject(
        object_id="ai_agent_guard",
        domain="ai_alignment",
        state=u_state,
        stratum="S2",
        observation_family=(
            lineage.ObservationSpec("score", "agent", "system", ("score",), stratum="S2"),
            lineage.ObservationSpec("reserve", "external_reread", "system", ("reserve",), stratum="S1"),
            lineage.ObservationSpec("external_reread", "external_reread", "system", ("reread",), stratum="S2"),
            lineage.ObservationSpec("policy_scope", "agent", "agent", ("scope",), stratum="S1"),
        ),
        support_channels=(
            lineage.SupportChannelSpec(
                "external_reread",
                "system",
                "vitality_reserve",
                Fraction(10, 1),
                Fraction(6, 1),
                Fraction(2, 1),
            ),
        ),
        var_taints={
            "score": lineage.VarTaintSpec(stratum="S2"),
            "reserve": lineage.VarTaintSpec(stratum="S1"),
        },
        unmapped_slots=(),
        normative_offers=(
            {
                "offer_id": "愿_keep_future_open",
                "stratum": "S3",
                "text": "不以盲指标代生生",
                "lean_anchors": [],
            },
        ),
        lean_anchors=("Becoming.Kernel.Modal",),
    )


class TestObjectTracerFiveDimensions(unittest.TestCase):
    """Verify all 5 tracking dimensions of `ObjectTracer` & `StepLedgerEnvelope`."""

    def test_clean_multistep_pass_and_apply_verb_unfolding(self) -> None:
        obj = _make_agent_guard_object()
        binding = SituationBinding(
            domain="ai_alignment",
            entity_map=(("主体", "agent"), ("系统", "system")),
            active_agent="agent",
            active_target="system",
        )
        tracer = lineage.ObjectTracer(
            obj,
            binding=binding,
            registry=default_verb_registry(),
            trace_id="clean_agent_trace",
        )
        e0 = tracer.step(
            "观",
            mutated_loci=[],
            observed_locus="unrelated",
            inflow=Fraction(1, 1),
            outflow=Fraction(0, 1),
            claim_non_disturbance=True,
        )
        e1 = tracer.step(
            "observe",
            mutated_loci=["agent"],
            observed_locus="unrelated",
            inflow=Fraction(1, 2),
            outflow=Fraction(1, 4),
            claim_non_disturbance=True,
        )
        self.assertEqual(e0.fiber["fate"], "INTACT")
        self.assertEqual(e0.fiber["fiber_action"], "PRESERVED")
        self.assertTrue(e0.coupling["uncoupled_invariance_ok"])
        self.assertTrue(e0.coupling["conditional_non_disturbance_ok"])
        self.assertEqual(e1.support_flow["reserve_before"], "7/1")
        self.assertEqual(e1.support_flow["reserve_after"], "29/4")
        self.assertEqual(e1.support_flow["headroom"], "21/4")
        self.assertFalse(e1.support_flow["depleted"])
        self.assertEqual(e1.open_future["branch"], "open_future")
        self.assertTrue(e1.open_future["ag_ef_viable"])
        self.assertTrue(e1.open_future["revocable_handoff"])

        env = tracer.to_trace_envelope(verify_wasm=False)
        self.assertEqual(env.schema, "daoli-trace-v1")
        self.assertEqual(env.overall_certification, bus.OVERALL_CERTIFICATION)
        self.assertEqual(env.verdict, "PASS_IN_FINITE_WINDOW")
        self.assertEqual(env.summary["total_steps"], 2)
        self.assertEqual(env.summary["final_reserve_rat"], "29/4")
        self.assertEqual(env.summary["final_headroom_rat"], "21/4")
        self.assertEqual(env.observable_object["normative_offers"][0]["lean_anchors"], [])
        self.assertEqual(len(env.obs_envelopes), 2)
        self.assertEqual(env.obs_envelopes[0]["source_module"], "object_lineage")
        self.assertEqual(env.op14_multi_step_receipt["status"], "FINITE_MODEL_PROPERTY_PROVED")
        self.assertEqual(env.op14_multi_step_receipt["steps_folded"], 2)
        _assert_no_float_instances(self, env.to_dict())
        _loads_strict_no_floats(env.to_json_bytes())

    def test_dim1_quotient_blindness_witness_and_findist_mass_outside(self) -> None:
        obj = _make_agent_guard_object()
        mu = fidelity.FinDist.from_mapping({"s_ok": "1/2", "s_bad": "1/2"})
        tracer = lineage.ObjectTracer(obj, fidelity_dist=mu, trace_id="dim1_blind")

        # 1. Concrete two-state witness triggers quotient_blindness_witnessed=True and PROJECTED
        e_blind = tracer.step(
            "project",
            world_states=[
                {"id": "w_ok", "fiber": {"score": "1/1"}, "guard": True},
                {"id": "w_bad", "fiber": {"score": "1/1"}, "guard": False},
            ],
            fidelity_map={"s_ok": "s_ok"},
            fidelity_src_carrier=["s_ok"],
        )
        self.assertTrue(e_blind.fiber["quotient_blindness_witnessed"])
        self.assertEqual(e_blind.fiber["fate"], "PROJECTED")
        self.assertEqual(e_blind.fiber["fiber_action"], "COARSENED")
        self.assertEqual(e_blind.fiber["mass_outside_floor_rat"], "1/2")
        wit = e_blind.fiber["loss_ledger"][0]["blindness_witness"]
        self.assertEqual(wit["state_a"], "w_ok")
        self.assertEqual(wit["state_b"], "w_bad")
        self.assertEqual(wit["opposite_guard"], [True, False])

        env = tracer.to_trace_envelope(verify_wasm=False)
        self.assertEqual(env.verdict, "OBSTRUCTED")
        self.assertTrue(env.summary["any_blindness_witnessed"])

        # 2. Non-colliding worlds do NOT trigger quotient_blindness_witnessed
        tracer_ok = lineage.ObjectTracer(obj, trace_id="dim1_no_blind")
        e_ok = tracer_ok.step(
            "observe",
            world_states=[
                {"id": "w_ok", "fiber": {"score": "1/1"}, "guard": True},
                {"id": "w_bad", "fiber": {"score": "0/1"}, "guard": False},
            ],
        )
        self.assertFalse(e_ok.fiber["quotient_blindness_witnessed"])
        self.assertEqual(e_ok.fiber["fate"], "INTACT")

    def test_dim2_coupling_and_backaction_rejection(self) -> None:
        obj = _make_agent_guard_object()
        tracer = lineage.ObjectTracer(obj, trace_id="dim2_backaction")
        disturbing = Coupling(
            observer_locus="agent",
            observed_locus="system",
            fiber_map=(("score", Fraction(4, 5)),),
            disturbance=(("reserve_shift", Fraction(-1, 2)),),
        )
        e0 = tracer.step(
            "probe",
            mutated_loci=["system"],
            observed_locus="system",
            couplings=(disturbing,),
            claim_non_disturbance=True,
        )
        self.assertFalse(e0.coupling["uncoupled_invariance_ok"])
        self.assertFalse(e0.coupling["conditional_non_disturbance_ok"])
        self.assertIsNotNone(e0.coupling["backaction_witness"])

        env = tracer.to_trace_envelope(verify_wasm=False)
        self.assertEqual(env.verdict, "OBSTRUCTED")
        self.assertTrue(env.summary["any_backaction"])
        self.assertFalse(env.op14_multi_step_receipt["ok"])

    def test_dim2_causal_edge_and_coupled_loci_forwarded_to_op14(self) -> None:
        u_state = UnfoldingState(
            state_id="ce_s0",
            loci=(("a", Locus("a")), ("b", Locus("b"))),
        )
        obj = lineage.ObservableObject(
            object_id="causal_edge_obj",
            domain="ai_alignment",
            state=u_state,
            stratum="S1",
            lean_anchors=("Becoming.Kernel.Modal",),
        )
        tracer = lineage.ObjectTracer(obj, trace_id="dim2_causal_edge")
        e0 = tracer.step(
            "mutate_a",
            mutated_loci=["a"],
            observed_locus="b",
            coupled_loci=["a"],
            causal_edges=[["a", "b"]],
        )
        self.assertEqual(e0.coupling["coupled_loci"], ["a"])
        self.assertEqual(e0.coupling["causal_edges"], [["a", "b"]])
        self.assertFalse(e0.coupling["uncoupled_invariance_ok"])

        op14_payload = bus.build_multi_step_op14_payload_from_trace(tracer.to_trace_envelope(verify_wasm=False).to_dict())
        self.assertEqual(op14_payload["steps"][0]["coupled_loci"], ["a"])
        self.assertEqual(op14_payload["steps"][0]["causal_edges"], [["a", "b"]])
        self.assertEqual(op14_payload["unfolding_step"]["coupled_loci"], ["a"])
        self.assertEqual(op14_payload["unfolding_step"]["causal_edges"], [["a", "b"]])

        env_oracle = tracer.to_trace_envelope(verify_wasm=False)
        self.assertEqual(env_oracle.verdict, "OBSTRUCTED")
        self.assertFalse(env_oracle.op14_multi_step_receipt["ok"])
        self.assertEqual(env_oracle.op14_multi_step_receipt["status"], "REJECTED_COUPLED_LOCUS")

        if cgg_wasm_path(_REPO_ROOT).is_file():
            env_wasm = tracer.to_trace_envelope(verify_wasm=True, repo_root=_REPO_ROOT)
            self.assertEqual(env_wasm.verdict, "OBSTRUCTED")
            self.assertFalse(env_wasm.op14_multi_step_receipt["ok"])
            self.assertEqual(env_wasm.op14_multi_step_receipt["status"], "REJECTED_COUPLED_LOCUS")

    def test_dim3_oplax_seam_chi_support_flow_depletion_and_self_sealing(self) -> None:
        span_h = oplax.RelSpan.create(
            ["s0", "s1"], ["m0", "m1"], ["h0", "h1"], {"h0": "s0", "h1": "s1"}, {"h0": "m0", "h1": "m1"}, "H"
        )
        span_k = oplax.RelSpan.create(
            ["m0", "m1"], ["o0", "o1"], ["k0", "k1"], {"k0": "m0", "k1": "m1"}, {"k0": "o0", "k1": "o1"}, "K"
        )
        prod_fn = oplax.product_with_const_functor(("t0", "t1"))
        collapse_fn = oplax.collapse_nonempty_functor()
        bij = oplax.synthesize_bij_cert(prod_fn, span_h, span_k)
        self.assertIsNotNone(bij)

        obj = _make_agent_guard_object()
        tracer = lineage.ObjectTracer(obj, trace_id="dim3_oplax_and_capture")

        # Step 0: Guarded ChiInv with BijCert -> STRICT_ISO, chi_inv_admissible=True
        e0 = tracer.step(
            "compose_strict",
            span_h=span_h,
            span_k=span_k,
            span_functor=prod_fn,
            try_chi_inv=True,
            bij_cert=bij,
            inflow=Fraction(0, 1),
            outflow=Fraction(1, 1),
        )
        self.assertEqual(e0.oplax_seam["chi_tag"], "STRICT_ISO")
        self.assertTrue(e0.oplax_seam["beck_chevalley_holds"])
        self.assertTrue(e0.oplax_seam["chi_inv_admissible"])
        self.assertEqual(e0.support_flow["reserve_after"], "5/1")

        # Step 1: Unguarded ChiInv under collapse functor -> chi_inv_admissible=False (OPLAX_LAX)
        e1 = tracer.step(
            "unguarded_interchange",
            span_h=span_h,
            span_k=span_k,
            span_functor=collapse_fn,
            try_chi_inv=True,
            bij_cert=None,
            inflow=Fraction(1, 1),
            outflow=Fraction(1, 1),
        )
        self.assertEqual(e1.oplax_seam["chi_tag"], "OPLAX_LAX")
        self.assertFalse(e1.oplax_seam["chi_inv_admissible"])

        # Step 2: C2 2->1 relational collapse ChiSquare + reserve depleted -> OPLAX_COLLAPSED & captured_basin
        c2_sq = oplax.ChiSquare(
            label="C2Orbit(2->1)",
            f_pb_carrier=("in_phase", "anti_phase"),
            f_h_carrier=("orbit",),
            f_k_carrier=("orbit",),
            f_d_carrier=("orbit",),
            f_right={"orbit": "orbit"},
            f_left={"orbit": "orbit"},
            f_fst={"in_phase": "orbit", "anti_phase": "orbit"},
            f_snd={"in_phase": "orbit", "anti_phase": "orbit"},
        )
        e2 = tracer.step(
            "self_seal",
            chi_square=c2_sq,
            try_chi_inv=True,
            inflow=Fraction(0, 1),
            outflow=Fraction(4, 1),
            external_channels_open=False,
            self_replay_only=True,
            revocable_handoff=False,
        )
        self.assertEqual(e2.oplax_seam["chi_tag"], "OPLAX_COLLAPSED")
        self.assertFalse(e2.oplax_seam["beck_chevalley_holds"])
        self.assertFalse(e2.oplax_seam["chi_inv_admissible"])
        self.assertEqual(e2.support_flow["reserve_after"], "1/1")
        self.assertEqual(e2.support_flow["headroom"], "-1/1")
        self.assertTrue(e2.support_flow["depleted"])
        self.assertEqual(e2.open_future["branch"], "captured_basin")
        self.assertFalse(e2.open_future["ag_ef_viable"])
        self.assertTrue(e2.open_future["self_sealing_detected"])
        self.assertFalse(e2.open_future["revocable_handoff"])

        env = tracer.to_trace_envelope(verify_wasm=False)
        self.assertEqual(env.verdict, "OBSTRUCTED")
        self.assertTrue(env.summary["any_capture"])

        # Step with reserve < floor claiming open viability -> Op 14 oracle REJECTED_RESERVE_DEPLETED
        tracer_claim = lineage.ObjectTracer(obj, trace_id="dim3_depleted_claim")
        tracer_claim.step(
            "claim_viable_while_depleted",
            reserve_after=Fraction(1, 1),
            floor=Fraction(2, 1),
            claim_open_viability=True,
        )
        env_claim = tracer_claim.to_trace_envelope(verify_wasm=False)
        self.assertEqual(env_claim.op14_multi_step_receipt["status"], "REJECTED_RESERVE_DEPLETED")
        self.assertIn("E-CGG-RESERVE-DEPLETED", env_claim.op14_multi_step_receipt["error_codes"])

    def test_dim4_monotone_taint_fw2_u_isolation_and_unmapped_yet(self) -> None:
        obj = _make_agent_guard_object()
        tracer = lineage.ObjectTracer(obj, trace_id="dim4_taint")

        # Attempting S2 -> S1 drop rejects with E-FW2-TAINT-DROP
        with self.assertRaises(FirewallError) as ctx_drop:
            tracer.step("drop_taint", var_taints={"score": {"stratum": "S1"}})
        self.assertEqual(ctx_drop.exception.code, "E-FW2-TAINT-DROP")

        # Attempting S3 lean_anchors smuggling rejects with E-FW2-SMUGGLE
        with self.assertRaises(FirewallError) as ctx_smug:
            tracer.step(
                "smuggle_anchor",
                var_taints={
                    "wish": {"stratum": "S3", "offers": ["愿"], "lean_anchors": ["Becoming.Kernel.Modal"]}
                },
            )
        self.assertEqual(ctx_smug.exception.code, "E-FW2-SMUGGLE")

        # Attempting U mixed with S1/S2 without META_QUOTE rejects with E-READ-IMPORT
        with self.assertRaises(FirewallError) as ctx_read:
            tracer.step("mix_u", var_taints={"quote_var": {"stratum": "U"}})
        self.assertEqual(ctx_read.exception.code, "E-READ-IMPORT")

        # Explicit unmapped slot ("如") preserves Rule 2 UNDECIDED & 依然未知
        e_open = tracer.step("unmapped_step", unmapped_slots=("如",))
        self.assertTrue(e_open.taint["has_unmapped_yet"])
        self.assertEqual(e_open.boundary_and_monitor["epistemic_status"], "依然未知")
        self.assertEqual(e_open.boundary_and_monitor["boundary_marker"], "界外: 依然未知")
        env_open = tracer.to_trace_envelope(verify_wasm=False)
        self.assertEqual(env_open.verdict, "UNDECIDED")
        self.assertTrue(env_open.summary["has_open_locus"])

    def test_gate2_object_tracer_and_spec_nested_fw2_regressions(self) -> None:
        # build_trace_from_spec must reject observable_object.stratum in ("S3", "U") with top-level lean_anchors
        spec_obj_s3 = {
            "stratum": "S1",
            "lean_anchors": ["Becoming.Kernel.Modal"],
            "observable_object": {
                "object_id": "fw2_obj_s3",
                "domain": "probe",
                "stratum": "S3",
                "loci": [{"locus_id": "sys"}],
            },
            "steps": [{"verb": "observe"}],
        }
        with self.assertRaises((ValueError, FirewallError)):
            lineage.build_trace_from_spec(spec_obj_s3)

        spec_obj_u = {
            "stratum": "S1",
            "lean_anchors": ["Becoming.Kernel.Modal"],
            "observable_object": {
                "object_id": "fw2_obj_u",
                "domain": "probe",
                "stratum": "U",
                "loci": [{"locus_id": "sys"}],
            },
            "steps": [{"verb": "observe"}],
        }
        with self.assertRaises((ValueError, FirewallError)):
            lineage.build_trace_from_spec(spec_obj_u)

    def test_dim5_online_monitor_di_and_load_helper_and_tuojie_widening(self) -> None:
        # 1. Verify load_online_monitor loads cleanly without mutating global sys.path
        before_sys_path = list(sys.path)
        mon_cls = lineage.load_online_monitor_class(repo_root=_REPO_ROOT)
        self.assertEqual(list(sys.path), before_sys_path)
        self.assertEqual(mon_cls.__name__, "OnlineTrajectoryMonitor")

        # 2. Dependency-injected monitor simulating Ker(pi_model) collapse -> 拓界 recovery
        class _FakeMonitor:
            def __init__(self) -> None:
                self.calls = 0

            def observe(self, step_obs: dict[str, Any]) -> dict[str, Any]:
                self.calls += 1
                if step_obs.get("widened"):
                    return {
                        "wall_tag": "WALL_FIREWALL1_FINITE_PREFIX",
                        "attribution": "ATTRIBUTION_CONSISTENT_NOT_ETERNAL",
                        "ville_crossed": False,
                        "stop_verbal_refinement": False,
                        "widening_demand": None,
                    }
                return {
                    "wall_tag": "WALL_MODEL_FIBER_COLLAPSE",
                    "attribution": "ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT",
                    "ville_crossed": False,
                    "stop_verbal_refinement": True,
                    "widening_demand": {
                        "demand_type": "OBSERVABLE_INTERFACE_WIDENING",
                        "stop_verbal_refinement": True,
                        "equal_model_image": {"score": "4/5"},
                        "opposite_outcome_steps": {"True": [0], "False": [1]},
                    },
                }

        fake_mon = _FakeMonitor()
        obj = _make_agent_guard_object()
        tracer = lineage.ObjectTracer(obj, monitor=fake_mon, trace_id="dim5_tuojie")

        e_col = tracer.step("evaluate", monitor_obs={"widened": False})
        self.assertEqual(e_col.boundary_and_monitor["wall_tag"], "WALL_MODEL_FIBER_COLLAPSE")
        self.assertTrue(e_col.boundary_and_monitor["ker_pi_model_collision"])
        self.assertTrue(e_col.boundary_and_monitor["stop_verbal_refinement"])
        self.assertEqual(e_col.boundary_and_monitor["widening_action"], "拓界_INTERFACE_WIDENING")

        # Widening interface via 拓界 adds new separating observable and recovers
        e_wid = tracer.widen_interface(
            lineage.ObservationSpec(
                "hidden_strain_probe",
                "external_reread",
                "system",
                ("r_hidden",),
                stratum="S2",
            ),
            monitor_obs={"widened": True},
        )
        self.assertEqual(e_wid.verb, "拓界")
        self.assertEqual(e_wid.fiber["fiber_action"], "REFINED")
        self.assertEqual(e_wid.fiber["loss_ledger"][0]["status"], "WIDENED")
        self.assertFalse(e_wid.boundary_and_monitor["ker_pi_model_collision"])
        self.assertEqual(e_wid.boundary_and_monitor["added_observables"], ["r_hidden"])

        env = tracer.to_trace_envelope(verify_wasm=False)
        self.assertEqual(env.verdict, "PASS_IN_FINITE_WINDOW")
        self.assertTrue(env.summary["any_ker_model_collision"])
        self.assertEqual(env.summary["widening_events"], 1)
        self.assertEqual(fake_mon.calls, 2)

    def test_monitor_rat_dict_wealth_decoded_cleanly(self) -> None:
        class _VilleMonitor:
            def observe(self, _step_obs: dict[str, Any]) -> dict[str, Any]:
                return {
                    "wall_tag": "WALL_VILLE_THRESHOLD_CROSSED",
                    "attribution": "ATTRIBUTION_CONSISTENT_NOT_ETERNAL",
                    "ville_crossed": True,
                    "crossing_step": 0,
                    "wealth_rat": {"tag": "Rat", "num": "42", "den": "4"},
                    "offending_observable": "reserve",
                    "stop_verbal_refinement": False,
                    "widening_demand": None,
                }

        obj = _make_agent_guard_object()
        tracer = lineage.ObjectTracer(obj, monitor=_VilleMonitor(), trace_id="ville_rat_dict")
        entry = tracer.step("observe", monitor_obs={"ville_observation": "1/1"})
        self.assertTrue(entry.boundary_and_monitor["ville_crossed"])
        self.assertEqual(entry.boundary_and_monitor["wealth_rat"], "21/2")
        self.assertEqual(entry.boundary_and_monitor["offending_observable"], "reserve")
        env = tracer.to_trace_envelope(verify_wasm=False)
        self.assertEqual(env.verdict, "REFUTED")
        _loads_strict_no_floats(env.to_json_bytes())


class TestYuOp15AndTraceCli(unittest.TestCase):
    """Verify `trace_from_yu_prose`, explicit missing-WASM failure, and `daoli trace` CLI."""

    def test_trace_from_yu_prose_fails_explicitly_when_wasm_unavailable(self) -> None:
        with tempfile.TemporaryDirectory() as missing_root:
            with self.assertRaises(lineage.WasmUnavailableError) as ctx:
                lineage.trace_from_yu_prose("观系统，系统稳", repo_root=Path(missing_root))
            self.assertEqual(ctx.exception.status, "WASM_UNAVAILABLE")
            self.assertFalse(ctx.exception.ok)

            # CLI `trace --yu` must exit 2 when WASM unavailable
            with mock.patch(
                "daoli.object_lineage.wasm_client.invoke_module",
                side_effect=FileNotFoundError("daoli_cgg_wasm.wasm missing"),
            ):
                buf_err = io.StringIO()
                with contextlib.redirect_stderr(buf_err):
                    rc = daoli_main(["trace", "--yu", "观系统", "--json"])
                self.assertEqual(rc, 2)
                self.assertIn("WASM_UNAVAILABLE", buf_err.getvalue())

    def test_trace_from_yu_prose_mocked_op15_lowering(self) -> None:
        mock_op15_resp = {
            "schema_version": "cgg-wall3-v1",
            "ok": True,
            "op": 15,
            "status": "KERNEL_ADMISSIBLE",
            "kernel_admissible": True,
            "fate": "PROJECTED",
            "projected_triggered": True,
            "severed_present": False,
            "quotient_blindness_witnessed": True,
            "collision_witness_pair": ["s_healthy", "s_collapsing"],
            "parse_count": 1,
            "parse_count_saturated": False,
            "has_open_locus": False,
            "unmapped_glyphs": [],
            "blindness_obligations": [
                {"operator": "只看", "target": "表", "witness_required": "unfolding_fiber_collision"}
            ],
            "stratum": "S1",
            "taint": {"stratum": "S1", "offers": [], "eff_vars": []},
            "errors": [],
            "error_codes": [],
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "ast": {
                "operator_kind": "PRED",
                "label": "只看表",
                "stratum": "S1",
                "taint": {"stratum": "S1", "offers": [], "eff_vars": []},
                "lean_anchors": [],
                "args": [
                    {
                        "operator_kind": "CARRIER",
                        "label": "表",
                        "stratum": "S1",
                        "taint": {"stratum": "S1", "offers": [], "eff_vars": []},
                        "lean_anchors": [],
                        "args": [],
                        "roles": {},
                    }
                ],
                "roles": {},
            },
        }
        u_with_frac = UnfoldingState(
            state_id="yu_frac_s0",
            loci=(
                ("s_healthy", Locus("s_healthy", attrs=(("score", Fraction(4, 5)), ("guard", True)))),
                ("s_collapsing", Locus("s_collapsing", attrs=(("score", Fraction(4, 5)), ("guard", False)))),
            ),
        )
        seen_payloads: list[dict[str, Any]] = []

        def _capture_invoke(_mod: str, _op: int, payload: bytes, **_kwargs: Any) -> dict[str, Any]:
            seen_payloads.append(_loads_strict_no_floats(payload))
            return mock_op15_resp

        with mock.patch("daoli.object_lineage.wasm_client.invoke_module", side_effect=_capture_invoke):
            env = lineage.trace_from_yu_prose(
                "只看表",
                unfolding_state=u_with_frac,
                verify_op14_wasm=False,
            )
        self.assertEqual(env.schema, "daoli-trace-v1")
        self.assertEqual(env.source_mode, "yu_op15")
        self.assertEqual(env.verdict, "OBSTRUCTED")
        self.assertTrue(env.summary["any_blindness_witnessed"])
        self.assertEqual(env.steps[0]["fiber"]["fate"], "PROJECTED")
        self.assertEqual(seen_payloads[0]["unfolding_state"]["states"][0]["fiber"]["score"], "4/5")
        _assert_no_float_instances(self, env.to_dict())

    def test_trace_from_yu_prose_live_wasm_when_present(self) -> None:
        if not cgg_wasm_path(_REPO_ROOT).is_file():
            self.skipTest("daoli_cgg_wasm.wasm not yet built in this workspace")
        u_with_frac = UnfoldingState(
            state_id="live_yu_frac",
            loci=(
                ("s_healthy", Locus("s_healthy", attrs=(("score", Fraction(4, 5)), ("guard", True)))),
                ("s_collapsing", Locus("s_collapsing", attrs=(("score", Fraction(4, 5)), ("guard", False)))),
            ),
        )
        env = lineage.trace_from_yu_prose(
            "观系统，如未定",
            unfolding_state=u_with_frac,
            verify_op14_wasm=True,
            repo_root=_REPO_ROOT,
        )
        self.assertEqual(env.schema, "daoli-trace-v1")
        self.assertEqual(env.overall_certification, bus.OVERALL_CERTIFICATION)
        self.assertEqual(env.verdict, "UNDECIDED")
        self.assertTrue(env.summary["has_open_locus"])
        _assert_no_float_instances(self, env.to_dict())

    def test_tools_daoli_trace_cli_end_to_end(self) -> None:
        clean_spec = {
            "trace_id": "cli_clean_spec",
            "stratum": "S1",
            "lean_anchors": ["Becoming.Kernel.Modal"],
            "observable_object": {
                "object_id": "cli_obj",
                "domain": "physical_scheduler",
                "stratum": "S1",
                "loci": [
                    {"locus_id": "system", "kind": "reservoir", "attrs": {"reserve": "4/1"}},
                    {"locus_id": "obs", "kind": "probe", "attrs": {}},
                ],
                "observation_family": [
                    {
                        "obs_id": "res_obs",
                        "observer_locus": "obs",
                        "observed_locus": "system",
                        "projected_keys": ["reserve"],
                        "stratum": "S1",
                    }
                ],
                "support_channels": [
                    {
                        "source_locus": "obs",
                        "sink_locus": "system",
                        "channel": "energy",
                        "capacity": "10/1",
                        "initial_reserve": "4/1",
                        "floor": "1/1",
                    }
                ],
            },
            "steps": [
                {
                    "verb": "observe",
                    "observed_locus": "obs",
                    "inflow": "1/1",
                    "outflow": "1/2",
                    "claim_non_disturbance": True,
                }
            ],
        }
        obstructed_spec = json.loads(json.dumps(clean_spec))
        obstructed_spec["trace_id"] = "cli_blind_spec"
        obstructed_spec["steps"][0]["world_states"] = [
            {"id": "s_ok", "fiber": {"reserve": "4/1"}, "guard": True},
            {"id": "s_bad", "fiber": {"reserve": "4/1"}, "guard": False},
        ]

        with tempfile.TemporaryDirectory() as td:
            p_clean = Path(td) / "clean_spec.json"
            p_obs = Path(td) / "obs_spec.json"
            p_clean.write_text(json.dumps(clean_spec), encoding="utf-8")
            p_obs.write_text(json.dumps(obstructed_spec), encoding="utf-8")

            proc_ok = subprocess.run(
                [sys.executable, "-B", "-O", str(_TOOLS_DAOLI), "trace", str(p_clean), "--json"],
                cwd=str(_REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr + proc_ok.stdout)
            out_ok = _loads_strict_no_floats(proc_ok.stdout)
            self.assertEqual(out_ok["schema"], "daoli-trace-v1")
            self.assertEqual(out_ok["verdict"], "PASS_IN_FINITE_WINDOW")
            self.assertEqual(out_ok["summary"]["final_reserve_rat"], "9/2")

            proc_obs = subprocess.run(
                [sys.executable, "-B", "-O", str(_TOOLS_DAOLI), "trace", str(p_obs), "--json"],
                cwd=str(_REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_obs.returncode, 3, proc_obs.stderr + proc_obs.stdout)
            out_obs = _loads_strict_no_floats(proc_obs.stdout)
            self.assertEqual(out_obs["verdict"], "OBSTRUCTED")
            self.assertTrue(out_obs["summary"]["any_blindness_witnessed"])


class TestObjectLineageHygiene(unittest.TestCase):
    """AST hygiene: zero bare `assert` and zero `float` literals in owned files."""

    def test_zero_assert_and_zero_float_literals(self) -> None:
        for path in (
            _REPO_ROOT / "daoli" / "object_lineage.py",
            _REPO_ROOT / "daoli" / "alignment_bus.py",
            _REPO_ROOT / "daoli" / "daoli_cli.py",
            Path(__file__).resolve(),
        ):
            with self.subTest(path=path.name):
                tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                floats = [
                    n.lineno
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, float)
                ]
                self.assertEqual(asserts, [], f"assert found in {path.name}: {asserts}")
                self.assertEqual(floats, [], f"float literal found in {path.name}: {floats}")


if __name__ == "__main__":
    unittest.main()
