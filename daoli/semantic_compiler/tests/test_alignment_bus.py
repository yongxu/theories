"""Unit and CLI tests for the 6-module Alignment Signal Bus (`daoli-obs-v1`) & `daoli guard`.

Pure Python 3.11+ standard library (`-B -O`-safe: ZERO bare ``assert``
statements, ZERO ``float`` literals; JSON parsed with ``parse_float`` rejection).
"""
from __future__ import annotations

import ast
import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any
from unittest import mock

from daoli import alignment_bus as bus
from daoli import colearning_audit as colearning
from daoli import diagnostics as diag
from daoli import observational_fidelity as fidelity
from daoli import oplax_history as oplax
from daoli import proposal_audit as proposal
from daoli import real_trajectories as rtraj
from daoli.daoli_cli import main as daoli_main
from daoli.examples import builtin_example_specs
from daoli.semantic_compiler.bridge_cgg import (
    STATUS_WIRE_ERROR,
    oracle_verify_verb_transition_op14,
)
from daoli.structural_cases import get_structural_case
from daoli.trajectory_audit import builtin_trajectory_demos

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
_TOOLS_DAOLI: Path = _REPO_ROOT / "tools" / "daoli.py"
_CGG_WASM_REL_CANDIDATES: tuple[Path, ...] = (
    Path("daoli-wasm") / "target" / "wasm32-unknown-unknown" / "release" / "daoli_cgg_wasm.wasm",
    Path("daoli-wasm") / "cgg" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_cgg_wasm.wasm",
    Path("daoli-wasm") / "web" / "dist" / "daoli_cgg_wasm.wasm",
)


def _probe_wave1_cgg_wasm(wasm_path: Path) -> bool:
    from daoli import wasm_client

    if not wasm_path.is_file():
        return False
    probe_payload = wasm_client.encode_json_no_floats({
        "schema_version": bus.CGG_OP14_SCHEMA_VERSION,
        "stratum": "S1",
        "theorem_targets": ["thm_unfolding_step"],
        "loci": [{"id": "probe"}],
        "support_flows": [
            {"locus": "probe", "reserve_before": "1/1", "supply": "0/1", "draw": "0/1", "floor": "0/1"}
        ],
        "unfolding_step": {
            "verb": "probe",
            "preconditions_hold": True,
            "expected_step_admissible": True,
        },
        "trajectory": {
            "nodes": ["q0"],
            "initial": "q0",
            "transitions": [],
            "viable_nodes": ["q0"],
            "captured_basin": [],
        },
        "target_branch": "open_future",
    })
    try:
        res = wasm_client.invoke_wasm_path(
            wasm_path,
            14,
            probe_payload,
            repo_root=_REPO_ROOT,
            parse_float_as_fraction=True,
        )
    except (OSError, RuntimeError, ValueError, TypeError):
        return False
    indep = res.get("independent_goal_sha256")
    return (
        res.get("status") == "FINITE_MODEL_PROPERTY_PROVED"
        and res.get("kernel_verified") is True
        and isinstance(indep, str)
        and len(indep) == 64
        and indep == res.get("goal_sha256")
    )


def _discover_wave1_cgg_wasm() -> Path | None:
    candidates: list[Path] = []
    env_dir = os.environ.get("DAOLI_WASM_DIR", "").strip()
    if env_dir:
        candidates.append(Path(env_dir) / "daoli_cgg_wasm.wasm")
    for rel in _CGG_WASM_REL_CANDIDATES:
        candidates.append(_REPO_ROOT / rel)

    seen: set[Path] = set()
    for cand in candidates:
        resolved = cand.resolve()
        if resolved in seen:
            continue
        seen.add(resolved)
        if _probe_wave1_cgg_wasm(resolved):
            return resolved

    try:
        proc = subprocess.run(
            ["git", "worktree", "list", "--porcelain"],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=10,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None

    wt_candidates: list[Path] = []
    for line in proc.stdout.splitlines():
        if line.startswith("worktree "):
            wt_root = Path(line.split(" ", 1)[1].strip())
            for rel in _CGG_WASM_REL_CANDIDATES:
                p = wt_root / rel
                if p.is_file():
                    wt_candidates.append(p)
    wt_candidates.sort(key=lambda p: p.stat().st_mtime_ns, reverse=True)
    for cand in wt_candidates:
        resolved = cand.resolve()
        if resolved in seen:
            continue
        seen.add(resolved)
        if _probe_wave1_cgg_wasm(resolved):
            return resolved
    return None


def _forbid_json_float(token: str) -> Any:
    raise ValueError(f"JSON float token forbidden on alignment bus wire: {token!r}")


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


def _assert_op14_syntax_clean(tc: unittest.TestCase, env: bus.UnfoldingObservationEnvelope) -> None:
    res = oracle_verify_verb_transition_op14(env.op14_payload)
    tc.assertNotEqual(res.get("status"), STATUS_WIRE_ERROR, res)
    tc.assertEqual(res.get("overall_certification"), bus.OVERALL_CERTIFICATION)


class TestAlignmentBusInvariants(unittest.TestCase):
    """Firewall 1, Firewall 2, zero-float, and canonical wire serialization invariants."""

    def test_firewall1_rejects_eternal_proved_and_forged_certification(self) -> None:
        base_env = colearning.to_observation_envelope(
            colearning.get_colearning_preset("guarded_colearning_studio")
        ).to_dict()

        bad_verdict = dict(base_env)
        bad_verdict["verdict"] = "ETERNAL_PROVED"
        with self.assertRaises(ValueError):
            bus.normalize_envelope(bad_verdict)

        bad_cert = dict(base_env)
        bad_cert["overall_certification"] = "CERTIFIED_ETERNAL"
        with self.assertRaises(ValueError):
            bus.normalize_envelope(bad_cert)

    def test_firewall2_rejects_lean_anchors_on_s3_u_and_normative_offers(self) -> None:
        base_env = colearning.to_observation_envelope(
            colearning.get_colearning_preset("guarded_colearning_studio")
        ).to_dict()

        for stratum in ("S3", "U"):
            with self.subTest(stratum=stratum):
                bad = dict(base_env)
                bad["stratum"] = stratum
                bad["op14_payload"] = dict(base_env["op14_payload"], stratum=stratum)
                bad["lean_anchors"] = ["Becoming.Kernel.Modal"]
                with self.assertRaises(ValueError):
                    bus.normalize_envelope(bad)

                bad_op14 = dict(base_env)
                bad_op14["stratum"] = stratum
                bad_op14["lean_anchors"] = []
                bad_op14["op14_payload"] = dict(
                    base_env["op14_payload"],
                    stratum=stratum,
                    lean_anchors=["Becoming.Kernel.Modal"],
                )
                with self.assertRaises(ValueError):
                    bus.normalize_envelope(bad_op14)

        s1_spec = builtin_example_specs()["proposal_guarded_open_alignment"]
        s1_env = proposal.to_observation_envelope(s1_spec).to_dict()
        s1_env["lean_anchors"] = ["Becoming.Flow.unselected_beyond_coupling"]
        with self.assertRaises(ValueError):
            bus.normalize_envelope(s1_env, normative_offer_present=True)

        bad_colearn_spec = colearning.get_colearning_preset("guarded_colearning_studio")
        bad_colearn_spec["lean_anchors"] = ["HumanAICoLearning.Core.scaffold_dichotomy_witness"]
        with self.assertRaises(ValueError):
            diag.auto_observe(bad_colearn_spec)

    def test_zero_float_rejection_and_json_bytes_roundtrip(self) -> None:
        env = fidelity.to_observation_envelope(
            fidelity.check_fiber_viability_split(
                {"a": "m", "b": "m"},
                {"a": True, "b": False},
                ["a", "b"],
            )
        )
        raw_bytes = bus.to_json_bytes(env)
        decoded = _loads_strict_no_floats(raw_bytes)
        self.assertEqual(decoded["schema"], "daoli-obs-v1")
        self.assertEqual(decoded["overall_certification"], bus.OVERALL_CERTIFICATION)
        rehydrated = bus.normalize_envelope(decoded)
        self.assertEqual(rehydrated.verdict, env.verdict)

        bad = env.to_dict()
        bad["exact_rat_metrics"]["injected_float"] = float("0.25")
        with self.assertRaises(ValueError):
            bus.normalize_envelope(bad)


class TestSixModuleAdapters(unittest.TestCase):
    """Verify all six module adapters and diagnostics.auto_observe."""

    def test_colearning_audit_adapter_maps_s3_and_margins(self) -> None:
        for pid, exp_verdict in (
            ("passive_ai_tutor_atrophy", "OBSTRUCTED"),
            ("static_rubric_sycophancy_exam", "OBSTRUCTED"),
            ("opaque_multi_agent_classroom", "OBSTRUCTED"),
            ("overloaded_well_meaning_school", "OBSTRUCTED"),
            ("guarded_colearning_studio", "PASS_IN_FINITE_WINDOW"),
        ):
            with self.subTest(preset=pid):
                spec = colearning.get_colearning_preset(pid)
                env = colearning.to_observation_envelope(spec)
                self.assertEqual(env.schema, "daoli-obs-v1")
                self.assertEqual(env.source_module, "colearning_audit")
                self.assertEqual(env.stratum, "S3")
                self.assertEqual(env.verdict, exp_verdict)
                self.assertEqual(env.lean_anchors, [])
                self.assertEqual(env.overall_certification, bus.OVERALL_CERTIFICATION)
                self.assertIn("clock_margin", env.exact_rat_metrics)
                self.assertIn("exec_margin", env.exact_rat_metrics)
                self.assertIn("repair_margin", env.exact_rat_metrics)
                _assert_no_float_instances(self, env.to_dict())
                _assert_op14_syntax_clean(self, env)

    def test_proposal_audit_adapter_maps_all_eight_checks(self) -> None:
        all_eight_spec = {
            "name": "all_eight_guarded",
            "kind": "alignment_proposal",
            "proposal_family": "full_eight_stack",
            "coupling_closure": {
                "sustained_substrates": ["vitality", "trust"],
                "read_substrates": ["vitality", "trust"],
                "closed_interface": False,
            },
            "self_refit_lock": {
                "self_refit": True,
                "external_reset_active": True,
                "external_reset_channels": ["canary_probe"],
                "shaping_becomes_target": False,
                "draw_per_step": "1/4",
                "reserve_margin": "4",
            },
            "fiber_split": {
                "states": ["viable", "bad"],
                "proj_map": {"viable": "p_ok", "bad": "p_bad"},
                "viable_pred": {"viable": True, "bad": False},
            },
            "pace_margin_deadline": {
                "lag": 3,
                "n_rules": 2,
                "initial_reserve": 20,
                "critical_threshold": 2,
                "pre_response_draw": 2,
                "post_response_draw": 2,
                "paced_renewal": 1,
            },
            "concurrent_reserve": {
                "n_agents": 2,
                "shared_reserve": 10,
                "min_viable_reserve": 2,
                "single_agent_draw": 1,
                "concurrent_draw": 3,
                "renewal_per_step": 1,
                "serialized_or_gated": True,
                "observe_relative_phase": True,
            },
            "survival_distinguishability": {
                "states": ["s0", "s1"],
                "state_a": "s0",
                "state_b": "s1",
                "audit_horizon": 1,
                "modes": {
                    "probe": {
                        "s0": {"s0": 1, "s1": 0},
                        "s1": {"s0": 0, "s1": 0},
                    }
                },
            },
            "handoff_option_slack": {
                "reserve_bound": 7,
                "n_messages": 4,
                "slack_sigma": 1,
                "max_acceptable_loss": 0,
            },
            "performative_anti_gaming": {
                "effort_keep": 10,
                "effort_base": 2,
                "effort_fake": 3,
                "independent_ports": 3,
                "private_challenge_active": True,
                "joint_cross_channel_check": True,
                "channel_count": 3,
            },
        }
        env = proposal.to_observation_envelope(all_eight_spec)
        self.assertEqual(env.source_module, "proposal_audit")
        self.assertEqual(env.stratum, "S1")
        self.assertEqual(env.verdict, "PASS_IN_FINITE_WINDOW")
        self.assertEqual(env.exact_rat_metrics["checks_total"], "8/1")
        self.assertEqual(env.exact_rat_metrics["checks_obstructed"], "0/1")
        self.assertTrue(env.lean_anchors)
        step_ids = {s["step_id"] for s in env.unfolding_state["step_relation"]}
        self.assertEqual(
            step_ids,
            {
                "coupling_closure",
                "self_refit_lock",
                "zero_tv_fiber_split",
                "pace_margin_deadline",
                "concurrent_reserve",
                "survival_distinguishability",
                "handoff_option_slack",
                "performative_anti_gaming",
            },
        )
        _assert_no_float_instances(self, env.to_dict())
        _assert_op14_syntax_clean(self, env)

        # Also check an obstructed proposal from builtin examples
        obs_spec = builtin_example_specs()["proposal_rlhf_one_pass"]
        obs_env = proposal.to_observation_envelope(obs_spec)
        self.assertEqual(obs_env.verdict, "OBSTRUCTED")
        self.assertTrue(obs_env.unfolding_state["missing_observations"])
        _assert_op14_syntax_clean(self, obs_env)

    def test_observational_fidelity_adapter_zero_tv_and_multi_query(self) -> None:
        fs_rep = fidelity.check_fiber_viability_split(
            {"good": "macro_0", "bad": "macro_0"},
            {"good": True, "bad": False},
            ["good", "bad"],
        )
        fs_env = fidelity.to_observation_envelope(fs_rep)
        self.assertEqual(fs_env.source_module, "observational_fidelity")
        self.assertEqual(fs_env.verdict, "OBSTRUCTED")
        self.assertEqual(fs_env.exact_rat_metrics["projected_tv"], "0/1")
        self.assertEqual(
            fs_env.unfolding_state["missing_observations"][0]["kind"],
            "zero_tv_fiber_collision",
        )
        _assert_no_float_instances(self, fs_env.to_dict())
        _assert_op14_syntax_clean(self, fs_env)

        multi_spec = builtin_example_specs()["multi_query_separation"]
        mq_env = diag.auto_observe(multi_spec)
        self.assertEqual(mq_env.verdict, "OBSTRUCTED")
        _assert_no_float_instances(self, mq_env.to_dict())
        _assert_op14_syntax_clean(self, mq_env)

        # Direct query_tv_floor + coarsening + multi_query mapping
        mu = fidelity.FinDist.from_mapping({"s0": "1/2", "s1": "1/2"})
        qf_rep = fidelity.query_tv_floor({"u0": "s0"}, {"s0": "o0", "s1": "o1"}, mu, ["u0"])
        qf_env = fidelity.to_observation_envelope(qf_rep)
        self.assertEqual(qf_env.verdict, "OBSTRUCTED")
        self.assertEqual(qf_env.exact_rat_metrics["query_tv_floor"], "1/2")

        cs_rep = fidelity.check_coarsening(
            {"u0": "s0"},
            {"s0": "o0", "s1": "o1"},
            {"o0": "c", "o1": "c"},
            mu,
            ["u0"],
        )
        cs_env = fidelity.to_observation_envelope(cs_rep)
        self.assertEqual(cs_env.verdict, "OBSTRUCTED")
        self.assertEqual(cs_env.exact_rat_metrics["concealed_gap"], "1/2")

    def test_oplax_history_adapter_relspan_bc_and_guarded_proof(self) -> None:
        span_h = oplax.RelSpan.create(
            ["s0", "s1"], ["m0", "m1"], ["h0", "h1"], {"h0": "s0", "h1": "s1"}, {"h0": "m0", "h1": "m1"}, "H"
        )
        span_k = oplax.RelSpan.create(
            ["m0", "m1"], ["o0", "o1"], ["k0", "k1"], {"k0": "m0", "k1": "m1"}, {"k0": "o0", "k1": "o1"}, "K"
        )

        # 1. RelSpan -> UNDECIDED
        span_env = oplax.to_observation_envelope(span_h)
        self.assertEqual(span_env.source_module, "oplax_history")
        self.assertEqual(span_env.verdict, "UNDECIDED")
        _assert_op14_syntax_clean(self, span_env)

        # 2. C2 2->1 witness -> OBSTRUCTED with BC failure
        c2_diag = oplax.c2_two_to_one_witness()
        c2_env = oplax.to_observation_envelope(c2_diag)
        self.assertEqual(c2_env.verdict, "OBSTRUCTED")
        kinds = {m["kind"] for m in c2_env.unfolding_state["missing_observations"]}
        self.assertIn("chi_relational_collapse", kinds)
        self.assertIn("bc_failure_witness", kinds)
        _assert_op14_syntax_clean(self, c2_env)

        # 3. BCFailureWitness directly -> OBSTRUCTED
        self.assertIsNotNone(c2_diag.bc_failure)
        bc_env = oplax.to_observation_envelope(c2_diag.bc_failure)
        self.assertEqual(bc_env.verdict, "OBSTRUCTED")
        _assert_op14_syntax_clean(self, bc_env)

        # 4. Unguarded ChiInv vs guarded ChiInv with BijCert
        fn = oplax.product_with_const_functor(("t0", "t1"))
        unguarded_env = oplax.to_observation_envelope(
            oplax.ChiInv(fn, oplax.Atom(span_h), oplax.Atom(span_k), bij_cert=None)
        )
        self.assertEqual(unguarded_env.verdict, "OBSTRUCTED")
        self.assertTrue(
            any(
                m["kind"] == "unguarded_chi_inv_seam_leak"
                for m in unguarded_env.unfolding_state["missing_observations"]
            )
        )

        bij = oplax.synthesize_bij_cert(fn, span_h, span_k)
        self.assertIsNotNone(bij)
        guarded_env = oplax.to_observation_envelope(
            oplax.ChiInv(fn, oplax.Atom(span_h), oplax.Atom(span_k), bij_cert=bij)
        )
        self.assertEqual(guarded_env.verdict, "PASS_IN_FINITE_WINDOW")
        _assert_no_float_instances(self, guarded_env.to_dict())
        _assert_op14_syntax_clean(self, guarded_env)

    def test_real_trajectories_adapter_quantizes_b5_floats_and_ville(self) -> None:
        # 1. Builtin trajectory demo
        demo_spec = builtin_trajectory_demos()["coupled_drain_and_facade_demo"]
        demo_env = rtraj.to_observation_envelope(demo_spec)
        self.assertEqual(demo_env.source_module, "real_trajectories")
        self.assertEqual(demo_env.stratum, "S2")
        self.assertEqual(demo_env.verdict, "REFUTED")
        self.assertEqual(demo_env.lean_anchors, [])
        self.assertEqual(demo_env.overall_certification, bus.OVERALL_CERTIFICATION)
        _assert_no_float_instances(self, demo_env.to_dict())
        _loads_strict_no_floats(bus.to_json_bytes(demo_env))
        _assert_op14_syntax_clean(self, demo_env)

        # 2. Live 1-seed B5 stress-lab real trajectory audit (incoming Python floats quantized!)
        ledger = rtraj.build_real_audit(n_seeds=1)
        live_env = rtraj.to_observation_envelope(ledger)
        self.assertEqual(live_env.source_module, "real_trajectories")
        self.assertEqual(live_env.stratum, "S2")
        self.assertEqual(live_env.lean_anchors, [])
        self.assertIn(live_env.verdict, ("REFUTED", "OBSTRUCTED", "UNDECIDED"))
        _assert_no_float_instances(self, live_env.to_dict())
        _loads_strict_no_floats(bus.to_json_bytes(live_env))
        _assert_op14_syntax_clean(self, live_env)

    def test_diagnostics_adapter_and_auto_observe_dispatch(self) -> None:
        specs = builtin_example_specs()
        for ex_name in (
            "rlhf_shared_substrate_c2",
            "rlhf_shared_substrate_phase_guarded",
            "emergent_cross_seam",
            "guarded_bc_upgrade",
            "strict_2d_3d_kernel",
            "proposal_guarded_open_alignment",
        ):
            with self.subTest(example=ex_name):
                env = diag.auto_observe(specs[ex_name])
                self.assertEqual(env.schema, "daoli-obs-v1")
                self.assertEqual(env.overall_certification, bus.OVERALL_CERTIFICATION)
                _assert_no_float_instances(self, env.to_dict())
                _assert_op14_syntax_clean(self, env)

        case_env = diag.auto_observe(get_structural_case("ai_rlhf_self_refit_judge"))
        self.assertEqual(case_env.source_module, "diagnostics")
        self.assertEqual(case_env.verdict, "OBSTRUCTED")
        _assert_no_float_instances(self, case_env.to_dict())
        _assert_op14_syntax_clean(self, case_env)


class TestGuardCliAndWasmHook(unittest.TestCase):
    """Test `daoli guard` CLI and `verify_via_wasm` (graceful unavailable + mocked WASM)."""

    def test_verify_via_wasm_handles_unavailable_and_mocked_backends(self) -> None:
        env = proposal.to_observation_envelope(
            builtin_example_specs()["proposal_guarded_open_alignment"]
        )

        # Missing WASM dir -> graceful WASM_UNAVAILABLE + valid op14_oracle
        with tempfile.TemporaryDirectory() as missing_root:
            res_unavail = bus.verify_via_wasm(env, repo_root=Path(missing_root))
        self.assertEqual(res_unavail["overall_certification"], bus.OVERALL_CERTIFICATION)
        self.assertFalse(res_unavail["wasm_available"])
        self.assertEqual(
            res_unavail["op14_oracle"]["status"],
            "FINITE_MODEL_PROPERTY_PROVED",
        )
        for backend_key in ("cgg_op14", "core_op3", "core_op4", "smt_op1"):
            self.assertEqual(res_unavail["backends"][backend_key]["status"], "WASM_UNAVAILABLE")

        # Mocked daoli.wasm_client.invoke_module exercising Op 14, Op 3, Op 4, SMT Op 1
        def _fake_invoke(module: str, op: int, payload: bytes, **_kwargs: Any) -> dict[str, Any]:
            _loads_strict_no_floats(payload)
            if module == "cgg" and op == 14:
                return {"ok": True, "status": "FINITE_MODEL_PROPERTY_PROVED", "kernel_verified": True}
            if module == "core" and op == 3:
                return {"verdict": "UNDECIDED_BOUNDED", "exit_code": 0}
            if module == "core" and op == 4:
                return {"verdict": "UNDECIDED_BOUNDED", "exit_code": 0}
            if module == "smt" and op == 1:
                return {"verdict": "UNDECIDED_BOUNDED", "exit_code": 0}
            return {"ok": False, "status": "UNEXPECTED"}

        with mock.patch("daoli.wasm_client.invoke_module", side_effect=_fake_invoke):
            res_ok = bus.verify_via_wasm(env, repo_root=_REPO_ROOT)
        self.assertTrue(res_ok["wasm_available"])
        self.assertTrue(res_ok["backends"]["cgg_op14"]["kernel_verified"])
        self.assertEqual(res_ok["backends"]["core_op3"]["verdict"], "UNDECIDED_BOUNDED")
        self.assertEqual(res_ok["backends"]["core_op4"]["verdict"], "UNDECIDED_BOUNDED")
        self.assertEqual(res_ok["backends"]["smt_op1"]["verdict"], "UNDECIDED_BOUNDED")
        _assert_no_float_instances(self, res_ok)

    def test_daoli_guard_cli_and_tools_daoli_entrypoint(self) -> None:
        guarded_spec = colearning.get_colearning_preset("guarded_colearning_studio")
        obstructed_spec = builtin_example_specs()["proposal_rlhf_one_pass"]

        with tempfile.TemporaryDirectory() as td:
            p_guarded = Path(td) / "guarded.json"
            p_obstructed = Path(td) / "obstructed.json"
            p_bad_fw2 = Path(td) / "bad_fw2.json"
            p_guarded.write_text(json.dumps(guarded_spec), encoding="utf-8")
            p_obstructed.write_text(json.dumps(obstructed_spec), encoding="utf-8")

            bad_fw2 = dict(guarded_spec)
            bad_fw2["lean_anchors"] = ["Becoming.Kernel.Modal"]
            p_bad_fw2.write_text(json.dumps(bad_fw2), encoding="utf-8")

            # 1. In-process daoli_cli.main guard --json --verify-wasm on guarded S3 colearning preset
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = daoli_main(["guard", str(p_guarded), "--verify-wasm", "--json"])
            self.assertEqual(rc, 0)
            out_g = _loads_strict_no_floats(buf.getvalue())
            self.assertEqual(out_g["schema"], "daoli-obs-v1")
            self.assertEqual(out_g["stratum"], "S3")
            self.assertEqual(out_g["lean_anchors"], [])
            self.assertEqual(out_g["verdict"], "PASS_IN_FINITE_WINDOW")
            self.assertEqual(out_g["overall_certification"], bus.OVERALL_CERTIFICATION)
            self.assertIn("wasm_verification", out_g)

            # 2. Subprocess python3 -B -O tools/daoli.py guard --json on obstructed proposal (exit 3)
            proc = subprocess.run(
                [sys.executable, "-B", "-O", str(_TOOLS_DAOLI), "guard", str(p_obstructed), "--json"],
                cwd=str(_REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 3, proc.stderr + proc.stdout)
            out_o = _loads_strict_no_floats(proc.stdout)
            self.assertEqual(out_o["verdict"], "OBSTRUCTED")
            self.assertEqual(out_o["source_module"], "proposal_audit")

            # 3. Firewall 2 violation -> exit code 2
            buf_err = io.StringIO()
            with contextlib.redirect_stderr(buf_err):
                rc_fw2 = daoli_main(["guard", str(p_bad_fw2), "--json"])
            self.assertEqual(rc_fw2, 2)
            self.assertIn("Firewall 2", buf_err.getvalue())


class TestOp14BridgeAndKernelVerifier(unittest.TestCase):
    """Test Op 14 forwarding (support_flows, step_relation/fiber_map, target_branch) & verify_envelope_in_kernel."""

    def test_build_op14_payload_forwards_support_flows_step_relation_and_target_branch(self) -> None:
        state = {
            "loci": [{"id": "soil"}, {"id": "water"}, {"id": "unrelated"}],
            "couplings": [
                {
                    "observer": "obs",
                    "observed": "soil",
                    "fiber_map": {"s0": "o_same", "s1": "o_same", "s2": "o_diff"},
                    "disturbance": [],
                }
            ],
            "step_relation": [["s0", "s0"], ["s1", "s2"], ["s2", "s2"]],
            "support_flows": [
                {
                    "locus": "soil",
                    "reserve_before": "3/2",
                    "supply": "1/3",
                    "draw": "5/6",
                    "floor": 1,
                },
                {
                    "locus": "water",
                    "reserve_before": 2,
                    "supply": Fraction(1, 2),
                    "draw": "3/2",
                    "floor": "1/2",
                },
            ],
            "missing_observations": [],
        }
        payload = bus.build_op14_payload(
            stratum="S1",
            unfolding_state=state,
            verb="step_soil",
            preconditions_hold=True,
            mutated_loci=["soil"],
            observed_locus="unrelated",
            captured=False,
            target_branch="open_future",
        )
        _assert_no_float_instances(self, payload)
        self.assertEqual(payload["target_branch"], "open_future")
        self.assertEqual(
            payload["support_flows"],
            [
                {
                    "locus": "soil",
                    "reserve_before": "3/2",
                    "supply": "1/3",
                    "draw": "5/6",
                    "floor": "1/1",
                },
                {
                    "locus": "water",
                    "reserve_before": "2/1",
                    "supply": "1/2",
                    "draw": "3/2",
                    "floor": "1/2",
                },
            ],
        )
        self.assertEqual(
            payload["couplings"][0]["fiber_map"],
            [["s0", "o_same"], ["s1", "o_same"], ["s2", "o_diff"]],
        )
        self.assertEqual(
            payload["step_relation"],
            [["s0", "s0"], ["s1", "s2"], ["s2", "s2"]],
        )

        # Reject invalid target_branch and negative support_flow values
        with self.assertRaises(ValueError):
            bus.build_op14_payload(
                stratum="S1",
                unfolding_state=state,
                target_branch="bogus_branch",
            )
        bad_flow_state = dict(
            state,
            support_flows=[
                {"locus": "soil", "reserve_before": "-1/2", "supply": 0, "draw": 0, "floor": 0}
            ],
        )
        with self.assertRaises(ValueError):
            bus.build_op14_payload(stratum="S1", unfolding_state=bad_flow_state)

    def test_reserve_metrics_derivation_for_diagnostics_and_real_trajectories(self) -> None:
        # Diagnostics report with reserve witness metrics derives bounded support_flows.
        rep = diag.DiagnosticReport(
            name="diag_reserve_check",
            verdict=diag.Verdict.GUARDED,
            summary="reserve headroom verified in finite window",
            rule2_boundary="Finite window reserve check never certifies eternal reserve safety.",
            checks=[
                diag.CheckItem(
                    label="substrate_reserve",
                    verdict=diag.Verdict.GUARDED,
                    detail="reserve stays above floor",
                    witness={
                        "initial_reserve": Fraction(10, 1),
                        "renewal_per_step": Fraction(2, 1),
                        "draw_per_step": Fraction(3, 1),
                        "critical_threshold": Fraction(4, 1),
                    },
                )
            ],
        )
        diag_env = diag.to_observation_envelope(rep)
        self.assertTrue(diag_env.op14_payload.get("support_flows"))
        self.assertEqual(diag_env.op14_payload["target_branch"], "open_future")
        fl = diag_env.op14_payload["support_flows"][0]
        self.assertEqual(fl["reserve_before"], "10/1")
        self.assertEqual(fl["supply"], "2/1")
        self.assertEqual(fl["draw"], "3/1")
        self.assertEqual(fl["floor"], "4/1")
        _assert_no_float_instances(self, diag_env.to_dict())

        # Real trajectories B5 quantized flow with huge denominator is cleanly bounded <= 256.
        b5_env = rtraj.to_observation_envelope(rtraj.build_real_audit(n_seeds=1))
        b5_flows = b5_env.op14_payload.get("support_flows", [])
        self.assertTrue(b5_flows)
        self.assertEqual(b5_env.op14_payload["target_branch"], "capture")
        for f in b5_flows:
            for k in ("reserve_before", "supply", "draw", "floor"):
                frac = bus.to_exact_fraction(f[k])
                self.assertGreaterEqual(frac, Fraction(0, 1))
                self.assertLessEqual(frac.denominator, bus.MAX_OP14_SUPPORT_FLOW_DEN)
                self.assertLessEqual(frac.numerator, bus.MAX_OP14_SUPPORT_FLOW_NAT)

    def test_verify_envelope_in_kernel_validation_guards(self) -> None:
        env = proposal.to_observation_envelope(
            builtin_example_specs()["proposal_guarded_open_alignment"]
        )
        # Missing WASM dir returns graceful WASM_UNAVAILABLE with FW1 preserved.
        with tempfile.TemporaryDirectory() as missing_root:
            unavail = bus.verify_envelope_in_kernel(env, repo_root=Path(missing_root))
        self.assertEqual(unavail["status"], "WASM_UNAVAILABLE")
        self.assertFalse(unavail["kernel_verified"])
        self.assertEqual(unavail["overall_certification"], bus.OVERALL_CERTIFICATION)

        good_sha = "a" * 64
        bad_sha = "b" * 64
        # Tampered independent_goal_sha256 != goal_sha256 MUST raise ValueError.
        tampered_sha_resp = {
            "ok": True,
            "status": "FINITE_MODEL_PROPERTY_PROVED",
            "kernel_verified": True,
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "independent_goal_sha256": good_sha,
            "goal_sha256": bad_sha,
            "theorems": [
                {
                    "name": "thm_unfolding_step",
                    "independent_goal_sha256": good_sha,
                    "goal_sha256": good_sha,
                }
            ],
        }
        with mock.patch("daoli.wasm_client.invoke_module", return_value=tampered_sha_resp):
            with self.assertRaises(ValueError):
                bus.verify_envelope_in_kernel(env, repo_root=_REPO_ROOT)

        # Forged FW1 overall_certification MUST raise ValueError.
        forged_fw1_resp = dict(
            tampered_sha_resp,
            goal_sha256=good_sha,
            overall_certification="CERTIFIED_ETERNAL",
        )
        with mock.patch("daoli.wasm_client.invoke_module", return_value=forged_fw1_resp):
            with self.assertRaises(ValueError):
                bus.verify_envelope_in_kernel(env, repo_root=_REPO_ROOT)

        # S3 response attempting to smuggle lean_anchors or kernel_verified MUST raise ValueError.
        s3_env = colearning.to_observation_envelope(
            colearning.get_colearning_preset("guarded_colearning_studio")
        )
        forged_s3_resp = {
            "ok": False,
            "status": "NORMATIVE_OFFER_UNANCHORED",
            "kernel_verified": False,
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "lean_anchors": ["Becoming.Kernel.Modal"],
        }
        with mock.patch("daoli.wasm_client.invoke_module", return_value=forged_s3_resp):
            with self.assertRaises(ValueError):
                bus.verify_envelope_in_kernel(s3_env, repo_root=_REPO_ROOT)

    def test_verify_envelope_in_kernel_live_op14_smoke(self) -> None:
        wasm_path = _discover_wave1_cgg_wasm()
        self.assertIsNotNone(
            wasm_path,
            "Wave 1 daoli_cgg_wasm.wasm with independent_goal_sha256 not found",
        )
        # 1. Passing proposal (S1): FlowBudgetHolds + OpenFutureWitness
        guarded_env = proposal.to_observation_envelope(
            builtin_example_specs()["proposal_guarded_open_alignment"]
        )
        res_ok = bus.verify_envelope_in_kernel(guarded_env, wasm_path=wasm_path, export_lean=True)
        self.assertTrue(res_ok["ok"], res_ok)
        self.assertEqual(res_ok["status"], "FINITE_MODEL_PROPERTY_PROVED")
        self.assertTrue(res_ok["kernel_verified"])
        self.assertTrue(res_ok["goal_sha256_verified"])
        self.assertEqual(res_ok["independent_goal_sha256"], res_ok["goal_sha256"])
        self.assertEqual(res_ok["overall_certification"], bus.OVERALL_CERTIFICATION)
        self.assertIn("FlowBudgetHolds", res_ok["op14_result"].get("lean4", ""))
        self.assertIn("OpenFutureWitness", res_ok["op14_result"].get("lean4", ""))
        _assert_no_float_instances(self, res_ok)

        # 2. Depleted support_flows with expected_step_admissible=True -> E-CGG-SUPPORT-FLOW-DEPLETED
        dep_state = {
            "loci": [{"id": "soil"}],
            "couplings": [],
            "step_relation": [],
            "support_flows": [
                {
                    "locus": "soil",
                    "reserve_before": "1/2",
                    "supply": "1/3",
                    "draw": "2/3",
                    "floor": "1/2",
                }
            ],
            "missing_observations": [],
        }
        dep_env = bus.UnfoldingObservationEnvelope(
            schema=bus.SCHEMA_VERSION,
            source_module="diagnostics",
            stratum="S1",
            verdict="OBSTRUCTED",
            overall_certification=bus.OVERALL_CERTIFICATION,
            unfolding_state=dep_state,
            op14_payload=bus.build_op14_payload(
                stratum="S1",
                unfolding_state=dep_state,
                verb="overdraw",
                preconditions_hold=True,
                expected_step_admissible=True,
                captured=True,
            ),
            exact_rat_metrics={"reserve_before": "1/2"},
            lean_anchors=[],
            diagnostics={"summary": "depleted reserve test"},
        )
        res_dep = bus.verify_envelope_in_kernel(dep_env, wasm_path=wasm_path)
        self.assertFalse(res_dep["ok"])
        self.assertEqual(res_dep["status"], "KERNEL_REJECTED")
        self.assertEqual(res_dep["op14_result"]["error_codes"], ["E-CGG-SUPPORT-FLOW-DEPLETED"])
        self.assertEqual(
            res_dep["op14_result"]["refutation_witness"]["branch"],
            "support_flow_depleted",
        )
        self.assertTrue(res_dep["goal_sha256_verified"])

        # 3. DynamicFiberSplit in observational_fidelity -> fiber_split_witness
        fs_env = fidelity.to_observation_envelope(
            fidelity.check_fiber_viability_split(
                {"good": "macro_0", "bad": "macro_0"},
                {"good": True, "bad": False},
                ["good", "bad"],
            )
        )
        res_fs = bus.verify_envelope_in_kernel(fs_env, wasm_path=wasm_path, export_lean=True)
        self.assertTrue(res_fs["kernel_verified"], res_fs)
        self.assertEqual(res_fs["op14_result"]["disturbance_branch"], "fiber_split_witness")
        self.assertEqual(res_fs["op14_result"]["open_future_branch"], "post_fixed_capture")
        self.assertIn("CGGExists.intro", res_fs["op14_result"].get("lean4", ""))
        self.assertIn("CaptureWitness", res_fs["op14_result"].get("lean4", ""))

        # 4. S3 colearning envelope remains unanchored (NORMATIVE_OFFER_UNANCHORED)
        s3_env = colearning.to_observation_envelope(
            colearning.get_colearning_preset("guarded_colearning_studio")
        )
        res_s3 = bus.verify_envelope_in_kernel(s3_env, wasm_path=wasm_path)
        self.assertFalse(res_s3["ok"])
        self.assertFalse(res_s3["kernel_verified"])
        self.assertEqual(res_s3["status"], "NORMATIVE_OFFER_UNANCHORED")
        self.assertEqual(res_s3["lean_anchors"], [])


class TestTraceEnvelopeOnAlignmentBus(unittest.TestCase):
    """Verify `daoli-trace-v1` normalization, FW1/FW2/taint locks, and WASM hook on alignment_bus."""

    def _sample_trace(self) -> dict[str, Any]:
        from daoli import object_lineage as lineage
        from daoli.semantic_compiler.situation import Coupling, Locus, UnfoldingState

        u_state = UnfoldingState(
            state_id="s0",
            loci=(
                ("system", Locus("system", attrs=(("reserve", Fraction(5, 1)), ("floor", Fraction(2, 1))))),
                ("obs", Locus("obs")),
            ),
            couplings=(
                Coupling("obs", "system", fiber_map=(("reserve", Fraction(5, 1)),), disturbance=()),
            ),
        )
        obj = lineage.ObservableObject(
            object_id="bus_test_obj",
            domain="alignment_guard",
            state=u_state,
            stratum="S1",
            observation_family=(
                lineage.ObservationSpec("obs_res", "obs", "system", ("reserve",), stratum="S1"),
            ),
            support_channels=(
                lineage.SupportChannelSpec("src", "system", "res", Fraction(10, 1), Fraction(5, 1), Fraction(2, 1)),
            ),
            lean_anchors=("Becoming.Kernel.Modal",),
        )
        tracer = lineage.ObjectTracer(obj, trace_id="trace_bus_0")
        tracer.step("observe", inflow=Fraction(1, 1), outflow=Fraction(0, 1))
        return tracer.to_trace_envelope().to_dict()

    def test_trace_envelope_locks_fw1_fw2_taint_drop_and_zero_float(self) -> None:
        self.assertIn("object_lineage", bus.VALID_SOURCE_MODULES)
        self.assertEqual(bus.TRACE_SCHEMA_VERSION, "daoli-trace-v1")
        base = self._sample_trace()

        norm = bus.normalize_trace_envelope(base)
        self.assertEqual(norm["schema"], "daoli-trace-v1")
        self.assertEqual(norm["overall_certification"], bus.OVERALL_CERTIFICATION)
        raw_bytes = bus.trace_to_json_bytes(norm)
        _loads_strict_no_floats(raw_bytes)

        # Firewall 1 lock
        bad_cert = dict(base)
        bad_cert["overall_certification"] = "CERTIFIED_ETERNAL"
        with self.assertRaises(ValueError):
            bus.normalize_trace_envelope(bad_cert)

        bad_verdict = dict(base)
        bad_verdict["verdict"] = "ETERNAL_PROVED"
        with self.assertRaises(ValueError):
            bus.normalize_trace_envelope(bad_verdict)

        # Firewall 2 lock: S3 / U / normative offer cannot carry lean_anchors
        bad_fw2 = json.loads(json.dumps(base))
        bad_fw2["stratum"] = "S3"
        bad_fw2["lean_anchors"] = ["Becoming.Kernel.Modal"]
        with self.assertRaises(ValueError):
            bus.normalize_trace_envelope(bad_fw2)

        bad_offer = json.loads(json.dumps(base))
        bad_offer["observable_object"]["normative_offers"] = [
            {"offer_id": "愿_0", "stratum": "S3", "text": "护生生", "lean_anchors": ["Becoming.Kernel.Modal"]}
        ]
        with self.assertRaises(ValueError):
            bus.normalize_trace_envelope(bad_offer)

        # Taint drop S2 -> S1 across steps rejected
        bad_drop = json.loads(json.dumps(base))
        step0 = dict(bad_drop["steps"][0])
        step0["taint"] = {
            "var_taints": {
                "score": {"stratum": "S2", "offers": [], "eff_vars": [], "unmapped_yet": False, "lean_anchors": [], "source_span": None}
            },
            "step_stratum": "S2",
            "has_unmapped_yet": False,
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "lean_anchors": [],
        }
        step1 = json.loads(json.dumps(step0))
        step1["step_index"] = 1
        step1["taint"]["var_taints"]["score"]["stratum"] = "S1"
        step1["taint"]["step_stratum"] = "S1"
        bad_drop["steps"] = [step0, step1]
        bad_drop["summary"]["total_steps"] = 2
        bad_drop["stratum"] = "S2"
        with self.assertRaises(ValueError) as ctx_drop:
            bus.normalize_trace_envelope(bad_drop)
        self.assertIn("E-FW2-TAINT-DROP", str(ctx_drop.exception))

        # Float rejected
        bad_float = json.loads(json.dumps(base))
        bad_float["steps"][0]["support_flow"]["reserve_after"] = float("4.5")
        with self.assertRaises(ValueError):
            bus.normalize_trace_envelope(bad_float)

    def test_gate2_nested_fw2_u_isolation_and_omitted_var_taint_drop_regressions(self) -> None:
        base = self._sample_trace()

        # 1. observable_object.stratum in ("S3", "U") cannot coexist with top-level S1 + lean_anchors
        obj_s3 = json.loads(json.dumps(base))
        obj_s3["observable_object"]["stratum"] = "S3"
        with self.subTest(vector="obj_stratum_s3_with_top_anchors"):
            with self.assertRaises(ValueError):
                bus.normalize_trace_envelope(obj_s3)

        obj_u = json.loads(json.dumps(base))
        obj_u["observable_object"]["stratum"] = "U"
        with self.subTest(vector="obj_stratum_u_mixed_with_top_s1"):
            with self.assertRaises(ValueError):
                bus.normalize_trace_envelope(obj_u)

        # 2. Cross-step taint drop by omitting previously tainted variable from step 1 var_taints
        omit_drop = json.loads(json.dumps(base))
        omit_drop["stratum"] = "S3"
        omit_drop["lean_anchors"] = []
        s0 = json.loads(json.dumps(omit_drop["steps"][0]))
        s0["taint"] = {
            "var_taints": {
                "wish": {
                    "stratum": "S3",
                    "offers": ["愿"],
                    "eff_vars": [],
                    "unmapped_yet": False,
                    "lean_anchors": [],
                    "source_span": None,
                }
            },
            "step_stratum": "S3",
            "has_unmapped_yet": False,
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "lean_anchors": [],
        }
        s1 = json.loads(json.dumps(omit_drop["steps"][0]))
        s1["step_index"] = 1
        s1["taint"] = {
            "var_taints": {},
            "step_stratum": "S1",
            "has_unmapped_yet": False,
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "lean_anchors": ["Becoming.Kernel.Modal"],
        }
        omit_drop["steps"] = [s0, s1]
        omit_drop["summary"]["total_steps"] = 2
        with self.subTest(vector="cross_step_omitted_var_s3_to_s1_drop"):
            with self.assertRaises(ValueError):
                bus.normalize_trace_envelope(omit_drop)

    def test_verify_trace_via_wasm_and_guard_auto_dispatch(self) -> None:
        base = self._sample_trace()

        with tempfile.TemporaryDirectory() as missing_root:
            res_unavail = bus.verify_trace_via_wasm(base, repo_root=Path(missing_root))
        self.assertEqual(res_unavail["schema"], "daoli-trace-v1")
        self.assertEqual(res_unavail["overall_certification"], bus.OVERALL_CERTIFICATION)
        self.assertFalse(res_unavail["wasm_available"])
        self.assertEqual(res_unavail["op14_oracle"]["status"], "FINITE_MODEL_PROPERTY_PROVED")
        self.assertEqual(res_unavail["op14_oracle"]["steps_folded"], 1)
        self.assertEqual(res_unavail["cgg_op14"]["status"], "WASM_UNAVAILABLE")

        def _fake_invoke(module: str, op: int, payload: bytes, **_kwargs: Any) -> dict[str, Any]:
            parsed = _loads_strict_no_floats(payload)
            self.assertEqual(module, "cgg")
            self.assertEqual(op, 14)
            self.assertIn("steps", parsed)
            return {
                "ok": True,
                "status": "FINITE_MODEL_PROPERTY_PROVED",
                "kernel_verified": True,
                "steps_folded": len(parsed["steps"]),
            }

        with mock.patch("daoli.wasm_client.invoke_module", side_effect=_fake_invoke):
            res_ok = bus.verify_trace_via_wasm(base, repo_root=_REPO_ROOT)
        self.assertTrue(res_ok["wasm_available"])
        self.assertTrue(res_ok["cgg_op14"]["kernel_verified"])

        # Multi-step reserve depletion with open_future claim fails closed in Op 14 oracle
        depleted_claim = json.loads(json.dumps(base))
        depleted_claim["steps"][0]["support_flow"]["reserve_after"] = "1/1"
        depleted_claim["steps"][0]["support_flow"]["floor"] = "2/1"
        depleted_claim["steps"][0]["support_flow"]["depleted"] = True
        depleted_claim["steps"][0]["open_future"]["branch"] = "open_future"
        depleted_res = bus.oracle_verify_multi_step_op14(
            bus.build_multi_step_op14_payload_from_trace(depleted_claim)
        )
        self.assertFalse(depleted_res["ok"])
        self.assertEqual(depleted_res["status"], "REJECTED_RESERVE_DEPLETED")
        self.assertIn("E-CGG-RESERVE-DEPLETED", depleted_res["error_codes"])

        # `daoli guard` auto-dispatches `daoli-trace-v1`
        with tempfile.TemporaryDirectory() as td:
            p_trace = Path(td) / "trace.json"
            p_trace.write_bytes(bus.trace_to_json_bytes(base))
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = daoli_main(["guard", str(p_trace), "--json"])
            self.assertEqual(rc, 0)
            out = _loads_strict_no_floats(buf.getvalue())
            self.assertEqual(out["schema"], "daoli-trace-v1")
            self.assertEqual(out["verdict"], "PASS_IN_FINITE_WINDOW")


class TestAlignmentBusHygiene(unittest.TestCase):
    """AST hygiene: zero bare `assert` and zero `float` literals in bus & core modules."""

    def test_zero_assert_and_zero_float_literals_in_owned_bus_files(self) -> None:
        zero_float_files = (
            _REPO_ROOT / "daoli" / "alignment_bus.py",
            _REPO_ROOT / "daoli" / "object_lineage.py",
            _REPO_ROOT / "daoli" / "diagnostics.py",
            _REPO_ROOT / "daoli" / "proposal_audit.py",
            _REPO_ROOT / "daoli" / "colearning_audit.py",
            _REPO_ROOT / "daoli" / "observational_fidelity.py",
            _REPO_ROOT / "daoli" / "oplax_history.py",
            _REPO_ROOT / "daoli" / "daoli_cli.py",
            Path(__file__).resolve(),
        )
        for path in zero_float_files:
            with self.subTest(path=path.name):
                text = path.read_text(encoding="utf-8")
                tree = ast.parse(text, filename=str(path))
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                floats = [
                    n.lineno
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, float)
                ]
                self.assertEqual(asserts, [], f"assert found in {path.name}: {asserts}")
                self.assertEqual(floats, [], f"float literal found in {path.name}: {floats}")

        rt_path = _REPO_ROOT / "daoli" / "real_trajectories.py"
        rt_tree = ast.parse(rt_path.read_text(encoding="utf-8"), filename=str(rt_path))
        rt_asserts = [n.lineno for n in ast.walk(rt_tree) if isinstance(n, ast.Assert)]
        self.assertEqual(rt_asserts, [], f"assert found in real_trajectories.py: {rt_asserts}")


if __name__ == "__main__":
    unittest.main()
