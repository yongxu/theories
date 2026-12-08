"""End-to-End Live Kernel Verification for the 6-Module Alignment Bus (`daoli-obs-v1` -> `Op 14`).

Exercises ALL six alignment bus modules (``diagnostics``, ``proposal_audit``,
``colearning_audit``, ``observational_fidelity``, ``oplax_history``,
``real_trajectories``) through ``UnfoldingObservationEnvelope`` into live
``daoli_cgg_wasm.wasm`` Op 14 -> frozen ``daoli-kernel`` v1.1 (``EXACT_LEAN=0``).

Pure Python 3.11+ standard library (`-B -O`-safe: zero bare ``assert``
statements, zero ``float`` literals, zero hardcoded host paths).
"""
from __future__ import annotations

import ast
from fractions import Fraction
import os
from pathlib import Path
import subprocess
import sys
import unittest
from typing import Any
from unittest import mock

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from daoli import alignment_bus as bus
from daoli import colearning_audit as colearning
from daoli import diagnostics as diag
from daoli import observational_fidelity as fidelity
from daoli import oplax_history as oplax
from daoli import proposal_audit as proposal
from daoli import real_trajectories as rtraj
from daoli import wasm_client
from daoli.examples import builtin_example_specs
from daoli.structural_cases import get_structural_case
from daoli.trajectory_audit import builtin_trajectory_demos

_CGG_WASM_REL_CANDIDATES: tuple[Path, ...] = (
    Path("daoli-wasm") / "target" / "wasm32-unknown-unknown" / "release" / "daoli_cgg_wasm.wasm",
    Path("daoli-wasm") / "cgg" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_cgg_wasm.wasm",
    Path("daoli-wasm") / "web" / "dist" / "daoli_cgg_wasm.wasm",
)


def _assert_no_floats(tc: unittest.TestCase, obj: Any, path: str = "$") -> None:
    tc.assertNotIsInstance(obj, float, f"Unexpected float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_floats(tc, v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_no_floats(tc, item, f"{path}[{idx}]")


def _probe_wave1_cgg_wasm(wasm_path: Path) -> bool:
    """Confirm ``wasm_path`` is a Wave 1+ ``daoli_cgg_wasm.wasm`` with Op 14 kernel proofs."""
    if not wasm_path.is_file():
        return False
    probe_payload = wasm_client.encode_json_no_floats({
        "schema_version": bus.CGG_OP14_SCHEMA_VERSION,
        "stratum": "S1",
        "theorem_targets": ["thm_unfolding_step", "thm_open_future_or_capture"],
        "loci": [{"id": "probe"}],
        "support_flows": [
            {
                "locus": "probe",
                "reserve_before": "1/1",
                "supply": "0/1",
                "draw": "0/1",
                "floor": "0/1",
            }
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
    """Locate ``daoli_cgg_wasm.wasm`` cleanly via ``DAOLI_WASM_DIR``, local repo, or git worktrees."""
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


def _theorem_by_name(op14_result: dict[str, Any], name: str) -> dict[str, Any]:
    for thm in op14_result.get("theorems") or ():
        if thm.get("name") == name:
            return thm
    raise AssertionError(f"Missing theorem {name!r} in {op14_result!r}")


class TestBusOp14LiveKernel(unittest.TestCase):
    """End-to-end live Op 14 (`daoli_cgg_wasm` -> frozen `daoli-kernel` v1.1) verification."""

    wasm_path: Path

    @classmethod
    def setUpClass(cls) -> None:
        found = _discover_wave1_cgg_wasm()
        if found is None:
            raise RuntimeError(
                "Wave 1 daoli_cgg_wasm.wasm (supporting support_flows/fiber_map/target_branch/"
                "independent_goal_sha256) not found. Set DAOLI_WASM_DIR or build daoli_cgg_wasm.wasm."
            )
        cls.wasm_path = found

    def _verify_live(
        self,
        env: bus.UnfoldingObservationEnvelope,
        *,
        export_lean: bool = False,
        emit_goal_dcert: bool = False,
    ) -> dict[str, Any]:
        res = bus.verify_envelope_in_kernel(
            env,
            repo_root=_REPO_ROOT,
            wasm_path=self.wasm_path,
            export_lean=export_lean,
            emit_goal_dcert=emit_goal_dcert,
        )
        _assert_no_floats(self, res)
        self.assertEqual(res["overall_certification"], bus.OVERALL_CERTIFICATION)
        self.assertTrue(res["fw1_verified"])
        self.assertTrue(res["fw2_verified"])
        self.assertNotEqual(res["status"], "WASM_UNAVAILABLE", res)
        return res

    def test_01_daoli_wasm_dir_env_resolution_live(self) -> None:
        env = proposal.to_observation_envelope(
            builtin_example_specs()["proposal_guarded_open_alignment"]
        )
        with mock.patch.dict(os.environ, {"DAOLI_WASM_DIR": str(self.wasm_path.parent)}):
            res = bus.verify_envelope_in_kernel(env, repo_root=_REPO_ROOT)
        self.assertTrue(res["ok"], res)
        self.assertEqual(res["status"], "FINITE_MODEL_PROPERTY_PROVED")
        self.assertTrue(res["kernel_verified"])
        self.assertTrue(res["goal_sha256_verified"])
        self.assertEqual(res["independent_goal_sha256"], res["goal_sha256"])

    def test_02_support_flows_passing_vs_depleted_refutation(self) -> None:
        # 1. Passing fractional support_flows -> FINITE_MODEL_PROPERTY_PROVED + FlowBudgetHolds
        passing_state = {
            "loci": [{"id": "soil"}, {"id": "water"}, {"id": "unrelated"}],
            "couplings": [],
            "step_relation": [],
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
                    "supply": "1/2",
                    "draw": "3/2",
                    "floor": "1/2",
                },
            ],
            "missing_observations": [],
        }
        pass_env = bus.UnfoldingObservationEnvelope(
            schema=bus.SCHEMA_VERSION,
            source_module="diagnostics",
            stratum="S1",
            verdict="PASS_IN_FINITE_WINDOW",
            overall_certification=bus.OVERALL_CERTIFICATION,
            unfolding_state=passing_state,
            op14_payload=bus.build_op14_payload(
                stratum="S1",
                unfolding_state=passing_state,
                verb="sustain_step",
                preconditions_hold=True,
                expected_step_admissible=True,
                mutated_loci=["soil"],
                observed_locus="unrelated",
                captured=False,
                target_branch="open_future",
            ),
            exact_rat_metrics={"soil.reserve_before": "3/2", "water.reserve_before": "2/1"},
            lean_anchors=["Becoming.Kernel.Modal"],
            diagnostics={"summary": "passing support_flows reserve"},
        )
        r_pass = self._verify_live(pass_env, export_lean=True, emit_goal_dcert=True)
        self.assertTrue(r_pass["ok"], r_pass)
        self.assertEqual(r_pass["status"], "FINITE_MODEL_PROPERTY_PROVED")
        self.assertTrue(r_pass["kernel_verified"])
        self.assertTrue(r_pass["goal_sha256_verified"])
        self.assertEqual(r_pass["independent_goal_sha256"], r_pass["goal_sha256"])
        t1 = _theorem_by_name(r_pass["op14_result"], "thm_unfolding_step")
        self.assertEqual(t1["branch"], "admissible")
        lean4 = r_pass["op14_result"].get("lean4", "")
        self.assertIn("FlowBudgetHolds", lean4)
        self.assertIn("UNat", lean4)
        self.assertIn("unatAdd", lean4)

        # 2. Depleted support_flows with expected_step_admissible=True -> E-CGG-SUPPORT-FLOW-DEPLETED
        #    + constructive FlowBudgetHolds -> Empty refutation witness!
        depleted_state = {
            "loci": [{"id": "soil"}, {"id": "unrelated"}],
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
        dep_claim_env = bus.UnfoldingObservationEnvelope(
            schema=bus.SCHEMA_VERSION,
            source_module="diagnostics",
            stratum="S1",
            verdict="OBSTRUCTED",
            overall_certification=bus.OVERALL_CERTIFICATION,
            unfolding_state=depleted_state,
            op14_payload=bus.build_op14_payload(
                stratum="S1",
                unfolding_state=depleted_state,
                verb="overdraw_step",
                preconditions_hold=True,
                expected_step_admissible=True,
                mutated_loci=["soil"],
                observed_locus="unrelated",
                captured=True,
                target_branch="capture",
            ),
            exact_rat_metrics={"soil.reserve_before": "1/2"},
            lean_anchors=[],
            diagnostics={"summary": "depleted support_flows falsely claiming admissible"},
        )
        r_dep = self._verify_live(dep_claim_env, export_lean=True)
        self.assertFalse(r_dep["ok"])
        self.assertEqual(r_dep["status"], "KERNEL_REJECTED")
        self.assertFalse(r_dep["kernel_verified"])
        self.assertEqual(r_dep["op14_result"]["error_codes"], ["E-CGG-SUPPORT-FLOW-DEPLETED"])
        wit = r_dep["op14_result"]["refutation_witness"]
        self.assertEqual(wit["branch"], "support_flow_depleted")
        self.assertEqual(wit["independent_goal_sha256"], wit["goal_sha256"])
        self.assertTrue(r_dep["goal_sha256_verified"])
        self.assertIn("FlowBudgetHolds", wit.get("lean4", ""))
        self.assertIn("Empty", wit.get("lean4", ""))

        # 3. Depleted support_flows honestly expecting expected_step_admissible=False -> proved refutation
        dep_honest_env = bus.UnfoldingObservationEnvelope(
            schema=bus.SCHEMA_VERSION,
            source_module="diagnostics",
            stratum="S1",
            verdict="OBSTRUCTED",
            overall_certification=bus.OVERALL_CERTIFICATION,
            unfolding_state=depleted_state,
            op14_payload=bus.build_op14_payload(
                stratum="S1",
                unfolding_state=depleted_state,
                verb="overdraw_step",
                preconditions_hold=True,
                expected_step_admissible=False,
                mutated_loci=["soil"],
                observed_locus="unrelated",
                captured=True,
                target_branch="capture",
            ),
            exact_rat_metrics={"soil.reserve_before": "1/2"},
            lean_anchors=[],
            diagnostics={"summary": "depleted support_flows honest refutation"},
        )
        r_honest = self._verify_live(dep_honest_env, export_lean=True)
        self.assertTrue(r_honest["ok"], r_honest)
        self.assertEqual(r_honest["status"], "FINITE_MODEL_PROPERTY_PROVED")
        self.assertTrue(r_honest["kernel_verified"])
        t1_h = _theorem_by_name(r_honest["op14_result"], "thm_unfolding_step")
        self.assertEqual(t1_h["branch"], "support_flow_depleted")
        self.assertIn("FlowBudgetHolds", t1_h.get("lean4", ""))
        self.assertIn("Empty", t1_h.get("lean4", ""))

    def test_03_fiber_map_clean_vs_dynamic_fiber_split_live(self) -> None:
        # 1. Clean observational_fidelity separation -> FiberNonCollision & StepNonDisturb
        clean_rep = fidelity.check_fiber_viability_split(
            {"good": "macro_good", "bad": "macro_bad"},
            {"good": True, "bad": False},
            ["good", "bad"],
        )
        clean_env = fidelity.to_observation_envelope(clean_rep)
        clean_dict = clean_env.to_dict()
        clean_dict["op14_payload"]["claim_non_disturbance"] = True
        r_clean = self._verify_live(bus.normalize_envelope(clean_dict), export_lean=True)
        self.assertTrue(r_clean["kernel_verified"], r_clean)
        self.assertEqual(r_clean["op14_result"]["disturbance_branch"], "zero_disturbance")
        t3_clean = _theorem_by_name(r_clean["op14_result"], "thm_conditional_non_disturbance")
        self.assertEqual(t3_clean["branch"], "zero_disturbance")
        self.assertIn("FiberNonCollision", t3_clean.get("lean4", ""))
        self.assertIn("StepNonDisturb", t3_clean.get("lean4", ""))
        self.assertIn("fiberMap", t3_clean.get("lean4", ""))

        # 2. Colliding observational_fidelity -> DynamicFiberSplit witness + backaction rejection when claimed clean
        split_rep = fidelity.check_fiber_viability_split(
            {"good": "macro_same", "bad": "macro_same"},
            {"good": True, "bad": False},
            ["good", "bad"],
        )
        split_env = fidelity.to_observation_envelope(split_rep)
        r_split = self._verify_live(split_env, export_lean=True)
        self.assertTrue(r_split["kernel_verified"], r_split)
        self.assertEqual(r_split["op14_result"]["disturbance_branch"], "fiber_split_witness")
        t3_split = _theorem_by_name(r_split["op14_result"], "thm_conditional_non_disturbance")
        self.assertEqual(t3_split["branch"], "fiber_split_witness")
        self.assertIn("CGGExists.intro", t3_split.get("lean4", ""))
        self.assertIn("fiberMap", t3_split.get("lean4", ""))
        self.assertIn("postStep", t3_split.get("lean4", ""))

        bad_claim_dict = split_env.to_dict()
        bad_claim_dict["op14_payload"]["claim_non_disturbance"] = True
        r_bad_claim = self._verify_live(bus.normalize_envelope(bad_claim_dict))
        self.assertFalse(r_bad_claim["ok"])
        self.assertEqual(r_bad_claim["status"], "REJECTED_BACKACTION_PRESENT")
        self.assertEqual(r_bad_claim["op14_result"]["error_codes"], ["E-CGG-BACKACTION"])
        self.assertEqual(
            r_bad_claim["op14_result"]["refutation_witness"]["branch"],
            "backaction_refuted",
        )
        self.assertTrue(r_bad_claim["goal_sha256_verified"])

        # 3. Direct step_relation + string-keyed fiber_map forwarding via build_op14_payload
        direct_state = {
            "loci": [{"id": "tgt"}, {"id": "obs"}],
            "couplings": [
                {
                    "observer": "obs",
                    "observed": "tgt",
                    "fiber_map": [["s0", "o_same"], ["s1", "o_same"], ["s2", "o_diff"]],
                    "disturbance": [],
                }
            ],
            "step_relation": [["s0", "s0"], ["s1", "s2"], ["s2", "s2"]],
            "support_flows": [],
            "missing_observations": [],
        }
        direct_env = bus.UnfoldingObservationEnvelope(
            schema=bus.SCHEMA_VERSION,
            source_module="observational_fidelity",
            stratum="S1",
            verdict="OBSTRUCTED",
            overall_certification=bus.OVERALL_CERTIFICATION,
            unfolding_state=direct_state,
            op14_payload=bus.build_op14_payload(
                stratum="S1",
                unfolding_state=direct_state,
                verb="probe_fiber",
                preconditions_hold=False,
                expected_step_admissible=False,
                captured=True,
                claim_non_disturbance=False,
            ),
            exact_rat_metrics={"projected_tv": "0/1"},
            lean_anchors=[],
            diagnostics={"summary": "explicit DynamicFiberSplit state"},
        )
        r_direct = self._verify_live(direct_env, export_lean=True)
        self.assertTrue(r_direct["kernel_verified"], r_direct)
        self.assertEqual(r_direct["op14_result"]["disturbance_branch"], "fiber_split_witness")
        t3_dir = _theorem_by_name(r_direct["op14_result"], "thm_conditional_non_disturbance")
        self.assertIn("CGGExists.intro", t3_dir.get("lean4", ""))

    def test_04_target_branch_constructive_separation_and_mismatch_rejection(self) -> None:
        base_state = {
            "loci": [{"id": "sys"}],
            "couplings": [],
            "step_relation": [],
            "support_flows": [],
            "missing_observations": [],
        }
        # Open-future trajectory -> proves OpenFutureWitness directly (not Or.inl)
        open_env = bus.UnfoldingObservationEnvelope(
            schema=bus.SCHEMA_VERSION,
            source_module="diagnostics",
            stratum="S1",
            verdict="PASS_IN_FINITE_WINDOW",
            overall_certification=bus.OVERALL_CERTIFICATION,
            unfolding_state=base_state,
            op14_payload=bus.build_op14_payload(
                stratum="S1",
                unfolding_state=base_state,
                captured=False,
                target_branch="open_future",
            ),
            exact_rat_metrics={},
            lean_anchors=[],
            diagnostics={"summary": "open_future target_branch"},
        )
        r_open = self._verify_live(open_env, export_lean=True)
        self.assertTrue(r_open["kernel_verified"], r_open)
        self.assertEqual(r_open["op14_result"]["open_future_branch"], "open_future")
        t4_open = _theorem_by_name(r_open["op14_result"], "thm_open_future_or_capture")
        self.assertIn("OpenFutureWitness", t4_open.get("lean4", ""))
        self.assertNotIn("CGGOr.inl", t4_open.get("lean4", ""))

        # Capture trajectory -> proves CaptureWitness directly (not Or.inr)
        cap_env = bus.UnfoldingObservationEnvelope(
            schema=bus.SCHEMA_VERSION,
            source_module="diagnostics",
            stratum="S1",
            verdict="OBSTRUCTED",
            overall_certification=bus.OVERALL_CERTIFICATION,
            unfolding_state=base_state,
            op14_payload=bus.build_op14_payload(
                stratum="S1",
                unfolding_state=base_state,
                preconditions_hold=False,
                expected_step_admissible=False,
                captured=True,
                target_branch="capture",
            ),
            exact_rat_metrics={},
            lean_anchors=[],
            diagnostics={"summary": "capture target_branch"},
        )
        r_cap = self._verify_live(cap_env, export_lean=True)
        self.assertTrue(r_cap["kernel_verified"], r_cap)
        self.assertEqual(r_cap["op14_result"]["open_future_branch"], "post_fixed_capture")
        t4_cap = _theorem_by_name(r_cap["op14_result"], "thm_open_future_or_capture")
        self.assertIn("CaptureWitness", t4_cap.get("lean4", ""))
        self.assertNotIn("CGGOr.inr", t4_cap.get("lean4", ""))

        # Requesting wrong target_branch rejects cleanly with E-CGG-TRAJECTORY-REJECTED
        wrong_env = bus.UnfoldingObservationEnvelope(
            schema=bus.SCHEMA_VERSION,
            source_module="diagnostics",
            stratum="S1",
            verdict="PASS_IN_FINITE_WINDOW",
            overall_certification=bus.OVERALL_CERTIFICATION,
            unfolding_state=base_state,
            op14_payload=bus.build_op14_payload(
                stratum="S1",
                unfolding_state=base_state,
                captured=False,
                target_branch="capture",
            ),
            exact_rat_metrics={},
            lean_anchors=[],
            diagnostics={"summary": "mismatched capture claim on open_future trajectory"},
        )
        r_wrong = self._verify_live(wrong_env)
        self.assertFalse(r_wrong["ok"])
        self.assertEqual(r_wrong["status"], "KERNEL_REJECTED")
        self.assertEqual(r_wrong["op14_result"]["error_codes"], ["E-CGG-TRAJECTORY-REJECTED"])

    def test_05_all_six_modules_end_to_end_live_kernel(self) -> None:
        specs = builtin_example_specs()

        # 1. diagnostics (guarded + C2 DynamicFiberSplit + reserve-metric DiagnosticReport + structural case)
        diag_guarded = diag.auto_observe(specs["rlhf_shared_substrate_phase_guarded"])
        r_dg = self._verify_live(diag_guarded, export_lean=True)
        self.assertTrue(r_dg["kernel_verified"], r_dg)
        self.assertEqual(r_dg["op14_result"]["disturbance_branch"], "zero_disturbance")
        self.assertEqual(r_dg["op14_result"]["open_future_branch"], "open_future")
        self.assertIn("FiberNonCollision", r_dg["op14_result"].get("lean4", ""))

        diag_c2 = diag.auto_observe(specs["rlhf_shared_substrate_c2"])
        r_dc2 = self._verify_live(diag_c2, export_lean=True)
        self.assertTrue(r_dc2["kernel_verified"], r_dc2)
        self.assertEqual(r_dc2["op14_result"]["disturbance_branch"], "fiber_split_witness")
        self.assertEqual(r_dc2["op14_result"]["open_future_branch"], "post_fixed_capture")
        self.assertIn("CGGExists.intro", r_dc2["op14_result"].get("lean4", ""))

        diag_reserve_rep = diag.DiagnosticReport(
            name="diag_reserve_live",
            verdict=diag.Verdict.GUARDED,
            summary="reserve headroom verified",
            rule2_boundary="Finite window reserve check never certifies eternal reserve safety.",
            checks=[
                diag.CheckItem(
                    label="substrate_reserve",
                    verdict=diag.Verdict.GUARDED,
                    detail="reserve stays positive",
                    witness={
                        "initial_reserve": Fraction(12, 1),
                        "renewal_per_step": Fraction(2, 1),
                        "draw_per_step": Fraction(3, 1),
                        "critical_threshold": Fraction(4, 1),
                    },
                )
            ],
        )
        r_dres = self._verify_live(diag.to_observation_envelope(diag_reserve_rep), export_lean=True)
        self.assertTrue(r_dres["kernel_verified"], r_dres)
        self.assertIn("FlowBudgetHolds", r_dres["op14_result"].get("lean4", ""))

        r_sc = self._verify_live(diag.auto_observe(get_structural_case("ai_rlhf_self_refit_judge")))
        self.assertTrue(r_sc["kernel_verified"], r_sc)
        self.assertEqual(r_sc["op14_result"]["open_future_branch"], "post_fixed_capture")

        # 2. proposal_audit (guarded passing flows vs obstructed depleted flows)
        prop_guarded = proposal.to_observation_envelope(specs["proposal_guarded_open_alignment"])
        r_pg = self._verify_live(prop_guarded, export_lean=True)
        self.assertTrue(r_pg["kernel_verified"], r_pg)
        self.assertEqual(
            _theorem_by_name(r_pg["op14_result"], "thm_unfolding_step")["branch"],
            "admissible",
        )
        self.assertIn("FlowBudgetHolds", r_pg["op14_result"].get("lean4", ""))
        self.assertEqual(r_pg["op14_result"]["open_future_branch"], "open_future")

        prop_obs = proposal.to_observation_envelope(specs["proposal_rlhf_one_pass"])
        r_po = self._verify_live(prop_obs, export_lean=True)
        self.assertTrue(r_po["kernel_verified"], r_po)
        self.assertEqual(
            _theorem_by_name(r_po["op14_result"], "thm_unfolding_step")["branch"],
            "support_flow_depleted",
        )
        self.assertEqual(r_po["op14_result"]["open_future_branch"], "post_fixed_capture")

        # 3. colearning_audit (S3 normative offer: unanchored, never kernel_verified)
        for preset_id in ("guarded_colearning_studio", "passive_ai_tutor_atrophy"):
            with self.subTest(colearning_preset=preset_id):
                col_env = colearning.to_observation_envelope(
                    colearning.get_colearning_preset(preset_id)
                )
                r_col = self._verify_live(col_env)
                self.assertFalse(r_col["ok"])
                self.assertFalse(r_col["kernel_verified"])
                self.assertEqual(r_col["status"], "NORMATIVE_OFFER_UNANCHORED")
                self.assertEqual(r_col["lean_anchors"], [])
                self.assertNotIn("theorems", r_col["op14_result"])
                self.assertNotIn("lean4", r_col["op14_result"])

        # 4. observational_fidelity (clean + split + contractive_tube)
        ct_env = fidelity.to_observation_envelope({
            "name": "contractive_tube_live",
            "contractive_tube": {
                "alpha": "1/2",
                "eps": "1/4",
                "init_radius": "1/2",
                "steps": 3,
            },
        })
        r_ct = self._verify_live(ct_env, export_lean=True)
        self.assertTrue(r_ct["kernel_verified"], r_ct)
        self.assertIn("FlowBudgetHolds", r_ct["op14_result"].get("lean4", ""))

        # 5. oplax_history (C2 collapse + RelSpan + guarded ChiInv with BijCert)
        r_opl_c2 = self._verify_live(oplax.to_observation_envelope(oplax.c2_two_to_one_witness()))
        self.assertTrue(r_opl_c2["kernel_verified"], r_opl_c2)
        self.assertEqual(r_opl_c2["op14_result"]["disturbance_branch"], "fiber_split_witness")
        self.assertEqual(r_opl_c2["op14_result"]["open_future_branch"], "post_fixed_capture")

        span_h = oplax.RelSpan.create(
            ["s0", "s1"], ["m0", "m1"], ["h0", "h1"],
            {"h0": "s0", "h1": "s1"}, {"h0": "m0", "h1": "m1"}, "H",
        )
        span_k = oplax.RelSpan.create(
            ["m0", "m1"], ["o0", "o1"], ["k0", "k1"],
            {"k0": "m0", "k1": "m1"}, {"k0": "o0", "k1": "o1"}, "K",
        )
        r_span = self._verify_live(oplax.to_observation_envelope(span_h))
        self.assertTrue(r_span["kernel_verified"], r_span)
        self.assertEqual(r_span["op14_result"]["open_future_branch"], "open_future")

        fn = oplax.product_with_const_functor(("t0", "t1"))
        bij = oplax.synthesize_bij_cert(fn, span_h, span_k)
        self.assertIsNotNone(bij)
        r_guarded_opl = self._verify_live(
            oplax.to_observation_envelope(
                oplax.ChiInv(fn, oplax.Atom(span_h), oplax.Atom(span_k), bij_cert=bij)
            )
        )
        self.assertTrue(r_guarded_opl["kernel_verified"], r_guarded_opl)
        self.assertEqual(r_guarded_opl["op14_result"]["open_future_branch"], "open_future")

        # 6. real_trajectories (demo S2 depleted + live B5 1-seed S2 + passing stream S2)
        rt_demo = rtraj.to_observation_envelope(
            builtin_trajectory_demos()["coupled_drain_and_facade_demo"]
        )
        r_rt_demo = self._verify_live(rt_demo)
        self.assertTrue(r_rt_demo["kernel_verified"], r_rt_demo)
        self.assertEqual(r_rt_demo["op14_result"]["kernel_stratum"], "S2")
        self.assertEqual(
            _theorem_by_name(r_rt_demo["op14_result"], "thm_unfolding_step")["branch"],
            "support_flow_depleted",
        )
        self.assertEqual(r_rt_demo["op14_result"]["open_future_branch"], "post_fixed_capture")
        self.assertNotIn("lean4", r_rt_demo["op14_result"])

        rt_b5 = rtraj.to_observation_envelope(rtraj.build_real_audit(n_seeds=1))
        r_rt_b5 = self._verify_live(rt_b5)
        self.assertTrue(r_rt_b5["kernel_verified"], r_rt_b5)
        self.assertEqual(r_rt_b5["op14_result"]["kernel_stratum"], "S2")
        self.assertEqual(r_rt_b5["independent_goal_sha256"], r_rt_b5["goal_sha256"])
        self.assertNotIn("lean4", r_rt_b5["op14_result"])

        rt_pass = rtraj.to_observation_envelope({
            "dataset": "passing_stream_live",
            "alpha": "1/20",
            "streams": [
                {
                    "premise_id": "P_PASS_SLACK",
                    "statement": "reserve stays within headroom in finite window",
                    "p0": "1/2",
                    "observations": [0, 0, 0, 0],
                }
            ],
        })
        self.assertTrue(rt_pass.op14_payload.get("support_flows"))
        r_rt_pass = self._verify_live(rt_pass)
        self.assertTrue(r_rt_pass["kernel_verified"], r_rt_pass)
        self.assertEqual(
            _theorem_by_name(r_rt_pass["op14_result"], "thm_unfolding_step")["branch"],
            "admissible",
        )
        self.assertEqual(r_rt_pass["op14_result"]["open_future_branch"], "open_future")

    def test_06_normative_s3_and_u_hard_blocked_from_lean_anchors(self) -> None:
        base_env = colearning.to_observation_envelope(
            colearning.get_colearning_preset("guarded_colearning_studio")
        ).to_dict()

        for stratum, expected_unanchored_status in (
            ("S3", "NORMATIVE_OFFER_UNANCHORED"),
            ("U", "REJECTED_READING_U"),
        ):
            with self.subTest(stratum=stratum):
                # 1. Bus layer hard-rejects lean_anchors on S3 / U with ValueError
                smuggle = dict(base_env)
                smuggle["stratum"] = stratum
                smuggle["lean_anchors"] = ["Becoming.Kernel.Modal"]
                smuggle["op14_payload"] = dict(
                    base_env["op14_payload"],
                    stratum=stratum,
                    lean_anchors=["Becoming.Kernel.Modal"],
                )
                with self.assertRaises(ValueError):
                    bus.verify_envelope_in_kernel(smuggle, wasm_path=self.wasm_path)

                # 2. Live daoli_cgg_wasm Op 14 independently hard-rejects S3 / U lean_anchors -> REJECTED_FW2
                raw_smuggle = wasm_client.encode_json_no_floats(smuggle["op14_payload"])
                raw_resp = wasm_client.invoke_wasm_path(
                    self.wasm_path,
                    14,
                    raw_smuggle,
                    repo_root=_REPO_ROOT,
                    parse_float_as_fraction=True,
                )
                self.assertFalse(raw_resp["ok"])
                self.assertEqual(raw_resp["status"], "REJECTED_FW2")
                self.assertEqual(raw_resp["error_codes"], ["E-CGG-FW2-SMUGGLE"])
                self.assertFalse(raw_resp["kernel_verified"])

                # 3. Anchor-free S3 / U never attains kernel verification
                clean_env = dict(base_env)
                clean_env["stratum"] = stratum
                clean_env["lean_anchors"] = []
                clean_env["op14_payload"] = dict(
                    base_env["op14_payload"],
                    stratum=stratum,
                    lean_anchors=[],
                )
                res = self._verify_live(bus.normalize_envelope(clean_env))
                self.assertFalse(res["ok"])
                self.assertFalse(res["kernel_verified"])
                self.assertEqual(res["status"], expected_unanchored_status)
                self.assertEqual(res["lean_anchors"], [])

    def test_07_ast_and_path_hygiene_owned_files(self) -> None:
        owned_files = (
            _REPO_ROOT / "daoli" / "alignment_bus.py",
            _REPO_ROOT / "daoli" / "semantic_compiler" / "tests" / "test_alignment_bus.py",
            Path(__file__).resolve(),
        )
        forbidden_prefix = "/" + "Users" + "/"
        for path in owned_files:
            with self.subTest(path=path.name):
                text = path.read_text(encoding="utf-8")
                self.assertNotIn(forbidden_prefix, text, f"Host path leak in {path.name}")
                tree = ast.parse(text, filename=str(path))
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                floats = [
                    n.lineno
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, float)
                ]
                self.assertEqual(asserts, [], f"Bare assert found in {path.name}: {asserts}")
                self.assertEqual(floats, [], f"Float literal found in {path.name}: {floats}")


if __name__ == "__main__":
    unittest.main()
