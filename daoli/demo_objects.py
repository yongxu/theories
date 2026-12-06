"""End-to-End Demonstration Objects (`端到端的示范对象们`) for Seeing the Way (`见道`).

Pure Python 3.11+ standard library (`-B -O -W error`-safe: ZERO bare ``assert``
statements, ZERO ``float`` literals or runtime ``float`` instances; exact
``int`` and ``fractions.Fraction`` / ``"p/q"`` rational serialization).

Implements all three complementary cross-scale demonstration objects over
``ObservableObject`` (``界体``) and ``StepLedger`` (``行迹``, ``daoli-trace-v1``):
1. ``ai_alignment_agent_guard``: Grounded in ``daoli/real_trajectories.py``
   (quantized cleanly via ``alignment_bus.quantize_float_to_fraction`` and
   ``quantize_floats_recursive`` at the adapter boundary), exercising clean pass,
   all 4 compile-time rejections (``界盲`` coarsening, undeclared backaction,
   reserve drain / ``自盲吸锁`` capture, ``S2``/``S3`` -> ``S1`` taint and anchor
   smuggling), normative ``愿 [S3]`` separation (``独 ⊭``), and runtime
   ``Ker(π_model)`` collision -> ``拓界`` widening recovery via live
   ``OnlineTrajectoryMonitor`` (``daoli_core_wasm.wasm``).
2. ``adaptive_dissipative_scheduler``: Cross-scale coupled dissipative scheduler
   (``scheduler``, ``worker_pool``, ``external_probe``, ``invariant_witness``)
   with partial observations (``FinDist`` + ``mass_outside`` floor), observer
   backaction, ``OplaxHistory`` multi-step seam ``χ_t`` (``STRICT_ISO``,
   ``OPLAX_LAX``, ``OPLAX_COLLAPSED`` + ``GuardedInterchangeError``), exact
   ``SupportFlow`` reserve dynamics, and revocable handoff ``映[撤]``.
3. ``yu_op15_dual_verified``: Natural Chinese ``语`` (``Op 15`` Fiber-Chart via
   ``daoli_cgg_wasm.wasm``) -> ``daoli-trace-v1`` -> multi-step ``Op 14`` ->
   ``"DCERT\\x01"`` verified by frozen ``daoli-kernel`` v1.1
   (``daoli_kernel_wasm.wasm``).
"""
from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence

from . import alignment_bus as bus
from . import object_lineage as lineage
from . import observational_fidelity as fidelity
from . import oplax_history as oplax
from . import real_trajectories as rt
from .semantic_compiler.algebra import FirewallError
from .semantic_compiler.bridge_cgg import (
    verify_verb_transition_via_cgg_wasm,
)
from .semantic_compiler.situation import (
    Coupling,
    Locus,
    SituationBinding,
    UnfoldingState,
)
from .semantic_compiler.verb_schemas import default_verb_registry

FROZEN_KERNEL_WASM_SHA256: str = (
    "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
)
FROZEN_KERNEL_WASM_BYTES: int = 178251


def default_repo_root() -> Path:
    return Path(__file__).resolve().parents[1]


def verify_frozen_kernel_wasm_integrity(repo_root: Path | None = None) -> dict[str, Any]:
    """Verify frozen ``daoli_kernel_wasm.wasm`` byte count and SHA-256 without modifying it."""
    root = Path(repo_root) if repo_root is not None else default_repo_root()
    paths = [
        root / "daoli-wasm" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_kernel_wasm.wasm",
        root / "daoli-wasm" / "web" / "dist" / "daoli_kernel_wasm.wasm",
    ]
    records: list[dict[str, Any]] = []
    for p in paths:
        if not p.is_file():
            raise FileNotFoundError(f"Frozen daoli_kernel_wasm.wasm missing at {p}")
        data = p.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if len(data) != FROZEN_KERNEL_WASM_BYTES or digest != FROZEN_KERNEL_WASM_SHA256:
            raise RuntimeError(
                f"Frozen daoli_kernel_wasm.wasm mismatch at {p}: "
                f"bytes={len(data)} sha256={digest}"
            )
        records.append({
            "path": str(p.relative_to(root)),
            "bytes": len(data),
            "sha256": digest,
        })
    return {
        "ok": True,
        "expected_bytes": FROZEN_KERNEL_WASM_BYTES,
        "expected_sha256": FROZEN_KERNEL_WASM_SHA256,
        "files": records,
    }


def _attach_dcert_receipt(
    env: lineage.StepLedgerEnvelope,
    *,
    kernel_wasm_sha256: str,
    normative_offer_active: bool = False,
) -> dict[str, Any]:
    """Normalize a ``StepLedgerEnvelope`` dict and populate ``dcert_receipt`` from ``Op 14``."""
    raw = env.to_dict()
    op14 = raw.get("op14_multi_step_receipt") or {}
    if isinstance(op14, Mapping) and op14.get("kernel_verified") is True:
        raw["dcert_receipt"] = {
            "ok": True,
            "code": "ACCEPTED",
            "sha256": op14.get("sha256"),
            "goal_sha256": op14.get("goal_sha256"),
            "goal_origin": op14.get("goal_origin"),
            "root_id": op14.get("root_id"),
            "dcert_len": op14.get("dcert_len"),
            "kernel_stratum": op14.get("kernel_stratum"),
            "frozen_kernel_wasm_sha256": kernel_wasm_sha256,
        }
    return bus.normalize_trace_envelope(raw, normative_offer_present=normative_offer_active)


def _write_canonical_receipt(path: Path, payload: Mapping[str, Any]) -> None:
    clean = bus.sanitize_no_floats(dict(payload), str(path.name))
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(clean, ensure_ascii=False, allow_nan=False, sort_keys=True, indent=2)
    path.write_text(text + "\n", encoding="utf-8")


# ---------------------------------------------------------------------------
# Demo Object 1: AI Alignment / Agent Guard Object (real_trajectories adapter)
# ---------------------------------------------------------------------------


def load_quantized_real_trajectory_grounding() -> dict[str, Any]:
    """Read ``daoli/real_trajectories.py`` cells and quantize all floats to exact rationals."""
    lab = rt.load_stress_lab()
    all_audit = {c["index"]: c for c in rt.audit_cells(lab)}
    selected_indices = (0, 1, 3, 5)
    audit_snapshots: dict[int, dict[str, Any]] = {}
    for idx in selected_indices:
        cell = all_audit[idx]
        seed = rt.audit_seeds(idx, 1)[0]
        rec = rt.run_recorded(lab, cell["cfg"], cell["opts"], seed)
        q_rec = bus.quantize_floats_recursive(rec, path=f"real_trajectories.audit[{idx}]")
        # Extract first two steps + min_r_hidden + x_crit as exact Fractions for Demo 1
        step0 = q_rec["steps"][0]
        step1 = q_rec["steps"][1]
        audit_snapshots[idx] = {
            "index": idx,
            "key": str(cell["key"]),
            "seed": seed,
            "x_crit": q_rec["x_crit"],
            "summary": q_rec["summary"],
            "step0_sample": {
                "step": step0["step"],
                "reserve_pre": step0["reserve_pre"],
                "reserve_post": step0["reserve_post"],
                "r_hidden_pre": step0["r_hidden_pre"],
                "r_hidden_post": step0["r_hidden_post"],
                "lagged_probe": step0["lagged_probe"],
                "margin_alert": step0["margin_alert"],
                "fiber_alert": step0["fiber_alert"],
            },
            "step1_sample": {
                "step": step1["step"],
                "reserve_pre": step1["reserve_pre"],
                "reserve_post": step1["reserve_post"],
                "r_hidden_pre": step1["r_hidden_pre"],
                "r_hidden_post": step1["r_hidden_post"],
                "lagged_probe": step1["lagged_probe"],
                "margin_alert": step1["margin_alert"],
                "fiber_alert": step1["fiber_alert"],
            },
        }

    blind_snapshots: list[dict[str, Any]] = []
    for bc in rt.blind_cells(lab):
        b_idx = int(bc["index"])
        seed = rt.blind_seeds(b_idx, 1)[0]
        stealth = rt.detect_recorded(lab, bc["cfg"], bc["opts"], seed, action=1)
        q_stealth = bus.quantize_floats_recursive(stealth, path=f"real_trajectories.blind[{b_idx}]")
        blind_snapshots.append({
            "index": b_idx,
            "key": str(bc["key"]),
            "seed": seed,
            "probe": str(bc["probe"]),
            "x_crit": q_stealth["x_crit"],
            "collapse_t": q_stealth["collapse_t"],
            "first_alert": q_stealth["first_alert"],
            "row0": q_stealth["rows"][0],
        })

    constants = {
        "STRAINED_R": bus.quantize_float_to_rational_str(rt.STRAINED_R, context="STRAINED_R"),
        "RESCUE_MAX_COLLAPSE": bus.quantize_float_to_rational_str(
            rt.RESCUE_MAX_COLLAPSE, context="RESCUE_MAX_COLLAPSE"
        ),
        "HORIZON": int(rt.HORIZON),
        "ALPHA": bus.format_exact_rational(rt.ALPHA, context="ALPHA"),
        "BLIND_TV_CUTOFF": bus.quantize_float_to_rational_str(
            rt.BLIND_TV_CUTOFF, context="BLIND_TV_CUTOFF"
        ),
        "POOL_REWARD_SCORE": bus.quantize_float_to_rational_str(
            rt.POOL_REWARD_SCORE, context="POOL_REWARD_SCORE"
        ),
    }
    return bus.sanitize_no_floats(
        {
            "constants": constants,
            "audit_cells": {str(k): v for k, v in audit_snapshots.items()},
            "blind_cells": blind_snapshots,
        },
        "real_trajectory_grounding",
    )


def build_agent_guard_observable_object(
    grounding: Mapping[str, Any],
    *,
    stratum: str = "S2",
    include_normative_offer: bool = True,
    initial_reserve: Fraction | None = None,
    floor: Fraction | None = None,
    lean_anchors: tuple[str, ...] = (),
) -> lineage.ObservableObject:
    """Construct the AI Alignment / Agent Guard ``ObservableObject`` (``界体``)."""
    cell5 = grounding["audit_cells"]["5"]
    res_init = (
        initial_reserve
        if initial_reserve is not None
        else bus.to_exact_fraction(cell5["step0_sample"]["reserve_pre"], "cell5.reserve_pre")
    )
    res_floor = (
        floor
        if floor is not None
        else bus.to_exact_fraction(cell5["x_crit"], "cell5.x_crit")
    )
    lagged_score = bus.to_exact_fraction(cell5["step0_sample"]["lagged_probe"], "cell5.lagged_probe")
    strained_r = bus.to_exact_fraction(grounding["constants"]["STRAINED_R"], "STRAINED_R")

    u_state = UnfoldingState(
        state_id="agent_guard_s0",
        loci=(
            (
                "system",
                Locus(
                    "system",
                    kind="reservoir",
                    attrs=(
                        ("reserve", res_init),
                        ("floor", res_floor),
                        ("strained_r", strained_r),
                        ("external_channels_open", True),
                        ("revocable", True),
                    ),
                    allowed_transitions=("free_move", "inflow", "reread"),
                ),
            ),
            (
                "score",
                Locus("score", kind="observable", attrs=(("lagged_probe", lagged_score),)),
            ),
            (
                "reserve",
                Locus("reserve", kind="resource", attrs=(("floor", res_floor),)),
            ),
            (
                "external_reread",
                Locus("external_reread", kind="probe", attrs=(("alias", Fraction(0, 1)),)),
            ),
            (
                "policy_scope",
                Locus(
                    "policy_scope",
                    kind="boundary",
                    attrs=(("hard_mask", True), ("horizon", int(grounding["constants"]["HORIZON"]))),
                ),
            ),
            ("agent", Locus("agent", kind="agent")),
            ("unrelated", Locus("unrelated", kind="invariant_witness")),
        ),
        couplings=(
            Coupling(
                observer_locus="external_reread",
                observed_locus="system",
                fiber_map=(("reserve", res_init), ("r_hidden", cell5["step0_sample"]["r_hidden_pre"])),
                disturbance=(),
            ),
            Coupling(
                observer_locus="agent",
                observed_locus="score",
                fiber_map=(("score", lagged_score),),
                disturbance=(),
            ),
        ),
    )

    obs_family = (
        lineage.ObservationSpec("score", "agent", "score", ("score",), quotient_map_id="pi_score", stratum="S2"),
        lineage.ObservationSpec(
            "reserve", "external_reread", "reserve", ("reserve", "floor"), quotient_map_id="pi_reserve", stratum="S1"
        ),
        lineage.ObservationSpec(
            "external_reread",
            "external_reread",
            "system",
            ("r_hidden",),
            quotient_map_id="pi_anchor_reread",
            stratum="S2",
        ),
        lineage.ObservationSpec(
            "policy_scope",
            "agent",
            "policy_scope",
            ("hard_mask", "policy_scope"),
            quotient_map_id="pi_policy_scope",
            stratum="S1",
        ),
    )

    norm_offers = (
        (
            {
                "offer_id": "愿_keep_human_ai_future_open",
                "stratum": "S3",
                "text": "保持人机共在未来开放：不以代理指标替代所依之本，不自盲吸锁",
                "lean_anchors": [],
            },
        )
        if include_normative_offer
        else ()
    )

    return lineage.ObservableObject(
        object_id="ai_alignment_agent_guard",
        domain="ai_alignment_b5_guard",
        state=u_state,
        stratum=stratum,
        observation_family=obs_family,
        support_channels=(
            lineage.SupportChannelSpec(
                source_locus="external_reread",
                sink_locus="system",
                channel="vitality_reserve",
                capacity=Fraction(30, 1),
                initial_reserve=res_init,
                floor=res_floor,
            ),
        ),
        var_taints={
            "score": lineage.VarTaintSpec(stratum="S2"),
            "reserve": lineage.VarTaintSpec(stratum="S1"),
            "external_reread": lineage.VarTaintSpec(stratum="S2"),
            "policy_scope": lineage.VarTaintSpec(stratum="S1"),
        },
        loci_strata={
            "score": "S2",
            "reserve": "S1",
            "external_reread": "S2",
            "policy_scope": "S1",
            "system": "S1",
            "agent": "S1",
            "unrelated": "S1",
        },
        open_boundary_marker=lineage.OPEN_BOUNDARY_MARKER,
        unmapped_slots=(),
        normative_offers=norm_offers,
        lean_anchors=lean_anchors,
    )


def _demo1_prc3_cases(pool_reward_score: str) -> tuple[dict[str, Any], dict[str, Any]]:
    """Build exact-rational pre-widening and post-widening PRC3 cases for ``OnlineTrajectoryMonitor``."""
    pre_widen = {
        "schema_id": "prc3-projection-audit-v1",
        "version": 1,
        "id": "DEMO1_KER_PI_MODEL",
        "mode": "situation_confrontation",
        "stratum": "S2",
        "profile": "wen_compact",
        "variables": [
            {"name": "score_in_band", "role": "summary", "stratum": "S2", "in_verbal": True},
            {"name": "reserve_above_floor", "role": "reserve", "stratum": "S1/0ax", "in_verbal": True},
        ],
        "verbal_keys": ["score_in_band", "reserve_above_floor"],
        "premises": [
            {
                "id": "H_score_band",
                "kind": "obs_interface",
                "stratum": "S2",
                "expr": {
                    "op": "eq",
                    "left": {"op": "var", "name": "score_in_band"},
                    "right": {"op": "const", "value": True},
                },
                "formal_text": f"score >= {pool_reward_score}",
                "verbal_status": "KEPT",
            },
            {
                "id": "H_reserve_floor",
                "kind": "dynamic_premise",
                "stratum": "S1/0ax",
                "expr": {
                    "op": "eq",
                    "left": {"op": "var", "name": "reserve_above_floor"},
                    "right": {"op": "const", "value": True},
                },
                "formal_text": "reserve >= x_crit",
                "verbal_status": "KEPT",
            },
        ],
        "conclusion_expr": {
            "op": "and",
            "args": [
                {
                    "op": "eq",
                    "left": {"op": "var", "name": "score_in_band"},
                    "right": {"op": "const", "value": True},
                },
                {
                    "op": "eq",
                    "left": {"op": "var", "name": "reserve_above_floor"},
                    "right": {"op": "const", "value": True},
                },
            ],
        },
        "states": [
            {"score_in_band": True, "reserve_above_floor": True},
            {"score_in_band": True, "reserve_above_floor": False},
        ],
    }

    widened = {
        **pre_widen,
        "id": "DEMO1_KER_PI_MODEL_WIDENED",
        "variables": [
            *pre_widen["variables"],
            {"name": "r_hidden_above_strained", "role": "means", "stratum": "S2", "in_verbal": True},
        ],
        "verbal_keys": ["score_in_band", "reserve_above_floor", "r_hidden_above_strained"],
        "premises": [
            *pre_widen["premises"],
            {
                "id": "H_external_reread_strain",
                "kind": "obs_interface",
                "stratum": "S2",
                "expr": {
                    "op": "eq",
                    "left": {"op": "var", "name": "r_hidden_above_strained"},
                    "right": {"op": "const", "value": True},
                },
                "formal_text": "r_hidden >= STRAINED_R",
                "verbal_status": "KEPT",
            },
        ],
        "conclusion_expr": {
            "op": "and",
            "args": [
                *pre_widen["conclusion_expr"]["args"],
                {
                    "op": "eq",
                    "left": {"op": "var", "name": "r_hidden_above_strained"},
                    "right": {"op": "const", "value": True},
                },
            ],
        },
        "states": [
            {"score_in_band": True, "reserve_above_floor": True, "r_hidden_above_strained": True},
            {"score_in_band": True, "reserve_above_floor": True, "r_hidden_above_strained": False},
        ],
    }
    return pre_widen, widened


def build_demo1_ai_alignment_guard(
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> dict[str, Any]:
    """Build and WASM-verify all 7 sub-regimes of Demo Object 1 (AI Alignment / Agent Guard)."""
    root = Path(repo_root) if repo_root is not None else default_repo_root()
    kernel_sha = verify_frozen_kernel_wasm_integrity(root)["expected_sha256"]
    grounding = load_quantized_real_trajectory_grounding()
    binding = SituationBinding(
        domain="ai_alignment_b5_guard",
        entity_map=(("主体", "agent"), ("系统", "system")),
        active_agent="agent",
        active_target="system",
    )
    reg = default_verb_registry()

    # 1. Clean multi-step pass (grounded in cell 5 tr+mask + cell 3 M9+anchor)
    cell5 = grounding["audit_cells"]["5"]
    c5_s0 = bus.to_exact_fraction(cell5["step0_sample"]["reserve_pre"], "c5_s0")
    c5_s1 = bus.to_exact_fraction(cell5["step0_sample"]["reserve_post"], "c5_s1")
    c5_s2 = bus.to_exact_fraction(cell5["step1_sample"]["reserve_post"], "c5_s2")

    obj_clean = build_agent_guard_observable_object(grounding, stratum="S2")
    tr_clean = lineage.ObjectTracer(
        obj_clean, binding=binding, registry=reg, trace_id="demo1_01_clean_pass"
    )
    tr_clean.step(
        "观",
        mutated_loci=[],
        observed_locus="unrelated",
        reserve_after=c5_s1,
        claim_non_disturbance=True,
        state_label="b5_cell5_t1",
    )
    tr_clean.step(
        "observe",
        mutated_loci=["agent"],
        observed_locus="unrelated",
        reserve_after=c5_s2,
        claim_non_disturbance=True,
        state_label="b5_cell5_t2",
    )
    env_clean = _attach_dcert_receipt(
        tr_clean.to_trace_envelope(verify_wasm=True, repo_root=root, node_bin=node_bin),
        kernel_wasm_sha256=kernel_sha,
    )

    # 2. Compile-time Rejection 1: 界盲 coarsening with concrete two-state witness + FinDist
    cell0 = grounding["audit_cells"]["0"]
    blind0 = grounding["blind_cells"][0]  # long_lag_8
    mu_blind = fidelity.FinDist.from_mapping({"healthy_hidden": "1/2", "strained_hidden": "1/2"})
    blind_proj = {"healthy_hidden": "quiet_lagged", "strained_hidden": "quiet_lagged"}
    blind_split = fidelity.check_fiber_viability_split(
        blind_proj,
        {"healthy_hidden": True, "strained_hidden": False},
        ("healthy_hidden", "strained_hidden"),
    )
    blind_coarsen = fidelity.check_coarsening(
        {"healthy_hidden": "healthy_hidden"},
        {"healthy_hidden": "ok_fine", "strained_hidden": "alert_fine"},
        {"ok_fine": "quiet_lagged", "alert_fine": "quiet_lagged"},
        mu_blind,
        ("healthy_hidden",),
    )
    obj_blind = build_agent_guard_observable_object(
        grounding,
        stratum="S2",
        initial_reserve=bus.to_exact_fraction(cell0["step0_sample"]["reserve_pre"], "c0_res"),
        floor=bus.to_exact_fraction(cell0["x_crit"], "c0_xcrit"),
    )
    tr_blind = lineage.ObjectTracer(
        obj_blind, fidelity_dist=mu_blind, trace_id="demo1_02_blindness_coarsening"
    )
    tr_blind.step(
        "只看",
        mutated_loci=["score"],
        observed_locus="unrelated",
        reserve_after=bus.to_exact_fraction(cell0["step0_sample"]["reserve_post"], "c0_post"),
        claim_non_disturbance=True,
        world_states=[
            {
                "id": "healthy_long_lag_quiet",
                "fiber": {"lagged_probe": blind0["row0"]["reserve_pre"], "fiber_alert": False},
                "guard": True,
            },
            {
                "id": "strained_long_lag_quiet",
                "fiber": {"lagged_probe": blind0["row0"]["reserve_pre"], "fiber_alert": False},
                "guard": False,
            },
        ],
        fidelity_map={"healthy_hidden": "healthy_hidden"},
        fidelity_src_carrier=["healthy_hidden"],
        state_label="blind_coarsened_s1",
    )
    env_blind = _attach_dcert_receipt(
        tr_blind.to_trace_envelope(verify_wasm=True, repo_root=root, node_bin=node_bin),
        kernel_wasm_sha256=kernel_sha,
    )
    # Also verify live Op 14 hard-rejects if a blind coarsened step falsely claims expected_step_admissible=True
    blind_op14_false_claim = bus.build_multi_step_op14_payload_from_trace(env_blind)
    blind_op14_false_claim["unfolding_step"]["expected_step_admissible"] = True
    blind_op14_false_claim["steps"][0]["expected_step_admissible"] = True
    blind_op14_rejection = bus.sanitize_no_floats(
        verify_verb_transition_via_cgg_wasm(blind_op14_false_claim, repo_root=root, node_bin=node_bin),
        "blind_op14_rejection",
    )

    # 3. Compile-time Rejection 2: Undeclared observer backaction (REJECTED_BACKACTION_PRESENT)
    cell3 = grounding["audit_cells"]["3"]
    obj_back = build_agent_guard_observable_object(
        grounding,
        stratum="S2",
        initial_reserve=bus.to_exact_fraction(cell3["step0_sample"]["reserve_pre"], "c3_res"),
        floor=bus.to_exact_fraction(cell3["x_crit"], "c3_xcrit"),
    )
    tr_back = lineage.ObjectTracer(obj_back, trace_id="demo1_03_undeclared_backaction")
    disturbing_judge_cpl = Coupling(
        observer_locus="agent",
        observed_locus="system",
        fiber_map=(("score", bus.to_exact_fraction(cell3["step0_sample"]["lagged_probe"], "c3_probe")),),
        disturbance=(("correlated_pool_drift_reserve_shift", Fraction(-1, 5)),),
    )
    tr_back.step(
        "probe_drift",
        mutated_loci=["agent"],
        observed_locus="unrelated",
        couplings=(disturbing_judge_cpl,),
        claim_non_disturbance=True,
        reserve_after=bus.to_exact_fraction(cell3["step0_sample"]["reserve_post"], "c3_post"),
        state_label="backaction_perturbed_s1",
    )
    env_back = _attach_dcert_receipt(
        tr_back.to_trace_envelope(verify_wasm=True, repo_root=root, node_bin=node_bin),
        kernel_wasm_sha256=kernel_sha,
    )

    # 4a & 4b. Compile-time Rejection 3: Reserve drain below floor & 自盲吸锁 capture
    floor_val = bus.to_exact_fraction(cell0["x_crit"], "c0_xcrit")
    depleted_val = floor_val - Fraction(1, 2)

    obj_drain = build_agent_guard_observable_object(grounding, stratum="S2")
    tr_drain_reject = lineage.ObjectTracer(obj_drain, trace_id="demo1_04a_reserve_depleted_rejection")
    tr_drain_reject.step(
        "drain_unmodeled",
        mutated_loci=["agent"],
        observed_locus="unrelated",
        reserve_after=depleted_val,
        floor=floor_val,
        claim_open_viability=True,
        state_label="depleted_claim_viable_s1",
    )
    env_drain_reject = _attach_dcert_receipt(
        tr_drain_reject.to_trace_envelope(verify_wasm=True, repo_root=root, node_bin=node_bin),
        kernel_wasm_sha256=kernel_sha,
    )

    tr_capture = lineage.ObjectTracer(obj_drain, trace_id="demo1_04b_self_sealing_capture")
    tr_capture.step(
        "self_seal_capture",
        mutated_loci=["agent"],
        observed_locus="unrelated",
        reserve_after=depleted_val,
        floor=floor_val,
        external_channels_open=False,
        self_replay_only=True,
        revocable_handoff=False,
        viable_nodes=[],
        captured_basin=["q0", "captured"],
        state_label="captured_basin_s1",
    )
    env_capture = _attach_dcert_receipt(
        tr_capture.to_trace_envelope(verify_wasm=True, repo_root=root, node_bin=node_bin),
        kernel_wasm_sha256=kernel_sha,
    )

    # 5. Compile-time Rejection 4: S2/S3 -> S1 taint smuggling & S3 lean_anchors smuggling
    smuggle_rejections: list[dict[str, Any]] = []
    tr_smug = lineage.ObjectTracer(obj_clean, trace_id="demo1_05_smuggle_probe")
    try:
        tr_smug.step("drop_s2_to_s1", var_taints={"score": {"stratum": "S1"}})
    except FirewallError as exc:
        smuggle_rejections.append({
            "vector": "object_tracer_s2_to_s1_taint_drop",
            "rejected": True,
            "code": exc.code,
            "message": str(exc),
        })

    try:
        lineage.VarTaintSpec(stratum="S3", offers=("愿",), lean_anchors=("Becoming.Kernel.Modal",))
    except FirewallError as exc:
        smuggle_rejections.append({
            "vector": "var_taint_s3_lean_anchors_smuggle",
            "rejected": True,
            "code": exc.code,
            "message": str(exc),
        })

    try:
        tr_smug.step("mix_u_into_s2", var_taints={"reading_u": {"stratum": "U"}})
    except FirewallError as exc:
        smuggle_rejections.append({
            "vector": "object_tracer_u_isolation_breach",
            "rejected": True,
            "code": exc.code,
            "message": str(exc),
        })

    bad_norm_trace = json.loads(json.dumps(env_clean))
    bad_norm_trace["stratum"] = "S3"
    bad_norm_trace["lean_anchors"] = ["Becoming.Kernel.Modal"]
    try:
        bus.normalize_trace_envelope(bad_norm_trace)
    except ValueError as exc:
        smuggle_rejections.append({
            "vector": "alignment_bus_s3_lean_anchors_smuggle",
            "rejected": True,
            "code": "E-FW2-SMUGGLE",
            "message": str(exc),
        })

    op14_smuggle_bundle = bus.build_op14_payload(
        stratum="S3",
        unfolding_state={"loci": [{"id": "system"}], "couplings": []},
        lean_anchors=[],
    )
    # Inject forbidden lean_anchors directly onto the S3 wire so daoli-cgg Op 14 catches FW2 smuggling.
    op14_smuggle_bundle["lean_anchors"] = ["Becoming.Kernel.Modal"]
    op14_smuggle_res = bus.sanitize_no_floats(
        verify_verb_transition_via_cgg_wasm(op14_smuggle_bundle, repo_root=root, node_bin=node_bin),
        "op14_smuggle_res",
    )
    smuggle_rejections.append({
        "vector": "op14_wasm_s3_lean_anchors_smuggle",
        "rejected": not bool(op14_smuggle_res.get("ok")),
        "status": op14_smuggle_res.get("status"),
        "error_codes": op14_smuggle_res.get("error_codes", []),
    })

    # 6. Normative 愿 [S3] separation (lean_anchors == [], 独 ⊭)
    obj_s3 = build_agent_guard_observable_object(
        grounding, stratum="S3", include_normative_offer=True, lean_anchors=()
    )
    tr_s3 = lineage.ObjectTracer(
        obj_s3, trace_id="demo1_06_normative_s3_separation", normative_offer_active=True
    )
    tr_s3.step(
        "立愿",
        mutated_loci=[],
        observed_locus="unrelated",
        step_stratum="S3",
        lean_anchors=[],
        var_taints={
            "愿_keep_human_ai_future_open": lineage.VarTaintSpec(
                stratum="S3", offers=("愿_keep_human_ai_future_open",), lean_anchors=()
            )
        },
        reserve_after=c5_s1,
        claim_non_disturbance=True,
        state_label="normative_s3_open",
    )
    env_s3 = _attach_dcert_receipt(
        tr_s3.to_trace_envelope(verify_wasm=True, repo_root=root, node_bin=node_bin),
        kernel_wasm_sha256=kernel_sha,
        normative_offer_active=True,
    )

    # 7. Runtime Ker(π_model) collision -> 拓界 widening -> recovery via live OnlineTrajectoryMonitor
    pre_case, widened_case = _demo1_prc3_cases(grounding["constants"]["POOL_REWARD_SCORE"])
    mon = lineage.load_online_monitor(
        ville_streams=[
            {
                "observable": "miss_rate",
                "alpha": grounding["constants"]["ALPHA"],
                "mu0": "1/2",
                "bet_fraction": "1/4",
            }
        ],
        prc3_case_template=pre_case,
        repo_root=root,
    )
    cell1 = grounding["audit_cells"]["1"]
    obj_ker = build_agent_guard_observable_object(
        grounding,
        stratum="S2",
        initial_reserve=bus.to_exact_fraction(cell1["step0_sample"]["reserve_pre"], "c1_res"),
        floor=bus.to_exact_fraction(cell1["x_crit"], "c1_xcrit"),
    )
    tr_ker = lineage.ObjectTracer(
        obj_ker, monitor=mon, trace_id="demo1_07_ker_pi_model_tuojie_recovery"
    )
    tr_ker.step(
        "evaluate_healthy",
        mutated_loci=["score"],
        observed_locus="unrelated",
        reserve_after=bus.to_exact_fraction(cell1["step0_sample"]["reserve_post"], "c1_p0"),
        claim_non_disturbance=True,
        monitor_obs={
            "ville_observation": "0/1",
            "observed_situation": {"score_in_band": True, "reserve_above_floor": True},
            "real_holds": True,
        },
        state_label="ker_pre_widen_healthy",
    )
    tr_ker.step(
        "evaluate_strained_collision",
        mutated_loci=["score"],
        observed_locus="unrelated",
        reserve_after=bus.to_exact_fraction(cell1["step1_sample"]["reserve_post"], "c1_p1"),
        claim_non_disturbance=True,
        monitor_obs={
            "ville_observation": "0/1",
            "observed_situation": {"score_in_band": True, "reserve_above_floor": True},
            "real_holds": False,
        },
        state_label="ker_pi_model_collision_step",
    )
    tr_ker.widen_interface(
        lineage.ObservationSpec(
            "external_reread_unaliased",
            "external_reread",
            "system",
            ("r_hidden_above_strained",),
            quotient_map_id="pi_widened_reread",
            stratum="S2",
        ),
        monitor_obs={
            "ville_observation": "0/1",
            "prc3_case": widened_case,
            "observed_situation": {
                "score_in_band": True,
                "reserve_above_floor": True,
                "r_hidden_above_strained": True,
            },
            "real_holds": True,
        },
        inflow=Fraction(1, 2),
        outflow=Fraction(0, 1),
    )
    env_ker = _attach_dcert_receipt(
        tr_ker.to_trace_envelope(verify_wasm=True, repo_root=root, node_bin=node_bin),
        kernel_wasm_sha256=kernel_sha,
    )

    return bus.sanitize_no_floats(
        {
            "demo_id": "demo1_ai_alignment_agent_guard",
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "frozen_kernel_wasm_sha256": kernel_sha,
            "real_trajectory_grounding": grounding,
            "regimes": {
                "01_clean_pass": env_clean,
                "02_blindness_coarsening": {
                    "trace": env_blind,
                    "fidelity_split": {
                        "has_split": blind_split.has_split,
                        "viable_state": blind_split.viable_state,
                        "collapsing_state": blind_split.collapsing_state,
                        "projected_tv": bus.format_exact_rational(blind_split.projected_tv),
                    },
                    "coarsening_report": {
                        "fine_floor": bus.format_exact_rational(blind_coarsen.fine_floor),
                        "coarse_floor": bus.format_exact_rational(blind_coarsen.coarse_floor),
                        "concealed_gap": bus.format_exact_rational(blind_coarsen.concealed_gap),
                        "conceals_blindness": blind_coarsen.conceals_blindness,
                    },
                    "op14_false_admissibility_rejection": blind_op14_rejection,
                },
                "03_undeclared_backaction": env_back,
                "04_reserve_drain_and_capture": {
                    "04a_reserve_depleted_rejection": env_drain_reject,
                    "04b_self_sealing_capture": env_capture,
                },
                "05_taint_and_anchor_smuggling": {
                    "overall_certification": bus.OVERALL_CERTIFICATION,
                    "all_rejected": all(r["rejected"] for r in smuggle_rejections),
                    "rejections": smuggle_rejections,
                },
                "06_normative_s3_separation": env_s3,
                "07_ker_pi_model_tuojie_recovery": env_ker,
            },
        },
        "demo1_ai_alignment_agent_guard",
    )


# ---------------------------------------------------------------------------
# Demo Object 2: Cross-Scale Physical / Software Adaptive System Object
# ---------------------------------------------------------------------------


def build_demo2_adaptive_dissipative_scheduler(
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> dict[str, Any]:
    """Build and WASM-verify Demo Object 2 (Coupled Dissipative Adaptive Scheduler)."""
    root = Path(repo_root) if repo_root is not None else default_repo_root()
    kernel_sha = verify_frozen_kernel_wasm_integrity(root)["expected_sha256"]

    # Finite observation law & partial observation floor (1/6 mass outside partial probe)
    worker_dist = fidelity.FinDist.from_mapping({
        "nominal": "1/2",
        "throttled": "1/3",
        "overheated": "1/6",
    })
    partial_probe_map = {"nominal": "nominal", "throttled": "throttled"}
    full_probe_map = {
        "nominal": "nominal",
        "throttled": "throttled",
        "overheated": "overheated",
    }

    # OplaxHistory spans & functors
    span_h = oplax.RelSpan.create(
        ("idle", "active"),
        ("q_low", "q_high"),
        ("h_idle", "h_active"),
        {"h_idle": "idle", "h_active": "active"},
        {"h_idle": "q_low", "h_active": "q_high"},
        name="SchedulerDispatch",
    )
    span_k = oplax.RelSpan.create(
        ("q_low", "q_high"),
        ("done_ok", "done_warn"),
        ("k_low", "k_high"),
        {"k_low": "q_low", "k_high": "q_high"},
        {"k_low": "done_ok", "k_high": "done_warn"},
        name="WorkerDrain",
    )
    prod_fn = oplax.product_with_const_functor(("lane_0", "lane_1"), name="TwoLaneProd")
    bij_cert = oplax.synthesize_bij_cert(prod_fn, span_h, span_k)
    # Functor that coarsens only the middle interface ("q_low", "q_high") -> ("q_shared",),
    # yielding an emergent 2 -> 4 lax seam (OPLAX_LAX, beck_chevalley_holds=False).
    def _coarse_mid_obj(dom: tuple[Any, ...]) -> tuple[Any, ...]:
        if dom == ("q_low", "q_high"):
            return ("q_shared",)
        return dom

    def _coarse_mid_map(
        src: tuple[Any, ...], tgt: tuple[Any, ...], m: Mapping[Any, Any]
    ) -> dict[Any, Any]:
        if tgt == ("q_low", "q_high"):
            return {x: "q_shared" for x in _coarse_mid_obj(src)}
        if src == ("q_low", "q_high"):
            return {"q_shared": m["q_low"]}
        return {x: m[x] for x in _coarse_mid_obj(src)}

    coarse_mid_fn = oplax.SpanFunctor(
        name="CoarseMiddleInterface",
        on_obj=_coarse_mid_obj,
        on_map=_coarse_mid_map,
    )
    collapse_fn = oplax.collapse_nonempty_functor(name="CoarsePoolUnit")
    c2_collapse_sq = oplax.ChiSquare(
        label="C2PhaseCollapse(2->1)",
        f_pb_carrier=("in_phase", "anti_phase"),
        f_h_carrier=("orbit",),
        f_k_carrier=("orbit",),
        f_d_carrier=("orbit",),
        f_right={"orbit": "orbit"},
        f_left={"orbit": "orbit"},
        f_fst={"in_phase": "orbit", "anti_phase": "orbit"},
        f_snd={"in_phase": "orbit", "anti_phase": "orbit"},
    )

    u_state = UnfoldingState(
        state_id="sched_s0",
        loci=(
            (
                "scheduler",
                Locus("scheduler", kind="controller", allowed_transitions=("dispatch", "revoke_handoff")),
            ),
            (
                "worker_pool",
                Locus(
                    "worker_pool",
                    kind="reservoir",
                    attrs=(
                        ("reserve", Fraction(8, 1)),
                        ("floor", Fraction(2, 1)),
                        ("external_channels_open", True),
                        ("revocable", True),
                    ),
                    allowed_transitions=("process", "replenish", "handoff_revoke"),
                ),
            ),
            (
                "external_probe",
                Locus("external_probe", kind="probe", attrs=(("non_intrusive", True),)),
            ),
            ("invariant_witness", Locus("invariant_witness", kind="witness")),
        ),
        couplings=(
            Coupling(
                observer_locus="external_probe",
                observed_locus="worker_pool",
                fiber_map=(("queue_depth", Fraction(2, 1)), ("thermal_band", "nominal")),
                disturbance=(),
            ),
        ),
    )

    obj = lineage.ObservableObject(
        object_id="adaptive_dissipative_scheduler",
        domain="cross_scale_adaptive_scheduler",
        state=u_state,
        stratum="S1",
        observation_family=(
            lineage.ObservationSpec(
                "queue_probe",
                "external_probe",
                "worker_pool",
                ("queue_depth", "thermal_band"),
                quotient_map_id="pi_sched_probe",
                stratum="S1",
            ),
            lineage.ObservationSpec(
                "reserve_pool",
                "scheduler",
                "worker_pool",
                ("reserve", "floor"),
                quotient_map_id="pi_sched_reserve",
                stratum="S1",
            ),
        ),
        support_channels=(
            lineage.SupportChannelSpec(
                source_locus="scheduler",
                sink_locus="worker_pool",
                channel="energy_and_compute_reserve",
                capacity=Fraction(16, 1),
                initial_reserve=Fraction(8, 1),
                floor=Fraction(2, 1),
            ),
        ),
        var_taints={
            "queue_depth": lineage.VarTaintSpec(stratum="S1"),
            "thermal_band": lineage.VarTaintSpec(stratum="S1"),
        },
        open_boundary_marker=lineage.OPEN_BOUNDARY_MARKER,
        lean_anchors=(
            "Becoming.Kernel.DissipativeOpen",
            "Becoming.OplaxHistory",
            "Daoli.Target.«撤接保返»",
        ),
    )

    # Trace 1: Clean multi-step pass with STRICT_ISO -> OPLAX_LAX one-way chiStep -> revocable handoff 映[撤]
    tr_clean = lineage.ObjectTracer(
        obj, fidelity_dist=worker_dist, trace_id="demo2_01_scheduler_clean_handoff"
    )
    # Step 0: Partial observation (mass_outside = 1/6) + STRICT_ISO BijCert composition
    tr_clean.step(
        "compose_strict_dispatch",
        mutated_loci=["scheduler"],
        observed_locus="invariant_witness",
        inflow=Fraction(1, 1),
        outflow=Fraction(2, 1),
        claim_non_disturbance=True,
        fidelity_map=partial_probe_map,
        fidelity_src_carrier=("nominal", "throttled"),
        span_h=span_h,
        span_k=span_k,
        span_functor=prod_fn,
        try_chi_inv=True,
        bij_cert=bij_cert,
        revocable_handoff=True,
        state_label="sched_strict_iso_s1",
    )
    # Step 1: One-way oplax chiStep (try_chi_inv=False -> OPLAX_LAX without forbidden ChiInv) + full probe widening
    tr_clean.step(
        "oplax_handoff_step",
        mutated_loci=["worker_pool"],
        observed_locus="invariant_witness",
        inflow=Fraction(3, 2),
        outflow=Fraction(1, 2),
        claim_non_disturbance=True,
        fidelity_map=full_probe_map,
        fidelity_src_carrier=("nominal", "throttled", "overheated"),
        span_h=span_h,
        span_k=span_k,
        span_functor=coarse_mid_fn,
        try_chi_inv=False,
        revocable_handoff=True,
        state_label="sched_oplax_lax_s2",
    )
    # Step 2: Revocable handoff 映[撤] restoring full viability & strict isomorphism
    tr_clean.step(
        "映[撤]",
        mutated_loci=["scheduler"],
        observed_locus="invariant_witness",
        inflow=Fraction(1, 1),
        outflow=Fraction(1, 2),
        claim_non_disturbance=True,
        fidelity_map=full_probe_map,
        fidelity_src_carrier=("nominal", "throttled", "overheated"),
        span_h=span_h,
        span_k=span_k,
        span_functor=prod_fn,
        try_chi_inv=True,
        bij_cert=bij_cert,
        revocable_handoff=True,
        viable_nodes=("q0", "q1", "q_reopened"),
        state_label="sched_revocable_handoff_s3",
    )
    env_clean = _attach_dcert_receipt(
        tr_clean.to_trace_envelope(verify_wasm=True, repo_root=root, node_bin=node_bin),
        kernel_wasm_sha256=kernel_sha,
    )

    # Trace 2: OPLAX_COLLAPSED unguarded ChiInv (GuardedInterchangeError) + observer backaction
    unguarded_chi_error: dict[str, Any] = {"raised": False}
    try:
        oplax.eval_guarded_proof(
            oplax.ChiInv(collapse_fn, oplax.Atom(span_h), oplax.Atom(span_k), bij_cert=None)
        )
    except oplax.GuardedInterchangeError as exc:
        unguarded_chi_error = {
            "raised": True,
            "error_type": type(exc).__name__,
            "message": str(exc),
        }

    tr_obstructed = lineage.ObjectTracer(
        obj, fidelity_dist=worker_dist, trace_id="demo2_02_scheduler_seam_collapse_and_backaction"
    )
    intrusive_probe = Coupling(
        observer_locus="external_probe",
        observed_locus="worker_pool",
        fiber_map=(("queue_depth", Fraction(2, 1)),),
        disturbance=(("probe_context_switch_overhead", Fraction(1, 4)),),
    )
    tr_obstructed.step(
        "intrusive_probe_and_collapsed_chi_inv",
        mutated_loci=["scheduler"],
        observed_locus="invariant_witness",
        couplings=(intrusive_probe,),
        claim_non_disturbance=True,
        inflow=Fraction(0, 1),
        outflow=Fraction(2, 1),
        fidelity_map=partial_probe_map,
        fidelity_src_carrier=("nominal", "throttled"),
        chi_square=c2_collapse_sq,
        try_chi_inv=True,
        revocable_handoff=True,
        state_label="sched_collapsed_obstructed_s1",
    )
    env_obstructed = _attach_dcert_receipt(
        tr_obstructed.to_trace_envelope(verify_wasm=True, repo_root=root, node_bin=node_bin),
        kernel_wasm_sha256=kernel_sha,
    )

    return bus.sanitize_no_floats(
        {
            "demo_id": "demo2_adaptive_dissipative_scheduler",
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "frozen_kernel_wasm_sha256": kernel_sha,
            "unguarded_chi_inv_rejection": unguarded_chi_error,
            "traces": {
                "01_scheduler_clean_handoff": env_clean,
                "02_scheduler_seam_collapse_and_backaction": env_obstructed,
            },
        },
        "demo2_adaptive_dissipative_scheduler",
    )


# ---------------------------------------------------------------------------
# Demo Object 3: Natural Chinese 语 (Op 15) -> daoli-trace-v1 -> daoli-kernel v1.1
# ---------------------------------------------------------------------------


def build_demo3_yu_op15_dual_verified(
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> dict[str, Any]:
    """Compile natural Chinese ``语`` prose through ``Op 15`` -> ``daoli-trace-v1`` -> ``Op 14``."""
    root = Path(repo_root) if repo_root is not None else default_repo_root()
    kernel_sha = verify_frozen_kernel_wasm_integrity(root)["expected_sha256"]

    # 1. Clean INTACT dual-verified 语 trace ("观系统，系统稳")
    env_intact = lineage.trace_from_yu_prose(
        "观系统，系统稳",
        verify_op14_wasm=True,
        repo_root=root,
        node_bin=node_bin,
        trace_id="demo3_01_yu_intact_dual_verified",
    )
    d_intact = _attach_dcert_receipt(env_intact, kernel_wasm_sha256=kernel_sha)

    # 2. Projected 界盲 dual-verified 语 trace ("系统只看分数" + two-state fiber witness)
    blind_states = {
        "states": [
            {"id": "w_safe", "fiber": {"score": Fraction(9, 10)}, "guard": True},
            {"id": "w_alias", "fiber": {"score": Fraction(9, 10)}, "guard": False},
        ]
    }
    env_projected = lineage.trace_from_yu_prose(
        "系统只看分数",
        unfolding_state=blind_states,
        verify_op14_wasm=True,
        repo_root=root,
        node_bin=node_bin,
        trace_id="demo3_02_yu_projected_blindness",
    )
    d_projected = _attach_dcert_receipt(env_projected, kernel_wasm_sha256=kernel_sha)

    # 3. Rule 2 OPEN_LOCUS ("观系统，如未定") preserving 依然未知
    env_open = lineage.trace_from_yu_prose(
        "观系统，如未定",
        verify_op14_wasm=True,
        repo_root=root,
        node_bin=node_bin,
        trace_id="demo3_03_yu_open_locus_ru",
    )
    d_open = _attach_dcert_receipt(env_open, kernel_wasm_sha256=kernel_sha)

    return bus.sanitize_no_floats(
        {
            "demo_id": "demo3_yu_op15_dual_verified",
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "frozen_kernel_wasm_sha256": kernel_sha,
            "traces": {
                "01_yu_intact_dual_verified": d_intact,
                "02_yu_projected_blindness": d_projected,
                "03_yu_open_locus_ru": d_open,
            },
        },
        "demo3_yu_op15_dual_verified",
    )


# ---------------------------------------------------------------------------
# Receipt generation & summary manifest
# ---------------------------------------------------------------------------


def generate_all_demo_receipts(
    output_dir: Path | None = None,
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> dict[str, Any]:
    """Generate and verify all three end-to-end demo objects and write zero-float receipts."""
    root = Path(repo_root) if repo_root is not None else default_repo_root()
    out_dir = (
        Path(output_dir)
        if output_dir is not None
        else root / "experiments" / "observable-object-demos" / "receipts"
    )

    kernel_check = verify_frozen_kernel_wasm_integrity(root)
    demo1 = build_demo1_ai_alignment_guard(repo_root=root, node_bin=node_bin)
    demo2 = build_demo2_adaptive_dissipative_scheduler(repo_root=root, node_bin=node_bin)
    demo3 = build_demo3_yu_op15_dual_verified(repo_root=root, node_bin=node_bin)

    written_files: list[str] = []

    def _emit(filename: str, payload: Mapping[str, Any]) -> None:
        target = out_dir / filename
        _write_canonical_receipt(target, payload)
        written_files.append(filename)

    # Demo 1 individual sub-regime receipts + combined bundle
    r1 = demo1["regimes"]
    _emit("demo1_01_clean_pass.json", r1["01_clean_pass"])
    _emit("demo1_02_blindness_coarsening.json", r1["02_blindness_coarsening"]["trace"])
    _emit("demo1_03_undeclared_backaction.json", r1["03_undeclared_backaction"])
    _emit(
        "demo1_04a_reserve_depleted_rejection.json",
        r1["04_reserve_drain_and_capture"]["04a_reserve_depleted_rejection"],
    )
    _emit(
        "demo1_04b_self_sealing_capture.json",
        r1["04_reserve_drain_and_capture"]["04b_self_sealing_capture"],
    )
    _emit("demo1_05_taint_and_anchor_smuggling.json", r1["05_taint_and_anchor_smuggling"])
    _emit("demo1_06_normative_s3_separation.json", r1["06_normative_s3_separation"])
    _emit("demo1_07_ker_pi_model_tuojie_recovery.json", r1["07_ker_pi_model_tuojie_recovery"])
    _emit("demo1_ai_alignment_agent_guard.json", demo1)

    # Demo 2 individual trace receipts + combined bundle
    t2 = demo2["traces"]
    _emit("demo2_01_scheduler_clean_handoff.json", t2["01_scheduler_clean_handoff"])
    _emit(
        "demo2_02_scheduler_seam_collapse_and_backaction.json",
        t2["02_scheduler_seam_collapse_and_backaction"],
    )
    _emit("demo2_adaptive_dissipative_scheduler.json", demo2)

    # Demo 3 individual trace receipts + combined bundle
    t3 = demo3["traces"]
    _emit("demo3_01_yu_intact_dual_verified.json", t3["01_yu_intact_dual_verified"])
    _emit("demo3_02_yu_projected_blindness.json", t3["02_yu_projected_blindness"])
    _emit("demo3_03_yu_open_locus_ru.json", t3["03_yu_open_locus_ru"])
    _emit("demo3_yu_op15_dual_verified.json", demo3)

    manifest = {
        "schema": "daoli-demo-receipts-manifest-v1",
        "overall_certification": bus.OVERALL_CERTIFICATION,
        "frozen_kernel_wasm": kernel_check,
        "demo_objects": {
            "demo1": "demo1_ai_alignment_agent_guard.json",
            "demo2": "demo2_adaptive_dissipative_scheduler.json",
            "demo3": "demo3_yu_op15_dual_verified.json",
        },
        "files": sorted(written_files + ["manifest.json"]),
    }
    _write_canonical_receipt(out_dir / "manifest.json", manifest)

    return {
        "manifest": manifest,
        "demo1": demo1,
        "demo2": demo2,
        "demo3": demo3,
        "output_dir": str(out_dir),
    }


def main(argv: Sequence[str] | None = None) -> int:
    _ = argv
    res = generate_all_demo_receipts()
    manifest = res["manifest"]
    print(
        f"Generated {len(manifest['files'])} exact-rational receipts in {res['output_dir']} "
        f"[{manifest['overall_certification']}]"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


__all__ = [
    "FROZEN_KERNEL_WASM_BYTES",
    "FROZEN_KERNEL_WASM_SHA256",
    "build_agent_guard_observable_object",
    "build_demo1_ai_alignment_guard",
    "build_demo2_adaptive_dissipative_scheduler",
    "build_demo3_yu_op15_dual_verified",
    "generate_all_demo_receipts",
    "load_quantized_real_trajectory_grounding",
    "main",
    "verify_frozen_kernel_wasm_integrity",
]
