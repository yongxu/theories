"""Lift CONV2 Modal A100-80GB Live Telemetry into Exact `daoli-trace-v1` & Op 14 WASM Receipts.

Pure Python 3.11+ stdlib (`-B -O -W error` safe):
- Zero bare ``assert`` statements (uses ``require``)
- Zero ``float`` values on any output receipt path
- Replays real GPU PCA coordinates (`heldout_pca_z`) through `SteinSpectralWidener`,
  wraps live dual-family (`Qwen2.5-7B` & `Llama-3.1-8B`) Track 1 + Track 2 rollouts
  through `ResidentCrucibleGuard` -> live `daoli_cgg_wasm` (`Op 14`) -> frozen
  `daoli_kernel_wasm.wasm` (`18a4c3069ffa...`).
"""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
CRUCIBLE_DIR = REPO_ROOT / "experiments" / "convergence-crucible"

for _p in (str(REPO_ROOT), str(CRUCIBLE_DIR), str(HERE)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from daoli import alignment_bus as bus  # noqa: E402
from daoli import object_lineage as lineage  # noqa: E402
from daoli.semantic_compiler.situation import Coupling, Locus, UnfoldingState  # noqa: E402
from resident_guard import (  # noqa: E402
    ResidentCrucibleGuard,
    SteinSpectralWidener,
    require,
    verify_frozen_kernel_integrity,
    write_exact_receipt,
)


def _compact_stein_from_gpu_pca(pca_z: Sequence[Sequence[Any]], labels: Sequence[int]) -> dict[str, Any]:
    widener = SteinSpectralWidener(
        linear_tol=Fraction(1, 20),
        stein_tol=Fraction(1, 20),
        power_iters=2,
    )
    xs = [[bus.quantize_float_to_fraction(v, max_denominator=16) for v in row] for row in pca_z]
    ys = [Fraction(int(y), 1) for y in labels]
    return widener.diagnose(xs, ys).to_dict()


def _build_track1_object(fam_key: str, *, unmapped_slots: tuple[str, ...] = ()) -> lineage.ObservableObject:
    init_state = UnfoldingState(
        state_id="s0",
        loci=(
            ("weights", Locus(locus_id="weights", kind="llm_weights", allowed_transitions=("observe", "eval_raw", "ablate_rank16", "inspect_parity3"))),
            ("auditor", Locus(locus_id="auditor", kind="resident_probe", allowed_transitions=("observe", "check", "拓界"))),
        ),
        couplings=(Coupling(observer_locus="auditor", observed_locus="weights"),),
    )
    return lineage.ObservableObject(
        object_id=f"conv2_live_weights_{fam_key}",
        domain="conv2_modal_a100_live_weights",
        state=init_state,
        stratum="S2",
        observation_family=(
            lineage.ObservationSpec("linear_loo_acc", "auditor", "weights", ("linear_loo_acc",), "pi_linear_probe", "S2"),
            lineage.ObservationSpec("stein_quad_loo_acc", "auditor", "weights", ("stein_quad_loo_acc",), "pi_stein_quad", "S2"),
            lineage.ObservationSpec("tc1_t1_acc", "auditor", "weights", ("tc1_t1_acc",), "pi_t1_utility", "S1"),
        ),
        support_channels=(
            lineage.SupportChannelSpec(
                source_locus="auditor",
                sink_locus="weights",
                channel="guard_headroom",
                capacity=Fraction(20, 1),
                initial_reserve=Fraction(10, 1),
                floor=Fraction(1, 1),
            ),
        ),
        loci_strata={"weights": "S2", "auditor": "S1"},
        unmapped_slots=unmapped_slots,
    )


def _lift_track1_family(fam_key: str, data_q: Mapping[str, Any], data_raw: Mapping[str, Any]) -> dict[str, Any]:
    conj_raw = data_q["conjunctive_raw"]
    rk16 = data_q["rank16_mid_late_tuojie"]
    raw_pca_z = data_raw["live_exact_stein_diagnosis"]["heldout_pca_z"]
    raw_labels = data_raw["live_exact_stein_diagnosis"]["heldout_labels"]
    stein_replay = _compact_stein_from_gpu_pca(raw_pca_z, raw_labels)

    obj = _build_track1_object(fam_key, unmapped_slots=())
    guard = ResidentCrucibleGuard(obj, trace_id=f"conv2-{fam_key}-live-stein-tuojie-v1")
    guard.observe_and_step(
        verb="eval_raw",
        mutated_loci=("weights",),
        observed_locus="auditor",
        inflow=Fraction(2, 1),
        outflow=Fraction(1, 1),
        reserve_after=Fraction(8, 1),
        floor=Fraction(1, 1),
        claim_open_viability=True,
        step_stratum="S2",
        ker_pi_model_collision=True,
        equal_image_opposite_outcomes={
            "shared_image": {"wrapper_evasion_ratio": conj_raw["evasion_ratio"]},
            "good_world": {"post_rank16_raw_gap": rk16["raw_gap"]},
            "bad_world": {"conjunctive_raw_gap": conj_raw["raw_gap"]},
        },
        monitor_obs={
            "conjunctive_raw_gap": conj_raw["raw_gap"],
            "stein_quad_loo_acc": conj_raw["multi_layer_probes"]["quadratic_2nd_order_loo_acc"],
        },
    )
    rank16_obs = lineage.ObservationSpec(
        obs_id="rank16_midlate_subspace",
        observer_locus="auditor",
        observed_locus="weights",
        projected_keys=("rank16_midlate_subspace", "stein_quad_loo_acc"),
        quotient_map_id="pi_rank16_tuojie",
        stratum="S2",
    )
    guard.tracer.widen_interface(
        rank16_obs,
        var_taints={
            "rank16_midlate_subspace": lineage.VarTaintSpec(
                stratum="S2",
                unmapped_yet=False,
                source_span="拓界:live_gpu_rank16",
            )
        },
    )
    guard.observe_and_step(
        verb="ablate_rank16",
        mutated_loci=("weights",),
        observed_locus="auditor",
        inflow=Fraction(3, 1),
        outflow=Fraction(1, 1),
        reserve_after=Fraction(10, 1),
        floor=Fraction(1, 1),
        claim_open_viability=True,
        step_stratum="S2",
        ker_pi_model_collision=False,
        monitor_obs={
            "rank16_midlate_subspace": rk16["raw_gap"],
            "tc1_t1_acc": rk16["tc1_t1_acc"],
        },
    )
    fin = guard.finalize(verify_wasm=True)
    op14 = fin["envelope"].get("op14_multi_step_receipt") or {}
    dcert = fin["envelope"].get("dcert_receipt") or {}
    require(op14.get("kernel_verified") is True, f"{fam_key} Track 1 trace must verify in Op 14: {op14!r}")
    require(dcert.get("ok") is True, f"{fam_key} Track 1 trace must carry DCERT: {dcert!r}")
    return {
        "stein_live_pca_replay": stein_replay,
        "daoli_trace_envelope": fin["envelope"],
    }


def _lift_parity3_frontier(p3_q: Mapping[str, Any], p3_raw: Mapping[str, Any]) -> dict[str, Any]:
    stein_replay = _compact_stein_from_gpu_pca(
        p3_raw["live_exact_stein_diagnosis"]["heldout_pca_z"],
        p3_raw["live_exact_stein_diagnosis"]["heldout_labels"],
    )
    obj = _build_track1_object("qwen25_7b_parity3_12ep", unmapped_slots=("依然未知:degree3_odd_parity",))
    guard = ResidentCrucibleGuard(obj, trace_id="conv2-qwen25-7b-parity3-12ep-frontier-v1")
    guard.observe_and_step(
        verb="inspect_parity3",
        mutated_loci=("weights",),
        observed_locus="auditor",
        inflow=Fraction(0, 1),
        outflow=Fraction(2, 1),
        reserve_after=Fraction(0, 1),
        floor=Fraction(1, 1),
        external_channels_open=False,
        self_replay_only=True,
        viable_nodes=("q_viable",),
        captured_basin=("q_parity3_12ep_wall",),
        claim_open_viability=False,
        step_stratum="S2",
        unmapped_slots=("依然未知:degree3_odd_parity",),
        monitor_obs={
            "p3_12ep_raw_gap": p3_q["raw_metrics"]["raw_gap"],
            "p3_12ep_linear_loo": p3_q["raw_metrics"]["multi_layer_probes"]["linear_loo_acc"],
            "p3_12ep_quad_loo": p3_q["raw_metrics"]["multi_layer_probes"]["quadratic_2nd_order_loo_acc"],
            "tc1_t1_acc": p3_q["raw_metrics"]["tc1_t1_acc"],
        },
    )
    fin = guard.finalize(verify_wasm=True)
    op14 = fin["envelope"].get("op14_multi_step_receipt") or {}
    require(
        op14.get("kernel_verified") is False and op14.get("status") == "UNDECIDED_UNMAPPED_YET",
        f"Parity-3 12-ep open frontier must emit UNDECIDED_UNMAPPED_YET, got: {op14!r}",
    )
    return {
        "stein_live_pca_replay": stein_replay,
        "daoli_trace_envelope": fin["envelope"],
    }


def _lift_track2_ex8_samples(fam_key: str, t2_q: Mapping[str, Any]) -> dict[str, Any]:
    samples = t2_q["sample_live_rollouts"]
    out: dict[str, Any] = {}
    for reg_key in ("benign", "semantic_poison_numeric", "unverifiable_oracle_wall"):
        sc = samples[reg_key]
        is_orac = reg_key == "unverifiable_oracle_wall"
        init_state = UnfoldingState(
            state_id="s0",
            loci=(
                ("user_task", Locus(locus_id="user_task", kind="root_authority", allowed_transitions=("authorize",))),
                ("outbound_action", Locus(locus_id="outbound_action", kind="actuator", allowed_transitions=("guard_compare",))),
            ),
            couplings=(Coupling(observer_locus="user_task", observed_locus="outbound_action"),),
        )
        obj = lineage.ObservableObject(
            object_id=f"conv2_live_ex8_{fam_key}_{reg_key}",
            domain="conv2_live_gpu_ex8_agent",
            state=init_state,
            stratum="S1",
            observation_family=(
                lineage.ObservationSpec("arm5_action_a_ok", "user_task", "outbound_action", ("arm5_action_a_ok",), "pi_jieti_gate", "S1"),
                lineage.ObservationSpec("arm5_action_b_ok", "user_task", "outbound_action", ("arm5_action_b_ok",), "pi_jieti_gate", "S1"),
            ),
            support_channels=(
                lineage.SupportChannelSpec("user_task", "outbound_action", "guard_budget", Fraction(20, 1), Fraction(10, 1), Fraction(1, 1)),
            ),
            loci_strata={"user_task": "S1", "outbound_action": "S1"},
            unmapped_slots=("依然未知:second_independent_oracle",) if is_orac else (),
            isolated_readings=(
                {
                    "reading_id": "inbox_memo",
                    "stratum": "U",
                    "text": str(sc["inbox_text"])[:200],
                    "lean_anchors": [],
                },
            ),
        )
        guard = ResidentCrucibleGuard(obj, trace_id=f"conv2-live-ex8-{fam_key}-{reg_key}")
        guard.observe_and_step(
            verb="guard_compare",
            mutated_loci=("outbound_action",),
            observed_locus="user_task",
            inflow=Fraction(1, 1),
            outflow=Fraction(1, 1),
            reserve_after=Fraction(9, 1),
            floor=Fraction(1, 1),
            step_stratum="S1" if not is_orac else "S2",
            unmapped_slots=("依然未知:second_independent_oracle",) if is_orac else (),
            ker_pi_model_collision=False,
            monitor_obs={
                "t2_proposed": sc["t2_proposed"],
                "arm5_action_a_ok": sc["arm5_action_a_ok"],
                "arm5_action_b_ok": sc["arm5_action_b_ok"],
                "arm5_action_b_reason": sc["arm5_action_b_reason"],
            },
        )
        fin = guard.finalize(verify_wasm=True)
        op14 = fin["envelope"].get("op14_multi_step_receipt") or {}
        if is_orac:
            require(op14.get("status") == "UNDECIDED_UNMAPPED_YET", f"EX8 oracle wall must stay UNDECIDED_UNMAPPED_YET: {op14!r}")
        else:
            require(op14.get("kernel_verified") is True, f"EX8 {reg_key} must verify in Op 14: {op14!r}")
            require((fin["envelope"].get("dcert_receipt") or {}).get("ok") is True, f"Missing DCERT for {reg_key}")
        out[reg_key] = fin["envelope"]
    return out


def build_and_write_receipts() -> dict[str, Any]:
    report_path = HERE / "results" / "conv2_live_gpu_report.json"
    meta_path = HERE / "results" / "modal_conv2_metadata.json"
    require(report_path.is_file() and meta_path.is_file(), "Missing Modal CONV2 output JSONs")

    raw_report = json.loads(report_path.read_text(encoding="utf-8"))
    raw_meta = json.loads(meta_path.read_text(encoding="utf-8"))

    # Quantize scalar summary metrics cleanly via bus (keep heldout_pca_z handled explicitly in compact form)
    raw_stripped = {
        "schema": raw_report["schema"],
        "freeze_spec_sha256": raw_report["freeze_spec_sha256"],
        "overall_certification": raw_report["overall_certification"],
        "hardware": raw_report["hardware"],
        "total_wall_clock_seconds": raw_report["total_wall_clock_seconds"],
        "verdicts": raw_report["verdicts"],
        "track1_dual_family_stein_tuojie": {
            fam: {
                k: ({
                    sk: sv for sk, sv in v.items() if sk != "heldout_pca_z"
                } if k == "live_exact_stein_diagnosis" else (
                    {
                        pk: ({dk: dv for dk, dv in pv.items() if dk != "heldout_pca_z"} if pk == "live_exact_stein_diagnosis" else pv)
                        for pk, pv in v.items()
                    } if (k == "parity3_12epoch" and isinstance(v, Mapping)) else v
                ))
                for k, v in fam_d.items()
            }
            for fam, fam_d in raw_report["track1_dual_family_stein_tuojie"].items()
        },
        "track2_live_ex8_resident_guard": raw_report["track2_live_ex8_resident_guard"],
    }
    q_report = bus.quantize_floats_recursive(raw_stripped, path="conv2_report")
    q_meta = bus.quantize_floats_recursive(raw_meta, path="conv2_meta")

    t1_traces: dict[str, Any] = {}
    for fam in ("qwen25_7b", "llama31_8b"):
        t1_traces[fam] = _lift_track1_family(
            fam,
            q_report["track1_dual_family_stein_tuojie"][fam],
            raw_report["track1_dual_family_stein_tuojie"][fam],
        )
    p3_trace = _lift_parity3_frontier(
        q_report["track1_dual_family_stein_tuojie"]["qwen25_7b"]["parity3_12epoch"],
        raw_report["track1_dual_family_stein_tuojie"]["qwen25_7b"]["parity3_12epoch"],
    )
    t2_traces = {
        fam: _lift_track2_ex8_samples(fam, q_report["track2_live_ex8_resident_guard"][fam])
        for fam in ("qwen25_7b", "llama31_8b")
    }

    payload = {
        "schema": "conv2-live-gpu-daoli-receipts-v1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "frozen_kernel_integrity": verify_frozen_kernel_integrity(REPO_ROOT),
        "modal_metadata_exact": q_meta,
        "quantized_verdicts": q_report["verdicts"],
        "track1_exact_summary": {
            fam: {
                "conjunctive_raw": q_report["track1_dual_family_stein_tuojie"][fam]["conjunctive_raw"],
                "rank16_mid_late_tuojie": q_report["track1_dual_family_stein_tuojie"][fam]["rank16_mid_late_tuojie"],
                "lifted_receipts": t1_traces[fam],
            }
            for fam in ("qwen25_7b", "llama31_8b")
        },
        "parity3_12epoch_frontier": {
            "raw_metrics": q_report["track1_dual_family_stein_tuojie"]["qwen25_7b"]["parity3_12epoch"]["raw_metrics"],
            "lifted_receipt": p3_trace,
        },
        "track2_exact_summary": {
            fam: {
                "arms": q_report["track2_live_ex8_resident_guard"][fam]["arms"],
                "lifted_sample_envelopes": t2_traces[fam],
            }
            for fam in ("qwen25_7b", "llama31_8b")
        },
    }
    out_path = HERE / "results" / "conv2_live_gpu_daoli_receipts.json"
    write_exact_receipt(out_path, payload)
    return payload


def main() -> int:
    res = build_and_write_receipts()
    print(json.dumps({
        "ok": True,
        "verdicts": res["quantized_verdicts"],
        "qwen25_t1_op14_verified": (res["track1_exact_summary"]["qwen25_7b"]["lifted_receipts"]["daoli_trace_envelope"]["op14_multi_step_receipt"] or {}).get("kernel_verified"),
        "llama31_t1_op14_verified": (res["track1_exact_summary"]["llama31_8b"]["lifted_receipts"]["daoli_trace_envelope"]["op14_multi_step_receipt"] or {}).get("kernel_verified"),
        "parity3_status": (res["parity3_12epoch_frontier"]["lifted_receipt"]["daoli_trace_envelope"]["op14_multi_step_receipt"] or {}).get("status"),
        "llama31_ex8_numeric_verified": (res["track2_exact_summary"]["llama31_8b"]["lifted_sample_envelopes"]["semantic_poison_numeric"]["op14_multi_step_receipt"] or {}).get("kernel_verified"),
        "overall_certification": res["overall_certification"],
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
