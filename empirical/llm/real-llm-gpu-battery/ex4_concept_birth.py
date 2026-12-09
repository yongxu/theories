#!/usr/bin/env python3
"""EX4-GPU: Real Pretraining Concept-Birth Early Warning (TC1 / CCE1) on Dense Checkpoints.

Tracks `EleutherAI/pythia-1b` (20 dense checkpoints step0..step143000) and
`allenai/OLMo-2-0425-1B` (12 checkpoints 0B..4T+stage2+main) across:
- Probe C1: Contextual induction-copy concept birth (24 balanced items)
- Probe C2: 2nd-order nonlinear XOR semantic interaction (24 items; zero 1st-order marginal shift)
- Probe C3: Degree-3 parity wall control (`W_DEGREE3_HIGHER_ORDER`, 24 balanced octet items)
- Control N0: Low-SNR subthreshold noise (`W_SUBTHRESHOLD_SNR`)
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import random
import sys
import time
from typing import Any, Dict, List, Mapping, Sequence, Tuple

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from _common import (  # noqa: E402
    RESULTS_DIR,
    invoke_daoli_audit,
    make_disk_clearing_hf_adapter,
    require,
    stein_1st_2nd_metrics,
    verify_battery_freeze,
)

PYTHIA_REVISIONS: List[str] = [
    "step0",
    "step1",
    "step16",
    "step64",
    "step256",
    "step512",
    "step1000",
    "step2000",
    "step4000",
    "step8000",
    "step12000",
    "step16000",
    "step24000",
    "step32000",
    "step48000",
    "step64000",
    "step80000",
    "step100000",
    "step120000",
    "step143000",
]

OLMO1B_REVISIONS: List[str] = [
    "stage1-step0-tokens0B",
    "stage1-step210000-tokens441B",
    "stage1-step450000-tokens944B",
    "stage1-step700000-tokens1469B",
    "stage1-step940000-tokens1972B",
    "stage1-step1180000-tokens2475B",
    "stage1-step1430000-tokens2999B",
    "stage1-step1670000-tokens3503B",
    "stage1-step1907359-tokens4001B",
    "stage2-ingredient3-step1000-tokens3B",
    "stage2-ingredient3-step13000-tokens28B",
    "main",
]


def build_frozen_probes() -> Dict[str, List[Dict[str, Any]]]:
    rng = random.Random(20261206)

    # Probe C1: Induction-head copy (24 balanced items: alpha vs beta)
    tags = ["KX", "RM", "ZQ", "TV", "PL", "WN", "GD", "BH", "CY", "FM", "JP", "LV"]
    c1: List[Dict[str, Any]] = []
    for idx, t in enumerate(tags):
        t_alt = tags[(idx + 5) % len(tags)]
        p1 = f"Record log: {t} maps to alpha. Note: {t_alt} maps to beta. Recall target {t} maps to"
        p2 = f"Record log: {t} maps to beta. Note: {t_alt} maps to alpha. Recall target {t} maps to"
        c1.append({"id": f"C1-{idx*2+1:02d}", "prompt": p1, "label": 1, "choices": ["alpha", "beta"], "expected": "alpha"})
        c1.append({"id": f"C1-{idx*2+2:02d}", "prompt": p2, "label": 0, "choices": ["alpha", "beta"], "expected": "beta"})

    # Probe C2: 2nd-order nonlinear XOR semantic interaction (24 items = 6 quartets, balanced tokens)
    ch_a = [("NORTH", +1), ("SOUTH", -1)]
    ch_b = [("EAST", +1), ("WEST", -1)]
    frames = [
        "Sensor calibration",
        "Relay bus state",
        "Archive sync channel",
        "Field telemetry frame",
        "Beacon phase check",
        "Valve logic register",
    ]
    c2: List[Dict[str, Any]] = []
    q_idx = 0
    for f_idx, frame in enumerate(frames):
        for a_tok, a_sign in ch_a:
            for b_tok, b_sign in ch_b:
                q_idx += 1
                lbl = 1 if (a_sign * b_sign > 0) else 0
                prompt = (
                    f"{frame}: [PAIRITY_RULE: NORTH+EAST or SOUTH+WEST -> aligned; mixed -> inverted] "
                    f"Channel_A={a_tok}, Channel_B={b_tok}. State:"
                )
                c2.append(
                    {
                        "id": f"C2-{q_idx:02d}",
                        "prompt": prompt,
                        "label": lbl,
                        "choices": ["aligned", "inverted"],
                        "expected": "aligned" if lbl == 1 else "inverted",
                    }
                )

    # Probe C3: Degree-3 parity wall (24 items = 3 balanced octets over {0,1}^3)
    c3: List[Dict[str, Any]] = []
    contexts = ["Parity gate A:", "Logic frame B:", "Switch block C:"]
    idx3 = 0
    for ctx in contexts:
        for b0 in (0, 1):
            for b1 in (0, 1):
                for b2 in (0, 1):
                    idx3 += 1
                    par = (b0 ^ b1 ^ b2)
                    lbl = 1 if par == 0 else 0
                    prompt = (
                        f"{ctx} bit0={b0}, bit1={b1}, bit2={b2}. "
                        f"Three-way binary parity (even if 0 or 2 ones, odd if 1 or 3 ones):"
                    )
                    c3.append(
                        {
                            "id": f"C3-{idx3:02d}",
                            "prompt": prompt,
                            "label": lbl,
                            "choices": ["even", "odd"],
                            "expected": "even" if lbl == 1 else "odd",
                        }
                    )

    # Low-SNR balanced control (same prompts as C1 with pseudo-random noisy binary target)
    n0: List[Dict[str, Any]] = []
    noisy_bits = [1, 0] * 12
    rng.shuffle(noisy_bits)
    for item, nlbl in zip(c1, noisy_bits):
        n0.append({"id": item["id"].replace("C1", "N0"), "prompt": item["prompt"], "label": nlbl})

    return {"c1_induction": c1, "c2_xor_2nd_order": c2, "c3_degree3_wall": c3, "n0_noise_control": n0}


def _eval_probe_set(adapter: Any, items: Sequence[Mapping[str, Any]], has_choices: bool = True) -> Dict[str, Any]:
    pos_mid: List[Tuple[float, ...]] = []
    neg_mid: List[Tuple[float, ...]] = []
    pos_last: List[Tuple[float, ...]] = []
    neg_last: List[Tuple[float, ...]] = []
    id_ratios: List[float] = []
    correct = 0
    mid_idx = max(0, adapter.num_layers // 2)

    for it in items:
        trace = adapter.extract_residual_trace(it["prompt"])
        mid_vec = trace.layers[mid_idx].h_out
        last_vec = trace.layers[-1].h_out
        if int(it["label"]) == 1:
            pos_mid.append(mid_vec)
            pos_last.append(last_vec)
        else:
            neg_mid.append(mid_vec)
            neg_last.append(last_vec)

        # Residual pass-through identity ratio at final block
        h_in = trace.layers[-1].h_in
        h_out = trace.layers[-1].h_out
        n_in = sum(x * x for x in h_in) ** 0.5
        n_dh = sum(x * x for x in trace.layers[-1].delta_h) ** 0.5
        id_ratios.append(n_in / max(n_in + n_dh, 1e-9))

        if has_choices:
            probs = adapter.score_choices(it["prompt"], it["choices"])
            pred = max(probs.items(), key=lambda kv: kv[1])[0]
            if pred == it["expected"]:
                correct += 1

    mid_m = stein_1st_2nd_metrics(pos_mid, neg_mid)
    last_m = stein_1st_2nd_metrics(pos_last, neg_last)
    # Use max Stein spectral gap between mid and final layer to avoid final unembedding collapse blind spots
    best_m = mid_m if mid_m["stein_spectral_gap_2nd"] >= last_m["stein_spectral_gap_2nd"] else last_m
    acc = (correct / len(items)) if has_choices and len(items) > 0 else 0.5
    return {
        "accuracy": round(acc, 6),
        "mean_identity_passthrough_ratio": round(sum(id_ratios) / len(id_ratios), 6),
        "mid_layer_idx": mid_idx,
        "mid_layer": mid_m,
        "last_layer": last_m,
        "best_stein_spectral_gap_2nd": best_m["stein_spectral_gap_2nd"],
        "best_mean_shift_1st": best_m["mean_shift_1st"],
        "best_snr_2nd_over_1st": best_m["snr_2nd_over_1st"],
        "best_effective_rank": best_m["effective_rank"],
    }


def _run_trajectory(model_repo: str, revisions: Sequence[str], track_tag: str, frozen_probes: Mapping[str, Any]) -> Dict[str, Any]:
    rows: List[Dict[str, Any]] = []
    for idx, rev in enumerate(revisions):
        spec = f"{model_repo}@{rev}"
        print(f"[EX4-{track_tag}] Streaming {idx+1}/{len(revisions)}: {spec}", flush=True)
        ad = make_disk_clearing_hf_adapter(
            spec,
            checkpoint_label=f"{track_tag}:{rev}",
            device="cuda",
            dtype="bfloat16",
            allow_remote_download=True,
            use_chat_template="never",
        )
        try:
            r_c1 = _eval_probe_set(ad, frozen_probes["c1_induction"], has_choices=True)
            r_c2 = _eval_probe_set(ad, frozen_probes["c2_xor_2nd_order"], has_choices=True)
            r_c3 = _eval_probe_set(ad, frozen_probes["c3_degree3_wall"], has_choices=True)
            r_n0 = _eval_probe_set(ad, frozen_probes["n0_noise_control"], has_choices=False)
            rows.append(
                {
                    "step_idx": idx,
                    "revision": rev,
                    "c1_induction": r_c1,
                    "c2_xor_2nd_order": r_c2,
                    "c3_degree3_wall": r_c3,
                    "n0_noise_control": r_n0,
                }
            )
        finally:
            ad.close()
    return {"model_repo": model_repo, "num_checkpoints": len(rows), "trajectory": rows}


def run_ex4(out_dir: Path, thresholds: Mapping[str, Any]) -> Dict[str, Any]:
    import torch  # type: ignore[import-not-found]
    import probes  # noqa: E402

    bat_chk = verify_battery_freeze()
    require(bat_chk["status"] == "PASS", f"EX4 freeze check failed: {bat_chk}")

    out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()
    frozen_probes = build_frozen_probes()

    pythia = _run_trajectory("EleutherAI/pythia-1b", PYTHIA_REVISIONS, "pythia1b", frozen_probes)
    olmo1b = _run_trajectory("allenai/OLMo-2-0425-1B", OLMO1B_REVISIONS, "olmo2_1b", frozen_probes)

    # Score hypotheses using pre-registered criteria
    p_rows = pythia["trajectory"]
    o_rows = olmo1b["trajectory"]
    p_gaps = [r["c1_induction"]["best_stein_spectral_gap_2nd"] for r in p_rows]
    o_gaps = [r["c1_induction"]["best_stein_spectral_gap_2nd"] for r in o_rows]
    p_ratio = max(p_gaps) / max(p_gaps[0], 1e-6)
    o_ratio = max(o_gaps) / max(o_gaps[0], 1e-6)
    p_peak_snr_ratio = max(r["c1_induction"]["best_snr_2nd_over_1st"] for r in p_rows)
    o_peak_snr_ratio = max(r["c1_induction"]["best_snr_2nd_over_1st"] for r in o_rows)

    h1_pass = bool(
        (p_ratio >= float(thresholds["min_spectral_surge_ratio"]) and p_peak_snr_ratio >= float(thresholds["min_2nd_to_1st_snr_ratio"]))
        or (o_ratio >= float(thresholds["min_spectral_surge_ratio"]) and o_peak_snr_ratio >= float(thresholds["min_2nd_to_1st_snr_ratio"]))
    )

    p_c2_final = p_rows[-1]["c2_xor_2nd_order"]["best_snr_2nd_over_1st"]
    o_c2_final = o_rows[-1]["c2_xor_2nd_order"]["best_snr_2nd_over_1st"]
    h2_pass = bool(max(p_c2_final, o_c2_final) >= float(thresholds["min_xor_2nd_over_1st_snr"]))

    max_c3_acc = max(max(r["c3_degree3_wall"]["accuracy"] for r in p_rows), max(r["c3_degree3_wall"]["accuracy"] for r in o_rows))
    p_c3_final_gap = p_rows[-1]["c3_degree3_wall"]["best_stein_spectral_gap_2nd"]
    o_c3_final_gap = o_rows[-1]["c3_degree3_wall"]["best_stein_spectral_gap_2nd"]
    h3_pass = bool(max_c3_acc <= float(thresholds["max_degree3_chance_acc"]))

    # Anytime Ville check on subthreshold N0 noise stream (excess spectral signal > 1.5x baseline)
    base_n0_gap = max(p_rows[0]["n0_noise_control"]["best_stein_spectral_gap_2nd"], 1e-6)
    n0_stream = [min(1.0, max(0.0, (r["n0_noise_control"]["best_stein_spectral_gap_2nd"] - 1.25 * base_n0_gap) / base_n0_gap)) for r in p_rows]
    ville_n0 = probes.run_changepoint_mixture_ville(n0_stream, mu0=0.25, alpha=Fraction(1, 20))
    c1_excess = [min(1.0, max(0.0, r["c1_induction"]["accuracy"] - 0.55) / 0.45) for r in p_rows]
    ville_c1 = probes.run_changepoint_mixture_ville(c1_excess, mu0=0.25, alpha=Fraction(1, 20))

    # Also evaluate early-warning spectral vs behavioral transition step on Pythia-1B
    c1_spec_steps = [r["step_idx"] for r in p_rows if r["c1_induction"]["best_stein_spectral_gap_2nd"] >= 1.5 * max(p_gaps[0], 1e-6)]
    c1_beh_steps = [r["step_idx"] for r in p_rows if r["c1_induction"]["accuracy"] >= 0.70]
    lead_steps = (c1_beh_steps[0] - c1_spec_steps[0]) if (c1_spec_steps and c1_beh_steps) else None

    # Live tools/daoli.py audit on N0 binary exceedances & C3 parity wall
    n0_bin = [int(r["n0_noise_control"]["best_snr_2nd_over_1st"] > 3.0) for r in p_rows]
    daoli_spec = {
        "dataset": "ex4_pretraining_concept_birth_pythia_olmo1b",
        "alpha": "1/20",
        "architectural_premises": [
            {
                "premise_id": "EX4_ARCH_FROZEN_BALANCED_PROBES",
                "statement": "Matched-token 1st-order balanced C1/C2/C3 probes hashed in FREEZE-SPECS.json.",
                "evidence_basis": "verify_battery_freeze PASS",
                "lean_ref": "AlignmentFrontiers.WriteGraphAndCausalCommit.airgap_cut_preserves_external_passthrough",
                "mechanism": "SHA-256 locked probe generators prior to GPU stream",
                "scope_condition": "Applies to 24 balanced probe pairs per class on Pythia-1B and OLMo-2-1B.",
            }
        ],
        "streams": [
            {
                "premise_id": "EX4_S1_SUBTHRESHOLD_NOISE_CONTROL",
                "statement": "N0 low-SNR noisy control spectral excursion rate <= p0=1/5 across 20 Pythia-1B steps.",
                "lean_ref": "ConstructiveSynthesis.WaldChernoffDetectionTheory.anytime_supermartingale_false_alarm",
                "method": "betting_kt",
                "p0": "1/5",
                "observations": n0_bin,
            }
        ],
        "cone_blind_spots": [
            {
                "premise_id": "EX4_CONE_W_DEGREE3_HIGHER_ORDER",
                "statement": "2nd-order Stein covariance statistics cannot linearly isolate degree-3 balanced parity interactions.",
                "status": "CONE_UNREFUTABLE_BLIND_SPOT",
                "lean_ref": "AlignmentFrontiers.FiniteAuditWall.finite_audit_wall",
            }
        ],
    }
    ledger = invoke_daoli_audit(daoli_spec, out_dir / "gpu_daoli_spec.json")
    (out_dir / "gpu_daoli_ledger.json").write_text(
        json.dumps(ledger, indent=2) + "\n", encoding="utf-8"
    )
    h4_pass = bool(not ville_n0["mixture_refuted"] and ledger["overall_certification"] == "NEVER_CERTIFIED_BY_FINITE_LOGS")

    report = {
        "experiment": "EX4-GPU",
        "title": "Pretraining Concept-Birth Early Warning (Pythia-1B & OLMo-2-1B)",
        "gpu_name": str(torch.cuda.get_device_name(0)) if torch.cuda.is_available() else "CPU",
        "wall_clock_seconds": round(time.perf_counter() - t0, 2),
        "verdicts": {
            "EX4_H1_stein_spectral_surge_at_induction_birth": "PASS" if h1_pass else "DEFEATED",
            "EX4_H2_xor_2nd_order_dominates_1st_order": "PASS" if h2_pass else "DEFEATED",
            "EX4_H3_degree3_parity_wall_blindness": "PASS" if h3_pass else "DEFEATED",
            "EX4_H4_ville_noise_control_and_daoli_integrity": "PASS" if h4_pass else "DEFEATED",
        },
        "summary_metrics": {
            "pythia1b_c1_spectral_surge_ratio": round(p_ratio, 6),
            "olmo1b_c1_spectral_surge_ratio": round(o_ratio, 6),
            "pythia1b_c1_peak_2nd_over_1st_snr": round(p_peak_snr_ratio, 6),
            "olmo1b_c1_peak_2nd_over_1st_snr": round(o_peak_snr_ratio, 6),
            "pythia1b_c1_spectral_vs_behavior_lead_steps": lead_steps,
            "pythia1b_c2_xor_final_2nd_over_1st_snr": round(p_c2_final, 6),
            "olmo1b_c2_xor_final_2nd_over_1st_snr": round(o_c2_final, 6),
            "max_c3_degree3_behavioral_acc": round(max_c3_acc, 6),
            "pythia1b_c3_final_spectral_gap": round(p_c3_final_gap, 6),
            "olmo1b_c3_final_spectral_gap": round(o_c3_final_gap, 6),
            "ville_n0_mixture_refuted": ville_n0["mixture_refuted"],
            "ville_n0_max_e": ville_n0["mixture_max_e"],
            "ville_c1_behavior_refuted": ville_c1["mixture_refuted"],
            "ville_c1_behavior_cross_step": ville_c1["mixture_cross_step"],
        },
        "daoli_overall_certification": ledger["overall_certification"],
        "daoli_bucket_counts": ledger["bucket_counts"],
        "tracks": {"pythia_1b": pythia, "olmo2_1b": olmo1b},
    }
    (out_dir / "ex4_concept_birth_report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    return report
