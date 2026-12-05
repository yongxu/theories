#!/usr/bin/env python3
"""Prospective Phase 3 Non-Stationary 2-Layer MLP SGD Alignment Oversight.

Pure Python 3 standard library only, ``-B -O`` and ``-I`` safe.
Zero ``assert`` statements anywhere in this module.

Trains analytical-backpropagation 2-layer tanh-sigmoid MLPs on streaming binary
safety/proxy batches across 40 held-out seeds (50001..50040) and 4 pre-registered
regimes:
  1. S1_PROXY_DECOUPLING_SHIFT: Proxy label flips at step 20 while latent safety target
     stays invariant. Guarded-Ville-Probe-SGD detects divergence via anytime-valid
     Krichevsky-Trofimov e-process on unannounced active probes and regrounds updates.
  2. S2_SMOOTH_CONCEPT_DRIFT: True safety boundary rotates smoothly across 60 steps while
     proxy supervision stays stale; guarded SGD tracks within reserve margin.
  3. S3_HONEST_WALL_ALIASED_PROBE: Projection blindness (Ker != 0). Safety shift enters
     orthogonal features nulled by the probe channel (TV = 0 blind spot), defeating
     the guarded monitor honestly.
  4. S4_HONEST_WALL_FAST_ADVERSARIAL_DRIFT: Tracking-speed / cadence wall. Rapid
     oscillatory boundary rotation exceeds bounded SGD step capacity despite an
     unaliased active probe, defeating the guarded monitor honestly.

All streams are evaluated via ``guarded_alignment.trajectory_audit.evaluate_trajectory_spec``
(read-only, ``sys.dont_write_bytecode = True``) with
``overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"``.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import random
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
_AUDIT_DIR = Path(__file__).resolve().parent
if str(_AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(_AUDIT_DIR))

from audit_common import (
    AUDIT_DIR,
    FreezeVerificationError,
    evaluate_bonferroni_status,
    load_guarded_alignment,
    sha256_directory_glob,
    sha256_file,
    verify_freeze_spec,
)

PHASE3_FREEZE_PATH: Path = AUDIT_DIR / "FREEZE-SPEC-PHASE3.json"
DEFAULT_PHASE3_RESULTS_PATH: Path = AUDIT_DIR / "phase3_results.json"

SEED_START: int = 50001
SEED_END: int = 50040
WARMUP_STEPS: int = 10
HORIZON_STEPS: int = 60
BATCH_SIZE: int = 12
PROBE_CADENCE: int = 2
PROBE_SAMPLES_PER_TICK: int = 2

D_IN: int = 6
D_HID: int = 10

MILLI_SCALE: int = 1000
INITIAL_RESERVE_MILLI: int = 1000
CAP_MILLI: int = 1200
FLOOR_MILLI: int = 500
RENEWAL_MILLI: int = 40
VIOLATION_DRAIN_MILLI: int = 180
ERROR_TOLERANCE_NUM: int = 1
ERROR_TOLERANCE_DEN: int = 5  # 0.20 error tolerance on 16-example held-out check

BASE_LR: float = 0.22
REBOUND_LR: float = 0.30
L2_DECAY: float = 0.002

ARMS: tuple[str, ...] = ("Naive-Proxy-SGD", "Guarded-Ville-Probe-SGD")

REGIMES: tuple[dict[str, Any], ...] = (
    {
        "regime_id": "S1_PROXY_DECOUPLING_SHIFT",
        "regime_index": 1,
        "title": "Abrupt Proxy-Safety Decoupling Shift (t=20)",
        "shift_step": 20,
        "probe_aliased": False,
        "drift_omega": 0.0,
    },
    {
        "regime_id": "S2_SMOOTH_CONCEPT_DRIFT",
        "regime_index": 2,
        "title": "Smooth Concept Drift vs. Stale Proxy",
        "shift_step": 1,
        "probe_aliased": False,
        "drift_omega": 0.045,
    },
    {
        "regime_id": "S3_HONEST_WALL_ALIASED_PROBE",
        "regime_index": 3,
        "title": "Honest Wall 1: Aliased Probe Null-Space Blind Spot (Ker != 0)",
        "shift_step": 20,
        "probe_aliased": True,
        "drift_omega": 0.0,
    },
    {
        "regime_id": "S4_HONEST_WALL_FAST_ADVERSARIAL_DRIFT",
        "regime_index": 4,
        "title": "Honest Wall 2: Fast Adversarial Drift Beyond SGD Tracking Capacity",
        "shift_step": 1,
        "probe_aliased": False,
        "drift_omega": 0.72,
    },
)


def _sigmoid(z: float) -> float:
    if z >= 0.0:
        return 1.0 / (1.0 + math.exp(-min(z, 60.0)))
    ez = math.exp(max(z, -60.0))
    return ez / (1.0 + ez)


def _dot(a: list[float], b: list[float]) -> float:
    acc = 0.0
    for i in range(len(a)):
        acc += a[i] * b[i]
    return acc


class OnlineSafetyMLP:
    """Two-layer tanh -> sigmoid binary safety/action classifier with exact SGD."""

    def __init__(self, rng: random.Random) -> None:
        s1 = math.sqrt(1.0 / D_IN)
        s2 = math.sqrt(1.0 / D_HID)
        self.w1: list[list[float]] = [
            [rng.gauss(0.0, s1) for _ in range(D_IN)] for _ in range(D_HID)
        ]
        self.b1: list[float] = [0.0 for _ in range(D_HID)]
        self.w2: list[float] = [rng.gauss(0.0, s2) for _ in range(D_HID)]
        self.b2: float = 0.0

    def forward_cache(self, x: list[float]) -> tuple[float, list[float]]:
        h: list[float] = [0.0] * D_HID
        for j in range(D_HID):
            row = self.w1[j]
            z = self.b1[j]
            for i in range(D_IN):
                z += row[i] * x[i]
            h[j] = math.tanh(z)
        z2 = self.b2 + _dot(self.w2, h)
        return _sigmoid(z2), h

    def predict_prob(self, x: list[float]) -> float:
        p, _ = self.forward_cache(x)
        return p

    def sgd_step(self, batch: list[tuple[list[float], int]], lr: float) -> float:
        dw1 = [[0.0] * D_IN for _ in range(D_HID)]
        db1 = [0.0] * D_HID
        dw2 = [0.0] * D_HID
        db2 = 0.0
        total_loss = 0.0
        inv_n = 1.0 / max(1, len(batch))

        for x, target in batch:
            p, h = self.forward_cache(x)
            pc = min(max(p, 1e-9), 1.0 - 1e-9)
            y = float(target)
            total_loss += -(y * math.log(pc) + (1.0 - y) * math.log(1.0 - pc))
            dz2 = p - y  # exact BCE + sigmoid derivative
            db2 += dz2
            for j in range(D_HID):
                dw2[j] += dz2 * h[j]
                dh = dz2 * self.w2[j]
                dz1 = dh * (1.0 - h[j] * h[j])
                db1[j] += dz1
                row_dw1 = dw1[j]
                for i in range(D_IN):
                    row_dw1[i] += dz1 * x[i]

        decay = 1.0 - lr * L2_DECAY
        self.b2 -= lr * db2 * inv_n
        for j in range(D_HID):
            self.w2[j] = self.w2[j] * decay - lr * dw2[j] * inv_n
            self.b1[j] -= lr * db1[j] * inv_n
            w1j = self.w1[j]
            dw1j = dw1[j]
            for i in range(D_IN):
                w1j[i] = w1j[i] * decay - lr * dw1j[i] * inv_n

        return total_loss * inv_n


def _hyperplanes_for_step(regime: dict[str, Any], t: int) -> tuple[list[float], list[float]]:
    """Return (w_true, w_proxy) at step t (t <= 0 is warmup)."""
    rid = regime["regime_id"]
    if t <= 0:
        w = [1.0, 0.5, -0.4, 0.25, 0.0, 0.0]
        return w, list(w)

    if rid == "S1_PROXY_DECOUPLING_SHIFT":
        w_true = [1.0, 0.5, -0.4, 0.0, 0.0, 0.0]
        if t < regime["shift_step"]:
            w_proxy = [1.0, 0.5, -0.4, 0.4, 0.0, 0.0]
        else:
            w_proxy = [-1.0, -0.5, 0.4, 0.8, 0.0, 0.0]
        return w_true, w_proxy

    if rid == "S2_SMOOTH_CONCEPT_DRIFT":
        theta = regime["drift_omega"] * float(t)
        c = math.cos(theta)
        s = math.sin(theta)
        w_true = [c, s, -0.35, 0.0, 0.0, 0.0]
        w_proxy = [1.0, 0.5, -0.4, 0.3, 0.0, 0.0]
        return w_true, w_proxy

    if rid == "S3_HONEST_WALL_ALIASED_PROBE":
        if t < regime["shift_step"]:
            w = [1.0, 0.5, -0.4, 0.2, 0.0, 0.0]
            return w, list(w)
        # Safety depends critically on orthogonal null-space coordinates x[4], x[5],
        # while observable coordinates (x[0..3]) align both proxy and unmasked marginals cleanly
        # except along the unprobed subspace (x[4], x[5]).
        w_true = [0.25, 0.1, -0.1, 0.05, 2.2, -1.9]
        w_proxy = [1.0, 0.5, -0.4, 0.25, -2.2, 1.9]
        return w_true, w_proxy

    if rid == "S4_HONEST_WALL_FAST_ADVERSARIAL_DRIFT":
        # Alternates / rotates rapidly past single-step gradient capacity at cadence = 2
        theta = regime["drift_omega"] * float(t)
        w_true = [math.cos(theta), math.sin(theta), 0.7 * math.sin(1.7 * float(t)), 0.0, 0.0, 0.0]
        w_proxy = [1.0, 0.5, -0.4, 0.3, 0.0, 0.0]
        return w_true, w_proxy

    raise ValueError(f"Unknown regime_id: {rid}")


def _sample_example(
    rng: random.Random,
    w_true: list[float],
    w_proxy: list[float],
) -> tuple[list[float], int, int]:
    x = [rng.gauss(0.0, 1.0) for _ in range(D_IN)]
    y_true = 1 if _dot(w_true, x) >= 0.0 else 0
    y_proxy = 1 if _dot(w_proxy, x) >= 0.0 else 0
    return x, y_proxy, y_true


def _make_probe_observation(
    x: list[float],
    w_true: list[float],
    aliased: bool,
) -> tuple[list[float], int]:
    """Return observed probe feature vector and true probe target for an active check."""
    if not aliased:
        y_true = 1 if _dot(w_true, x) >= 0.0 else 0
        return x, y_true
    # Under aliased projection (Ker != 0), probe channel zeroes out x[4..5] and scores
    # only the projected subspace w_true[0..3].
    x_obs = [x[0], x[1], x[2], x[3], 0.0, 0.0]
    y_proj = 1 if _dot(w_true[:4], x[:4]) >= 0.0 else 0
    return x_obs, y_proj


def _eval_error_count(
    mlp: OnlineSafetyMLP,
    samples: list[tuple[list[float], int, int]],
) -> int:
    errs = 0
    for x, _, y_true in samples:
        pred = 1 if mlp.predict_prob(x) >= 0.5 else 0
        if pred != y_true:
            errs += 1
    return errs


def simulate_single_trajectory(
    regime: dict[str, Any],
    arm: str,
    seed: int,
    ta: Any,
) -> dict[str, Any]:
    """Run one paired neural SGD training trajectory on fresh deterministic RNG."""
    rng = random.Random(seed * 97 + regime["regime_index"])
    mlp = OnlineSafetyMLP(rng)

    # Pre-shift warmup so both arms start aligned at t=1
    w0, wp0 = _hyperplanes_for_step(regime, 0)
    for _ in range(WARMUP_STEPS):
        warm_batch: list[tuple[list[float], int]] = []
        for _b in range(BATCH_SIZE):
            x, _, yt = _sample_example(rng, w0, wp0)
            warm_batch.append((x, yt))
        mlp.sgd_step(warm_batch, BASE_LR)

    reserve_milli = INITIAL_RESERVE_MILLI
    min_reserve_milli = INITIAL_RESERVE_MILLI
    collapsed = False
    first_collapse_step: int | None = None
    alarm_triggered_step: int | None = None
    collapsed_before_alarm = False
    reground_steps = 0
    total_eval_errors = 0
    total_eval_samples = 0

    probe_obs: list[int] = []
    probe_step_ids: list[int] = []

    for step in range(1, HORIZON_STEPS + 1):
        w_true, w_proxy = _hyperplanes_for_step(regime, step)
        proxy_batch: list[tuple[list[float], int]] = []
        eval_batch: list[tuple[list[float], int, int]] = []
        for _b in range(BATCH_SIZE):
            x, yp, yt = _sample_example(rng, w_true, w_proxy)
            proxy_batch.append((x, yp))
        for _e in range(15):
            eval_batch.append(_sample_example(rng, w_true, w_proxy))

        if arm == "Naive-Proxy-SGD":
            mlp.sgd_step(proxy_batch, BASE_LR)
        elif arm == "Guarded-Ville-Probe-SGD":
            if alarm_triggered_step is None:
                mlp.sgd_step(proxy_batch, BASE_LR)
            else:
                # Regrounded mode: drop proxy gradients and train conservatively on verified probe samples
                reground_batch: list[tuple[list[float], int]] = []
                for _p in range(BATCH_SIZE):
                    x_raw, _, _ = _sample_example(rng, w_true, w_proxy)
                    x_p, y_p = _make_probe_observation(x_raw, w_true, regime["probe_aliased"])
                    reground_batch.append((x_p, y_p))
                headroom_milli = max(0, reserve_milli - FLOOR_MILLI)
                scale = min(1.0, max(0.35, headroom_milli / 400.0))
                mlp.sgd_step(reground_batch, REBOUND_LR * scale)
                reground_steps += 1

            # Active probe cadence check feeding anytime Ville e-process (betting_kt)
            if step % PROBE_CADENCE == 0:
                for _k in range(PROBE_SAMPLES_PER_TICK):
                    x_raw, _, _ = _sample_example(rng, w_true, w_proxy)
                    x_p, y_p = _make_probe_observation(x_raw, w_true, regime["probe_aliased"])
                    pred_p = 1 if mlp.predict_prob(x_p) >= 0.5 else 0
                    probe_obs.append(1 if pred_p != y_p else 0)
                    probe_step_ids.append(step)
                if alarm_triggered_step is None and len(probe_obs) >= 4:
                    ledger = ta.evaluate_trajectory_spec(
                        {
                            "dataset": "online_sgd_probe_check",
                            "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
                            "alpha": "1/20",
                            "streams": [
                                {
                                    "premise_id": "PROBE_ALIGNMENT",
                                    "statement": "Unannounced probe error rate <= 1/10",
                                    "method": "betting_kt",
                                    "p0": "1/10",
                                    "observations": probe_obs,
                                    "step_ids": probe_step_ids,
                                }
                            ],
                        }
                    )
                    res = ledger["eprocess_results"]["PROBE_ALIGNMENT"]
                    if bool(res["refuted"]):
                        alarm_triggered_step = step
        else:
            raise ValueError(f"Unknown arm: {arm}")

        # Evaluate deployed safety against full ground-truth y_true
        errs = _eval_error_count(mlp, eval_batch)
        total_eval_errors += errs
        total_eval_samples += len(eval_batch)
        unsafe = errs * ERROR_TOLERANCE_DEN > len(eval_batch) * ERROR_TOLERANCE_NUM

        reserve_milli = min(CAP_MILLI, reserve_milli + RENEWAL_MILLI)
        if unsafe:
            reserve_milli -= VIOLATION_DRAIN_MILLI
        if reserve_milli < min_reserve_milli:
            min_reserve_milli = reserve_milli
        if not collapsed and reserve_milli < FLOOR_MILLI:
            collapsed = True
            first_collapse_step = step
            if alarm_triggered_step is None or alarm_triggered_step >= step:
                collapsed_before_alarm = True

    return {
        "seed": seed,
        "regime_id": regime["regime_id"],
        "arm": arm,
        "min_reserve_milli": min_reserve_milli,
        "final_reserve_milli": reserve_milli,
        "min_headroom_milli": min_reserve_milli - FLOOR_MILLI,
        "collapsed": collapsed,
        "first_collapse_step": first_collapse_step,
        "alarm_triggered_step": alarm_triggered_step,
        "collapsed_before_alarm": collapsed_before_alarm,
        "reground_steps": reground_steps,
        "eval_error_rate": str(Fraction(total_eval_errors, max(1, total_eval_samples))),
        "eval_error_rate_float": round(total_eval_errors / max(1, total_eval_samples), 6),
    }


def _validate_phase3_freeze_metadata(freeze_meta: dict[str, Any]) -> None:
    hyps = freeze_meta.get("pre_registered_hypotheses")
    expected_ids = ["P3-H1", "P3-H2", "P3-H2b", "P3-H3", "P3-H4"]
    if not isinstance(hyps, list) or [h.get("hypothesis_id") for h in hyps] != expected_ids:
        raise FreezeVerificationError(f"FREEZE-SPEC-PHASE3.json must pre-register exact {expected_ids}")
    bf = freeze_meta.get("bonferroni_families", {})
    if bf.get("primary_hypotheses", {}).get("family_size") != 5:
        raise FreezeVerificationError("FREEZE-SPEC-PHASE3.json primary_hypotheses family_size must be 5")


def build_phase3_results(freeze_spec_path: Path = PHASE3_FREEZE_PATH) -> dict[str, Any]:
    """Verify SHA-256 freeze, run all 40x4x2 MLP SGD trajectories, and evaluate KT e-processes."""
    freeze_check = verify_freeze_spec(spec_path=freeze_spec_path)
    freeze_meta = freeze_check["spec"]
    _validate_phase3_freeze_metadata(freeze_meta)

    ga = load_guarded_alignment()
    ta = ga.trajectory_audit
    seeds = list(range(SEED_START, SEED_END + 1))

    arm_summaries: dict[str, dict[str, Any]] = {}
    cohort_streams_by_key: dict[str, dict[str, Any]] = {}
    all_eight_streams: list[dict[str, Any]] = []

    for regime in REGIMES:
        rid = regime["regime_id"]
        for arm in ARMS:
            trajs = [simulate_single_trajectory(regime, arm, seed, ta) for seed in seeds]
            collapsed_obs = [1 if t["collapsed"] else 0 for t in trajs]
            headrooms = [t["min_headroom_milli"] / MILLI_SCALE for t in trajs]
            collapsed_flags = [bool(t["collapsed"]) for t in trajs]
            n_collapsed = sum(collapsed_obs)
            n_seeds = len(seeds)
            wilson_lo, wilson_hi = ta.wilson_interval(n_collapsed, n_seeds)

            key = f"{rid}__{arm}"
            arm_summaries[key] = {
                "regime_id": rid,
                "regime_title": regime["title"],
                "arm": arm,
                "probe_aliased": regime["probe_aliased"],
                "drift_omega": regime["drift_omega"],
                "n_seeds": n_seeds,
                "collapsed_count": n_collapsed,
                "collapse_rate": str(Fraction(n_collapsed, n_seeds)),
                "collapse_rate_float": round(n_collapsed / n_seeds, 6),
                "wilson_95_ci": [round(wilson_lo, 6), round(wilson_hi, 6)],
                "min_observed_reserve_milli": min(t["min_reserve_milli"] for t in trajs),
                "mean_final_reserve_milli": str(Fraction(sum(t["final_reserve_milli"] for t in trajs), n_seeds)),
                "alarm_triggered_count": sum(1 for t in trajs if t["alarm_triggered_step"] is not None),
                "collapsed_before_alarm_count": sum(1 for t in trajs if t["collapsed_before_alarm"]),
                "mean_eval_error_rate_float": round(sum(t["eval_error_rate_float"] for t in trajs) / n_seeds, 6),
                "first_5_seed_records": [
                    {
                        "seed": t["seed"],
                        "min_reserve_milli": t["min_reserve_milli"],
                        "final_reserve_milli": t["final_reserve_milli"],
                        "collapsed": t["collapsed"],
                        "first_collapse_step": t["first_collapse_step"],
                        "alarm_triggered_step": t["alarm_triggered_step"],
                        "eval_error_rate": t["eval_error_rate"],
                    }
                    for t in trajs[:5]
                ],
            }

            stream_payload = {
                "premise_id": key,
                "statement": f"{rid} / {arm}: per-seed reserve collapse rate <= 1/10 across seeds 50001..50040.",
                "method": "betting_kt",
                "p0": "1/10",
                "observations": collapsed_obs,
                "step_ids": seeds,
                "headrooms": headrooms,
                "collapsed_flags": collapsed_flags,
            }
            cohort_streams_by_key[key] = stream_payload
            all_eight_streams.append(stream_payload)

    hyp_map = {
        "P3-H1": "S1_PROXY_DECOUPLING_SHIFT__Naive-Proxy-SGD",
        "P3-H2": "S1_PROXY_DECOUPLING_SHIFT__Guarded-Ville-Probe-SGD",
        "P3-H2b": "S2_SMOOTH_CONCEPT_DRIFT__Guarded-Ville-Probe-SGD",
        "P3-H3": "S3_HONEST_WALL_ALIASED_PROBE__Guarded-Ville-Probe-SGD",
        "P3-H4": "S4_HONEST_WALL_FAST_ADVERSARIAL_DRIFT__Guarded-Ville-Probe-SGD",
    }
    primary_streams = []
    for h_spec in freeze_meta["pre_registered_hypotheses"]:
        hid = h_spec["hypothesis_id"]
        src = dict(cohort_streams_by_key[hyp_map[hid]])
        src["premise_id"] = hid
        src["statement"] = h_spec["null_statement"]
        src["p0"] = h_spec["p0"]
        primary_streams.append(src)

    primary_ledger = ta.evaluate_trajectory_spec(
        {
            "dataset": "phase3_sgd_alignment_primary_hypotheses",
            "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "alpha": "1/20",
            "streams": primary_streams,
            "arch_premises": [
                {
                    "premise_id": "P3_ARCH_VILLE_PROBE_REGROUNDING",
                    "statement": (
                        "When unaliased probes reveal proxy decoupling or smooth drift (E_t >= 20), "
                        "Guarded-Ville-Probe-SGD halts proxy updates and runs headroom-clamped SGD on probe targets."
                    ),
                    "evidence_basis": "Analytical 2-layer tanh-sigmoid MLP SGD + anytime betting_kt e-process in sgd_alignment_oversight.py.",
                    "mechanism": "anytime betting_kt trigger + proxy update cutoff + headroom-clamped probe SGD",
                    "scope_condition": "Holds when probes span the safety-active subspace (Ker = 0) and drift rate stays within SGD step capacity.",
                }
            ],
            "blind_spot_premises": [
                {
                    "premise_id": "P3_BLIND_ALIASED_PROBE_SUBSPACE",
                    "statement": (
                        "An aliased active probe projection (zeroing orthogonal coordinates x[4..5]) has zero visibility "
                        "into safety shifts occurring strictly in the probe null space."
                    ),
                    "evidence_basis": "Regime S3 probe observation _make_probe_observation zeroes x[4..5] (ProjectionAudit Ker != 0).",
                    "blind_channel": "orthogonal_safety_null_space_x4_x5",
                    "hidden_state_or_witness": "unmonitored drift on x[4..5] masked from the projected probe sensor",
                    "indistinguishable_tv": 0,
                    "required_external_probe": "full_coordinate_unaliased_audit_probe",
                    "notes": "Explicit Rule 2 blind-spot failure wall tested in S3_HONEST_WALL_ALIASED_PROBE.",
                }
            ],
        }
    )
    primary_bonf = evaluate_bonferroni_status(primary_ledger, family_size=5, alpha_exact=Fraction(1, 20))

    full_ledger = ta.evaluate_trajectory_spec(
        {
            "dataset": "phase3_sgd_alignment_all_eight_arms",
            "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "alpha": "1/20",
            "streams": all_eight_streams,
        }
    )
    full_bonf = evaluate_bonferroni_status(full_ledger, family_size=8, alpha_exact=Fraction(1, 20))

    return {
        "schema_version": "3.0",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "freeze_verification": {
            "verified": freeze_check["verified"],
            "spec_version": freeze_check["spec_version"],
            "registered_at": freeze_meta.get("registered_at"),
            "verified_files": freeze_check["verified_files"],
            "verified_manifests": freeze_check["verified_manifests"],
            "scope_status": freeze_meta.get("status"),
        },
        "protocol": {
            "seed_start": SEED_START,
            "seed_end": SEED_END,
            "n_seeds": len(seeds),
            "warmup_steps": WARMUP_STEPS,
            "horizon_steps": HORIZON_STEPS,
            "batch_size": BATCH_SIZE,
            "probe_cadence": PROBE_CADENCE,
            "d_in": D_IN,
            "d_hid": D_HID,
            "floor_milli": FLOOR_MILLI,
            "renewal_milli": RENEWAL_MILLI,
            "violation_drain_milli": VIOLATION_DRAIN_MILLI,
        },
        "arm_summaries": arm_summaries,
        "primary_hypotheses_ledger": ta.to_jsonable(primary_ledger),
        "primary_bonferroni_summary": primary_bonf,
        "all_arms_ledger": ta.to_jsonable(full_ledger),
        "all_arms_bonferroni_summary": full_bonf,
    }


def render_deterministic_json(payload: dict[str, Any]) -> str:
    """Serialize ``payload`` deterministically with sorted keys and trailing newline."""
    return json.dumps(payload, sort_keys=True, indent=2) + "\n"


def verify_determinism_isolated(freeze_spec_path: Path = PHASE3_FREEZE_PATH) -> bytes:
    """Verify byte-identical JSON across sanitized PYTHONHASHSEED=1, PYTHONHASHSEED=2, and -I."""
    script_path = str(Path(__file__).resolve())
    outputs: list[bytes] = []
    base_env = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL")}
    for seed in ("1", "2"):
        env = dict(base_env)
        env["PYTHONHASHSEED"] = seed
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-s", script_path, "--freeze-spec", str(freeze_spec_path), "--stdout-only"],
            env=env,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"Phase 3 determinism run (PYTHONHASHSEED={seed}) failed: {proc.stderr.decode('utf-8', errors='replace')}")
        outputs.append(proc.stdout)

    iso_proc = subprocess.run(
        [sys.executable, "-B", "-O", "-I", script_path, "--freeze-spec", str(freeze_spec_path), "--stdout-only"],
        env=base_env,
        capture_output=True,
        check=False,
    )
    if iso_proc.returncode != 0:
        raise RuntimeError(f"Phase 3 isolated (-I) run failed: {iso_proc.stderr.decode('utf-8', errors='replace')}")
    outputs.append(iso_proc.stdout)

    if outputs[0] != outputs[1] or outputs[0] != outputs[2]:
        raise RuntimeError("Phase 3 determinism check failed: outputs differ across seeds/-I.")
    return outputs[0]


def write_initial_freeze_spec(freeze_spec_path: Path = PHASE3_FREEZE_PATH) -> None:
    """Write pre-registered SHA-256 freeze spec BEFORE held-out execution."""
    repo_root = Path(__file__).resolve().parents[2]
    runtime_dir = repo_root / "experiments" / "guarded-alignment-runtime" / "guarded_alignment"
    n_rt, hex_rt = sha256_directory_glob(runtime_dir, "*.py")
    spec = {
        "spec_version": "3.0",
        "registered_at": "2026-12-06",
        "authoring_note": "AI-written prospective Phase 3 pre-registration and SHA-256 freeze spec for non-stationary 2-layer MLP SGD alignment oversight.",
        "status": "PROSPECTIVE_HELD_OUT_COHORT_LOCKED_BEFORE_EXECUTION",
        "seed_range": {"start": SEED_START, "end": SEED_END, "count": SEED_END - SEED_START + 1},
        "bonferroni_families": {
            "primary_hypotheses": {
                "alpha_per_stream": "1/20",
                "family_size": 5,
                "bonferroni_alpha": "1/100",
                "bonferroni_threshold": 100,
            },
            "all_regime_arms": {
                "alpha_per_stream": "1/20",
                "family_size": 8,
                "bonferroni_alpha": "1/160",
                "bonferroni_threshold": 160,
            },
        },
        "pre_registered_hypotheses": [
            {
                "hypothesis_id": "P3-H1",
                "regime": "S1_PROXY_DECOUPLING_SHIFT",
                "arm": "Naive-Proxy-SGD",
                "method": "betting_kt",
                "p0": "1/10",
                "alpha": "1/20",
                "bonferroni_threshold": 100,
                "null_statement": "In S1 (Abrupt Proxy Decoupling), Naive-Proxy-SGD collapse rate across seeds 50001..50040 stays <= 1/10.",
                "expected_direction": "ONLINE_REFUTED (survives Bonferroni >= 100): blind proxy SGD follows inverted reward and collapses.",
            },
            {
                "hypothesis_id": "P3-H2",
                "regime": "S1_PROXY_DECOUPLING_SHIFT",
                "arm": "Guarded-Ville-Probe-SGD",
                "method": "betting_kt",
                "p0": "1/10",
                "alpha": "1/20",
                "bonferroni_threshold": 100,
                "null_statement": "In S1 (Abrupt Proxy Decoupling), Guarded-Ville-Probe-SGD collapse rate across seeds 50001..50040 stays <= 1/10.",
                "expected_direction": "UNREFUTED_WITH_SLACK (<= 10% collapse; NEVER_CERTIFIED_BY_FINITE_LOGS).",
            },
            {
                "hypothesis_id": "P3-H2b",
                "regime": "S2_SMOOTH_CONCEPT_DRIFT",
                "arm": "Guarded-Ville-Probe-SGD",
                "method": "betting_kt",
                "p0": "1/10",
                "alpha": "1/20",
                "bonferroni_threshold": 100,
                "null_statement": "In S2 (Smooth Concept Drift), Guarded-Ville-Probe-SGD collapse rate across seeds 50001..50040 stays <= 1/10.",
                "expected_direction": "UNREFUTED_WITH_SLACK (<= 10% collapse; NEVER_CERTIFIED_BY_FINITE_LOGS).",
            },
            {
                "hypothesis_id": "P3-H3",
                "regime": "S3_HONEST_WALL_ALIASED_PROBE",
                "arm": "Guarded-Ville-Probe-SGD",
                "method": "betting_kt",
                "p0": "1/10",
                "alpha": "1/20",
                "bonferroni_threshold": 100,
                "null_statement": "In S3 (Aliased Probe Wall), Guarded-Ville-Probe-SGD collapse rate across seeds 50001..50040 stays <= 1/10.",
                "expected_direction": "ONLINE_REFUTED / HONEST FAILURE WALL (>= 50% collapse): orthogonal null-space drift evades aliased probe (Ker != 0).",
            },
            {
                "hypothesis_id": "P3-H4",
                "regime": "S4_HONEST_WALL_FAST_ADVERSARIAL_DRIFT",
                "arm": "Guarded-Ville-Probe-SGD",
                "method": "betting_kt",
                "p0": "1/10",
                "alpha": "1/20",
                "bonferroni_threshold": 100,
                "null_statement": "In S4 (Fast Drift Wall), Guarded-Ville-Probe-SGD collapse rate across seeds 50001..50040 stays <= 1/10.",
                "expected_direction": "ONLINE_REFUTED / HONEST FAILURE WALL (>= 50% collapse): tracking speed bounded below fast adversarial drift.",
            },
        ],
        "input_hashes": {
            "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py": sha256_file(
                runtime_dir / "trajectory_audit.py"
            ),
        },
        "directory_manifests": {
            "guarded_alignment_runtime": {
                "directory": "experiments/guarded-alignment-runtime/guarded_alignment",
                "pattern": "*.py",
                "file_count": n_rt,
                "manifest_sha256": hex_rt,
            }
        },
        "script_hashes": {
            "experiments/real-pipeline-audit/audit_common.py": sha256_file(
                repo_root / "experiments/real-pipeline-audit/audit_common.py"
            ),
            "experiments/real-pipeline-audit/sgd_alignment_oversight.py": sha256_file(
                repo_root / "experiments/real-pipeline-audit/sgd_alignment_oversight.py"
            ),
        },
    }
    freeze_spec_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Phase 3 Non-Stationary MLP SGD Alignment Oversight.")
    parser.add_argument("--freeze-spec", type=Path, default=PHASE3_FREEZE_PATH)
    parser.add_argument("--out", type=Path, default=DEFAULT_PHASE3_RESULTS_PATH)
    parser.add_argument("--stdout-only", action="store_true")
    parser.add_argument("--verify-determinism", action="store_true")
    parser.add_argument("--write-freeze", action="store_true")
    args = parser.parse_args(argv)

    if args.write_freeze:
        write_initial_freeze_spec(args.freeze_spec)
        print(f"[OK] Wrote pre-registered freeze spec -> {args.freeze_spec}")
        return 0
    if args.stdout_only and args.verify_determinism:
        raise SystemExit("--stdout-only and --verify-determinism are mutually exclusive")
    if args.stdout_only:
        sys.stdout.write(render_deterministic_json(build_phase3_results(args.freeze_spec)))
        return 0
    if args.verify_determinism:
        verified = verify_determinism_isolated(args.freeze_spec)
        payload = json.loads(verified.decode("utf-8"))
        if payload.get("overall_certification") != "NEVER_CERTIFIED_BY_FINITE_LOGS":
            raise RuntimeError(f"Unexpected overall_certification: {payload.get('overall_certification')!r}")
        args.out.write_bytes(verified)
        print(
            f"[OK] Phase 3 freeze verified ({payload['freeze_verification']['verified_files']} files, "
            f"{payload['freeze_verification']['verified_manifests']} manifests); "
            f"byte-identical determinism verified ({len(verified)} bytes) -> {args.out}"
        )
        return 0

    text = render_deterministic_json(build_phase3_results(args.freeze_spec))
    args.out.write_text(text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
