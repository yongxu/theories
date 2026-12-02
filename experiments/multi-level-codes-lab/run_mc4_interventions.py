#!/usr/bin/env python3
"""Pre-registered runner for Row MC4 (`experiments/multi-level-codes-lab/`).

Loads immutable `MC4-FREEZE-SPEC.json`, computes SHA-256, verifies official dataset SHA-256s,
executes all intervention and cross-domain experiments, evaluates all 8 frozen predictions verbatim,
and writes `mc4_results.json` and `MC4-RESULTS.md`.
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import mc4_core  # noqa: E402


def require(cond: bool, msg: object) -> None:
    """-O-safe runtime invariant check."""
    if not cond:
        raise RuntimeError(f"MC4 LAB FAILURE: {msg}")


def evaluate_predictions(
    exp_b: dict,
    exp_c: dict,
    bio: dict,
    unihan: dict,
    rl_comp: dict,
    rl_bias: dict,
) -> list[dict[str, object]]:
    """Score all 8 pre-registered MC4 predictions against MC4-FREEZE-SPEC.json thresholds."""
    b0 = exp_b["lookup"]["0.0"]
    b005 = exp_b["lookup"]["0.05"]
    c90 = exp_c["lookup"]["0.90"]
    trap = exp_c["trap_test"]

    return [
        {
            "id": "P-B4",
            "pass": bool(b0["covered_comp_full_mean"] > 0.95 and b0["covered_injectivity_mean"] > 0.95),
            "observed": {
                "covered_comp_full_noise0": round(b0["covered_comp_full_mean"], 4),
                "covered_injectivity_noise0": round(b0["covered_injectivity_mean"], 4),
            },
            "threshold": "comp_full_covered(9, 0.0) > 0.95 and comp_injectivity_covered(9, 0.0) > 0.95",
        },
        {
            "id": "P-B5",
            "pass": bool(b005["covered_comp_full_mean"] - 0.064815 > 0.50),
            "observed": {
                "covered_comp_full_noise005": round(b005["covered_comp_full_mean"], 4),
                "gain_over_mc3": round(b005["covered_comp_full_mean"] - 0.064815, 4),
            },
            "threshold": "comp_full_covered(9, 0.05) - 0.064815 > 0.50",
        },
        {
            "id": "P-C4",
            "pass": bool(c90["probed_active_mean"] >= 4.0 and c90["probed_mse_mean"] < 0.015),
            "observed": {
                "probed_active_090": round(c90["probed_active_mean"], 2),
                "probed_mse_090": round(c90["probed_mse_mean"], 6),
            },
            "threshold": "probed_active(p_eff=0.90) >= 4.0 and probed_mse(p_eff=0.90) < 0.015",
        },
        {
            "id": "P-C5",
            "pass": bool(trap["trapped_active_mean"] <= 1.1 and trap["escaped_active_mean"] >= 3.0),
            "observed": {
                "trapped_active": round(trap["trapped_active_mean"], 2),
                "escaped_active": round(trap["escaped_active_mean"], 2),
                "escaped_mse": round(trap["escaped_mse_mean"], 6),
            },
            "threshold": "trapped_active <= 1.1 and escaped_active >= 3.0",
        },
        {
            "id": "P-R1",
            "pass": bool(bio["preservation_percentile"] > 98.0),
            "observed": {
                "real_chemical_group_preservation": round(bio["real_chemical_group_preservation"], 4),
                "null_mean_preservation": round(bio["null_mean_preservation"], 4),
                "preservation_percentile": round(bio["preservation_percentile"], 2),
            },
            "threshold": "preservation_percentile > 98.0",
        },
        {
            "id": "P-R2",
            "pass": bool(
                unihan["variant_compression_ratio"] > 0.15
                and unihan["living_lang_to_script_ratio"] > 20.0
            ),
            "observed": {
                "unihan_codepoints": unihan["unihan_variant_codepoints"],
                "unihan_quotient_classes": unihan["unihan_quotient_classes"],
                "variant_compression_ratio": round(unihan["variant_compression_ratio"], 4),
                "living_lang_to_script_ratio": round(unihan["living_lang_to_script_ratio"], 2),
            },
            "threshold": "variant_compression_ratio > 0.15 and living_lang_to_script_ratio > 20.0",
        },
        {
            "id": "P-R3",
            "pass": bool(rl_comp["unseen_gain"] > 0.40),
            "observed": {
                "comp_unseen_acc": round(rl_comp["comp_unseen_mean"], 4),
                "flat_unseen_acc": round(rl_comp["flat_unseen_mean"], 4),
                "unseen_gain": round(rl_comp["unseen_gain"], 4),
            },
            "threshold": "comp_unseen_acc - flat_unseen_acc > 0.40",
        },
        {
            "id": "P-R4",
            "pass": bool(rl_bias["unprobed_mse_mean"] > 0.065 and rl_bias["mse_reduction"] > 0.030),
            "observed": {
                "unprobed_mse": round(rl_bias["unprobed_mse_mean"], 6),
                "probed_mse": round(rl_bias["probed_mse_mean"], 6),
                "mse_reduction": round(rl_bias["mse_reduction"], 6),
            },
            "threshold": "unprobed_mse > 0.065 and (unprobed_mse - probed_mse) > 0.030",
        },
    ]


def render_markdown(payload: dict) -> str:
    verdicts = payload["prediction_verdicts"]
    passed = sum(1 for v in verdicts if v["pass"])
    exp_b = payload["exp_b_coverage_intervention"]
    exp_c = payload["exp_c_probe_sweep_and_escape"]
    bio = payload["real_bio_genetic_code"]
    unihan = payload["real_unicode_cjk_quotient"]
    rl_comp = payload["real_ai_rl_compositional"]
    rl_bias = payload["real_ai_rl_biased_cheaptalk"]

    lines = [
        "# MC4 — Pre-Registered Intervention & Real-World Cross-Domain Lab Results",
        "",
        f"- **Frozen Spec SHA-256 (`MC4-FREEZE-SPEC.json`):** `{payload['freeze_spec_sha256']}`",
        f"- **Run UTC:** `{payload['run_utc']}`",
        f"- **Scoreboard:** **{passed} / {len(verdicts)} PASS**",
        "",
        "## 1. Scoreboard",
        "",
        "| Prediction | Verdict | Observed | Frozen Threshold |",
        "|---|---|---|---|",
    ]
    for v in verdicts:
        lines.append(
            f"| `{v['id']}` | **{'PASS' if v['pass'] else 'FAIL'}** | `{json.dumps(v['observed'])}` | `{v['threshold']}` |"
        )

    lines.extend([
        "",
        "## 2. Exp B Intervention — Uncovered vs. Canonical Atomic Coverage (`cap = 9`)",
        "",
        "| `noise` | MC3-Style Uncovered Full | Covered Full | Covered Injectivity |",
        "|---|---|---|---|",
    ])
    for r in exp_b["grid"]:
        lines.append(
            f"| {r['noise_rate']} | {r['uncovered_comp_full_mean']:.4f} | {r['covered_comp_full_mean']:.4f} | {r['covered_injectivity_mean']:.4f} |"
        )

    lines.extend([
        "",
        "## 3. Exp C Probe Sweep Across `2b = 0.70` & Pooled Trap Escape (`bias = 0.35`)",
        "",
        "| `p_eff` | `b_eff = b - p_eff/2` | Probed MSE | Probed Active |",
        "|---|---|---|---|",
    ])
    for r in exp_c["sweep_grid"]:
        lines.append(
            f"| {r['probe_eff']:.2f} | {r['effective_bias_b_eff']:.3f} | {r['probed_mse_mean']:.6f} | {r['probed_active_mean']:.2f} |"
        )
    tr = exp_c["trap_test"]
    lines.append(
        f"- Absorbing 1-message trap at `p_eff = {tr['probe_eff']:.2f}`: pure BR `active = {tr['trapped_active_mean']:.2f}`, `mse = {tr['trapped_mse_mean']:.6f}`; exploratory `eps = 0.10` escapes to `active = {tr['escaped_active_mean']:.2f}`, `mse = {tr['escaped_mse_mean']:.6f}`."
    )

    lines.extend([
        "",
        "## 4. Real-World Cross-Domain Anchors",
        "",
        f"- **Real-Bio (Standard IUPAC Genetic Code, 64 codons / 576 single-base transitions):** chemical-group preservation `{bio['real_chemical_group_preservation']:.4f}` (synonymous `{bio['real_synonymous_preservation']:.4f}`) vs. 2,000 degeneracy-preserving nulls `{bio['null_mean_preservation']:.4f} ± {bio['null_std_preservation']:.4f}` (percentile `{bio['preservation_percentile']:.2f}%`).",
        f"- **Real-Unicode-CJK (`Unihan_Variants.txt` + ISO 639-3 + ISO 15924):** `{unihan['unihan_variant_codepoints']}` variant codepoints across `{unihan['unihan_variant_edges']}` variant edges compress into `{unihan['unihan_quotient_classes']}` equivalence classes (`compression = {unihan['variant_compression_ratio']:.4f}`); `{unihan['iso_639_3_living_individual']}` living individual languages vs. `{unihan['iso_15924_scripts']}` scripts (`ratio = {unihan['living_lang_to_script_ratio']:.2f}x`).",
        f"- **Real-AI-RL (Compositional REINFORCE on `3x3` seen `6/9`):** compositional unseen `{rl_comp['comp_unseen_mean']:.4f}` vs. flat unseen `{rl_comp['flat_unseen_mean']:.4f}` (gain `+{rl_comp['unseen_gain']:.4f}`).",
        f"- **Real-AI-RL (Biased Cheap-Talk REINFORCE, `b = 0.35`):** unprobed MSE `{rl_bias['unprobed_mse_mean']:.6f}` (`active = {rl_bias['unprobed_active_mean']:.2f}`) -> probed (`p_eff = 0.90`) MSE `{rl_bias['probed_mse_mean']:.6f}` (`active = {rl_bias['probed_active_mean']:.2f}`, reduction `{rl_bias['mse_reduction']:.6f}`).",
        "",
    ])
    return "\n".join(lines)


def main() -> None:
    freeze_path = HERE / "MC4-FREEZE-SPEC.json"
    require(freeze_path.is_file(), f"Missing {freeze_path}")
    freeze_bytes = freeze_path.read_bytes()
    freeze_sha = hashlib.sha256(freeze_bytes).hexdigest()
    spec = json.loads(freeze_bytes.decode("utf-8"))

    seeds = list(range(spec["seeds"]["start"], spec["seeds"]["start"] + spec["seeds"]["count"]))
    exps = spec["experiments"]

    exp_b = mc4_core.run_exp_b_coverage_intervention(exps["exp_b_coverage_intervention"], seeds)
    exp_c = mc4_core.run_exp_c_probe_sweep_and_escape(exps["exp_c_probe_sweep_and_escape"], seeds)
    bio = mc4_core.run_real_bio_genetic_code(exps["real_bio_genetic_code"])
    unihan = mc4_core.run_real_unicode_cjk_quotient(REPO_ROOT, spec["real_datasets"], exps["real_unicode_cjk_quotient"])
    rl_comp = mc4_core.run_real_ai_rl_compositional(exps["real_ai_rl_compositional"], seeds)
    rl_bias = mc4_core.run_real_ai_rl_biased_cheaptalk(exps["real_ai_rl_biased_cheaptalk"], seeds)

    verdicts = evaluate_predictions(exp_b, exp_c, bio, unihan, rl_comp, rl_bias)
    payload = {
        "row": "MC4",
        "freeze_spec_sha256": freeze_sha,
        "run_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "seeds": spec["seeds"],
        "prediction_verdicts": verdicts,
        "exp_b_coverage_intervention": exp_b,
        "exp_c_probe_sweep_and_escape": exp_c,
        "real_bio_genetic_code": bio,
        "real_unicode_cjk_quotient": unihan,
        "real_ai_rl_compositional": rl_comp,
        "real_ai_rl_biased_cheaptalk": rl_bias,
    }
    (HERE / "mc4_results.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    (HERE / "MC4-RESULTS.md").write_text(render_markdown(payload), encoding="utf-8")
    print(json.dumps({
        "freeze_spec_sha256": freeze_sha,
        "passed": sum(1 for v in verdicts if v["pass"]),
        "total": len(verdicts),
        "verdicts": {v["id"]: ("PASS" if v["pass"] else "FAIL") for v in verdicts},
    }))


if __name__ == "__main__":
    main()
