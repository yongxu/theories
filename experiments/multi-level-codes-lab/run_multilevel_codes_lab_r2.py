#!/usr/bin/env python3
"""Deterministic runner for pre-registered Round-2 simulation `MC3-R2`."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim_core_r2  # noqa: E402


def evaluate_predictions(spec: dict[str, Any], b2: dict[str, Any], c2: dict[str, Any]) -> list[dict[str, Any]]:
    b_lk = b2["lookup"]
    p_lk = c2["probe_sweep"]["lookup"]
    k_lk = c2["knife_edge"]["lookup"]

    b0 = b_lk["0.0"]
    b05 = b_lk["0.05"]

    verdicts: list[dict[str, Any]] = []
    for pred in spec["predictions"]:
        pid = pred["id"]
        if pid == "P-B2-1":
            ok = (
                b0["comp_pos_primer_full_mean"] > 0.99
                and b0["comp_pos_primer_unseen_mean"] > 0.99
                and b0["comp_pos_random_full_mean"] < 0.40
            )
            obs = (
                f"pos_primer=({b0['comp_pos_primer_full_mean']:.4f}, unseen={b0['comp_pos_primer_unseen_mean']:.4f}), "
                f"pos_random={b0['comp_pos_random_full_mean']:.4f}"
            )
        elif pid == "P-B2-2":
            ok = (
                b05["comp_shared_primer_full_mean"] > 0.90
                and b05["comp_shared_primer_unseen_mean"] > 0.90
                and b05["comp_pos_random_full_mean"] < 0.25
            )
            obs = (
                f"shared_primer=({b05['comp_shared_primer_full_mean']:.4f}, unseen={b05['comp_shared_primer_unseen_mean']:.4f}), "
                f"pos_random={b05['comp_pos_random_full_mean']:.4f}"
            )
        elif pid == "P-B2-3":
            diff = b05["comp_shared_primer_full_mean"] - b05["comp_pos_primer_full_mean"]
            ok = diff > 0.15
            obs = (
                f"shared={b05['comp_shared_primer_full_mean']:.4f}, "
                f"pos_primer={b05['comp_pos_primer_full_mean']:.4f}, diff={diff:.4f}"
            )
        elif pid == "P-C2-1":
            k0, k15 = p_lk["0.0"], p_lk["0.15"]
            ok = (
                k0["active_mean"] < 1.2 and k0["mse_mean"] > 0.080
                and k15["active_mean"] < 1.2 and k15["mse_mean"] > 0.080
            )
            obs = (
                f"kappa=0.0(act={k0['active_mean']:.2f}, mse={k0['mse_mean']:.6f}), "
                f"kappa=0.15(act={k15['active_mean']:.2f}, mse={k15['mse_mean']:.6f})"
            )
        elif pid == "P-C2-2":
            k25 = p_lk["0.25"]
            ok = 1.8 <= k25["active_mean"] <= 2.1 and abs(k25["mse_mean"] - 0.075278) < 0.005
            obs = f"kappa=0.25(act={k25['active_mean']:.2f}, mse={k25['mse_mean']:.6f}, theory=0.075278)"
        elif pid == "P-C2-3":
            k60 = p_lk["0.6"]
            ok = k60["active_mean"] <= 3.1 and k60["mse_mean"] < 0.045
            obs = f"kappa=0.60(act={k60['active_mean']:.2f}, mse={k60['mse_mean']:.6f})"
        elif pid == "P-C2-4":
            k70, k90 = p_lk["0.7"], p_lk["0.9"]
            ok = (
                k70["active_mean"] >= 6.0 and k70["mse_mean"] < 0.005
                and k90["active_mean"] >= 6.0 and k90["mse_mean"] < 0.005
            )
            obs = (
                f"kappa=0.70(act={k70['active_mean']:.2f}, mse={k70['mse_mean']:.6f}), "
                f"kappa=0.90(act={k90['active_mean']:.2f}, mse={k90['mse_mean']:.6f})"
            )
        elif pid == "P-C2-5":
            b25, b26, b35 = k_lk["0.25"], k_lk["0.26"], k_lk["0.35"]
            ok = (
                b25["active_mean"] > 1.20
                and b26["active_mean"] <= 1.05 and b26["mse_mean"] > 0.082
                and b35["active_mean"] <= 1.05 and b35["mse_mean"] > 0.082
            )
            obs = (
                f"b=0.25(act={b25['active_mean']:.2f}, mse={b25['mse_mean']:.6f}), "
                f"b=0.26(act={b26['active_mean']:.2f}, mse={b26['mse_mean']:.6f}), "
                f"b=0.35(act={b35['active_mean']:.2f}, mse={b35['mse_mean']:.6f})"
            )
        else:
            raise RuntimeError(f"Unknown prediction ID: {pid}")
        verdicts.append({"id": pid, "experiment": pred["experiment"], "pass": bool(ok), "observed": obs})
    return verdicts


def render_results_md(spec_sha: str, b2: dict[str, Any], c2: dict[str, Any], verdicts: list[dict[str, Any]]) -> str:
    passed = sum(1 for v in verdicts if v["pass"])
    total = len(verdicts)
    lines = [
        "# Multi-Level Codes Lab — Round-2 Pre-Registered Results (`MC3-R2`)",
        "",
        f"- **Frozen Spec SHA-256 (`FREEZE-SPEC-R2.json`):** `{spec_sha}`",
        "- **Seeds:** `0..19` (`n = 20`), pure stdlib deterministic simulation (`python3 -B -O`)",
        f"- **Scoreboard:** **`{passed} / {total} PASS`** (Round-1 `RESULTS.md` `5/9` preserved verbatim)",
        "",
        "## Prediction Verdicts",
        "",
        "| ID | Experiment | Verdict | Observed Summary |",
        "| --- | --- | --- | --- |",
    ]
    for v in verdicts:
        tag = "PASS" if v["pass"] else "FAIL"
        lines.append(f"| `{v['id']}` | `{v['experiment']}` | **{tag}** | {v['observed']} |")

    lines += [
        "",
        "## Exp B2: Primer Coverage & Shared Atomic Nucleus (`cap = 9`, gen `40`)",
        "",
        "| noise | random_full | pos_primer_full | shared_primer_full | shared_primer_unseen |",
        "| --- | --- | --- | --- | --- |",
    ]
    for r in b2["grid"]:
        lines.append(
            f"| {r['noise_rate']:.2f} | {r['comp_pos_random_full_mean']:.4f} | "
            f"{r['comp_pos_primer_full_mean']:.4f} | {r['comp_shared_primer_full_mean']:.4f} | "
            f"{r['comp_shared_primer_unseen_mean']:.4f} |"
        )

    lines += [
        "",
        "## Exp C2 (Part 1): Three-Regime Probe Sweep at `b = 0.35` (`kappa_1 = 0.20`, `kappa_2 = 0.70`)",
        "",
        "| kappa | mse_mean | mse_std | active_mean | regime |",
        "| --- | --- | --- | --- | --- |",
    ]
    for r in c2["probe_sweep"]["grid"]:
        k = r["kappa"]
        reg = "Regime 1 (collapse)" if k <= 0.20 + 1e-12 else ("Regime 2 (capped)" if k < 0.70 - 1e-12 else "Regime 3 (>= 2b)")
        lines.append(f"| {k:.2f} | {r['mse_mean']:.6f} | {r['mse_std']:.6f} | {r['active_mean']:.2f} | {reg} |")

    lines += [
        "",
        "## Exp C2 (Part 2): Unprobed `G = 100` Discrete Knife-Edge at `b = 0.25`",
        "",
        "| bias | mse_mean | mse_std | active_mean |",
        "| --- | --- | --- | --- |",
    ]
    for r in c2["knife_edge"]["grid"]:
        lines.append(f"| {r['bias']:.2f} | {r['mse_mean']:.6f} | {r['mse_std']:.6f} | {r['active_mean']:.2f} |")
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    freeze_path = HERE / "FREEZE-SPEC-R2.json"
    freeze_bytes = freeze_path.read_bytes()
    spec_sha = hashlib.sha256(freeze_bytes).hexdigest()
    spec = json.loads(freeze_bytes.decode("utf-8"))

    seeds = list(range(spec["seeds"]["start"], spec["seeds"]["start"] + spec["seeds"]["count"]))
    b2 = sim_core_r2.run_exp_b2_primer(spec["experiments"]["exp_b2_primer"], seeds)
    c2 = sim_core_r2.run_exp_c2_probe_regimes(spec["experiments"]["exp_c2_probe_regimes"], seeds)
    verdicts = evaluate_predictions(spec, b2, c2)

    payload = {
        "row": "MC3-R2",
        "freeze_spec_sha256": spec_sha,
        "seeds": seeds,
        "exp_b2_primer": b2,
        "exp_c2_probe_regimes": c2,
        "prediction_verdicts": verdicts,
    }
    (HERE / "results_r2.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    (HERE / "RESULTS-R2.md").write_text(render_results_md(spec_sha, b2, c2, verdicts), encoding="utf-8")

    passed = sum(1 for v in verdicts if v["pass"])
    print(json.dumps({"freeze_spec_sha256": spec_sha, "passed": passed, "total": len(verdicts), "verdicts": verdicts}, indent=2))


if __name__ == "__main__":
    main()
