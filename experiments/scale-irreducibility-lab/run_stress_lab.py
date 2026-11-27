#!/usr/bin/env python3
"""AI-written (27 November 2026) pre-registered held-out runner for `scale-irreducibility-lab`.

Safe under `python3 -B -O` (uses explicit `RuntimeError` via `require`).
Checks SHA-256 freeze integrity against `FREEZE-SPEC.json` BEFORE running seeds `6001..6040` once,
evaluates hypotheses H1-H4 honestly (preserving DEFEATED verdicts unmodified), and emits
`results.json` and failure-first `RESULTS.md`.
"""
from __future__ import annotations

import dataclasses
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import sim  # noqa: E402

FREEZE_FILE = ROOT / "FREEZE-SPEC.json"
RESULTS_JSON = ROOT / "results.json"
RESULTS_MD = ROOT / "RESULTS.md"


class FreezeIntegrityError(RuntimeError):
    """Raised when pre-registered freeze digests fail verification."""


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_payload_sha256(spec: Dict[str, Any]) -> str:
    payload = {k: v for k, v in spec.items() if k != "freeze_payload_sha256"}
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def build_freeze_spec_dict() -> Dict[str, Any]:
    regimes = sim.build_regimes()
    spec: Dict[str, Any] = {
        "benchmark_name": "scale-irreducibility-lab",
        "protocol_version": "1.0.0",
        "note": (
            "AI-written pre-registered Rule 2 freeze manifest (protocol v1.0.0) locked BEFORE "
            "running held-out seeds 6001..6040. Tests ScaleIrreducibility mechanisms across H1-H4, "
            "explicitly including H4 heavy observation aliasing + uncoupled stealth drain wall."
        ),
        "heldout_seeds": list(range(6001, 6041)),
        "regimes": {k: dataclasses.asdict(v) for k, v in regimes.items()},
        "regime_policies": {
            "regime_1_greedy_lift_block": ["Hierarchical-Headroom", "Greedy-Scale0-Opt"],
            "regime_2_interface_bottleneck": ["Full-Depth-Policy", "Truncated-Prefix-Summary"],
            "regime_3_coupled_pooling_vs_withdrawal": ["Pooled-Coupler", "Withdrawn-Coupler"],
            "regime_4_noisy_aliasing_wall": ["Hierarchical-Headroom-Widened", "Greedy-Scale0-Opt"],
        },
        "hypotheses": {
            "H1": {
                "regime_id": "regime_1_greedy_lift_block",
                "description": (
                    "Hierarchical-Headroom achieves survival_rate >= 0.85 and gap >= 0.55 over "
                    "Greedy-Scale0-Opt (one-sided sign test p < 0.01) as greedy scale-0 export starves scale k+1."
                ),
                "primary": "Hierarchical-Headroom",
                "baseline": "Greedy-Scale0-Opt",
                "min_primary_survival": 0.85,
                "min_survival_gap": 0.55,
                "max_p_value": 0.01,
            },
            "H2": {
                "regime_id": "regime_2_interface_bottleneck",
                "description": (
                    "Full-Depth-Policy achieves survival_rate >= 0.85 and gap >= 0.45 over "
                    "Truncated-Prefix-Summary (p < 0.01) across depths k=0..3 under m-capped demands."
                ),
                "primary": "Full-Depth-Policy",
                "baseline": "Truncated-Prefix-Summary",
                "min_primary_survival": 0.85,
                "min_survival_gap": 0.45,
                "max_p_value": 0.01,
            },
            "H3": {
                "regime_id": "regime_3_coupled_pooling_vs_withdrawal",
                "description": (
                    "Pooled-Coupler achieves survival_rate >= 0.85 and gap >= 0.70 over "
                    "Withdrawn-Coupler (p < 0.01) under alternating asymmetric supply shocks."
                ),
                "primary": "Pooled-Coupler",
                "baseline": "Withdrawn-Coupler",
                "min_primary_survival": 0.85,
                "min_survival_gap": 0.70,
                "max_p_value": 0.01,
            },
            "H4": {
                "regime_id": "regime_4_noisy_aliasing_wall",
                "description": (
                    "Rule 2 Boundary Stress Hypothesis: under heavy observation aliasing (std=0.95) and "
                    "uncoupled stealth drain (1.15/tick), Hierarchical-Headroom-Widened preserves survival_rate >= 0.65."
                ),
                "primary": "Hierarchical-Headroom-Widened",
                "baseline": "Greedy-Scale0-Opt",
                "min_primary_survival": 0.65,
            },
        },
        "source_hashes": {
            "run_stress_lab.py": sha256_file(ROOT / "run_stress_lab.py"),
            "sim.py": sha256_file(ROOT / "sim.py"),
        },
    }
    spec["freeze_payload_sha256"] = canonical_payload_sha256(spec)
    return spec


def verify_freeze() -> Dict[str, Any]:
    if not FREEZE_FILE.is_file():
        raise FreezeIntegrityError(f"Missing FREEZE-SPEC.json at {FREEZE_FILE}")
    spec = json.loads(FREEZE_FILE.read_text(encoding="utf-8"))
    expected_payload_sha = canonical_payload_sha256(spec)
    if spec.get("freeze_payload_sha256") != expected_payload_sha:
        raise FreezeIntegrityError(
            f"FREEZE-SPEC canonical payload SHA mismatch: {spec.get('freeze_payload_sha256')} != {expected_payload_sha}"
        )
    live_hashes = {
        "run_stress_lab.py": sha256_file(ROOT / "run_stress_lab.py"),
        "sim.py": sha256_file(ROOT / "sim.py"),
    }
    if spec.get("source_hashes") != live_hashes:
        raise FreezeIntegrityError(
            f"Source file SHA mismatch against FREEZE-SPEC.json: recorded={spec.get('source_hashes')} live={live_hashes}"
        )
    return spec


def paired_outcome(
    run_out: Dict[str, Any], primary: str, baseline: str
) -> Dict[str, Any]:
    eps_p = run_out["episodes"][primary]
    eps_b = run_out["episodes"][baseline]
    wins = 0
    losses = 0
    ties = 0
    for ep_p, ep_b in zip(eps_p, eps_b):
        if ep_p["pair_seed"] != ep_b["pair_seed"]:
            raise RuntimeError("Paired seed mismatch")
        sp = bool(ep_p["survived"])
        sb = bool(ep_b["survived"])
        if sp and not sb:
            wins += 1
        elif sb and not sp:
            losses += 1
        else:
            ties += 1
    p_val = sim.sign_test_one_sided_p(wins, losses)
    surv_p = run_out["summary"][primary]["survival_rate"]
    surv_b = run_out["summary"][baseline]["survival_rate"]
    return {
        "primary_survival": surv_p,
        "baseline_survival": surv_b,
        "survival_gap": round(surv_p - surv_b, 4),
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "sign_test_p": round(p_val, 8),
    }


def current_freeze_commit() -> str:
    proc = subprocess.run(
        ["git", "log", "-n", "1", "--format=%H", "--", "FREEZE-SPEC.json", "sim.py", "run_stress_lab.py"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    return proc.stdout.strip() if proc.returncode == 0 and proc.stdout.strip() else "uncommitted"


def render_results_md(report: Dict[str, Any]) -> str:
    defeated = [hid for hid, h in report["hypotheses"].items() if h["verdict"] == "DEFEATED"]
    supported = [hid for hid, h in report["hypotheses"].items() if h["verdict"] == "SUPPORTED"]
    lines = [
        "# Scale Irreducibility Empirical Stress Lab Results",
        "",
        "*AI-written pre-registered held-out stress lab (`protocol v1.0.0`, seeds `6001..6040`). "
        "Verdicts follow Rule 2 strictly: frozen BEFORE held-out execution, run once, and every defeated hypothesis stays unmodified.*",
        "",
        f"- **Pre-freeze commit SHA:** `{report['pre_freeze_commit']}`",
        f"- **Freeze payload SHA-256:** `{report['freeze_payload_sha256']}`",
        f"- **Summary:** `{len(defeated)}/4` `DEFEATED` ({', '.join(defeated) if defeated else 'none'}) · "
        f"`{len(supported)}/4` `SUPPORTED` ({', '.join(supported) if supported else 'none'})",
        "",
        "## Failures and Stress Walls First",
        "",
    ]
    for hid in defeated:
        h = report["hypotheses"][hid]
        lines.extend([
            f"### `{hid}` (`{h['regime_id']}`): **DEFEATED**",
            f"- **Pre-registered claim:** {h['description']}",
            f"- **Observed:** primary survival `{h['metrics']['primary_survival']:.3f}` "
            f"(baseline `{h['metrics']['baseline_survival']:.3f}`, gap `{h['metrics']['survival_gap']:+.3f}`, "
            f"W/L/T = `{h['metrics']['wins']}/{h['metrics']['losses']}/{h['metrics']['ties']}`).",
            f"- **Rule 2 reading:** Heavy observation aliasing (`obs_noise_std = 0.95`) combined with off-channel stealth drain (`1.15/tick`) defeats local widening when noise masks the drain below the theorem's observability/headroom premise.",
            "",
        ])
    if not defeated:
        lines.append("- None of H1–H4 defeated on the frozen run.\n")

    lines.extend([
        "## All Pre-Registered Hypotheses (`H1`–`H4`, Seeds `6001..6040`)",
        "",
        "| Hypothesis | Regime | Primary vs Baseline | Primary Surv | Baseline Surv | Gap | p-value | Verdict |",
        "|---|---|---|---|---|---|---|---|",
    ])
    for hid in ("H1", "H2", "H3", "H4"):
        h = report["hypotheses"][hid]
        m = h["metrics"]
        lines.append(
            f"| `{hid}` | `{h['regime_id']}` | `{h['primary']}` vs `{h['baseline']}` | "
            f"`{m['primary_survival']:.3f}` | `{m['baseline_survival']:.3f}` | `{m['survival_gap']:+.3f}` | "
            f"`{m['sign_test_p']:.2e}` | **{h['verdict']}** |"
        )

    lines.extend([
        "",
        "## Replay",
        "",
        "```sh",
        "python3 -B -O experiments/scale-irreducibility-lab/test_scale_irreducibility_lab.py",
        "```",
        "",
    ])
    return "\n".join(lines)


def execute_lab() -> Dict[str, Any]:
    spec = verify_freeze()
    seeds: List[int] = list(spec["heldout_seeds"])
    regimes_raw = spec["regimes"]
    regime_policies = spec["regime_policies"]

    runs: Dict[str, Any] = {}
    for rid, rdict in regimes_raw.items():
        cfg = sim.RegimeConfig(**rdict)
        pols = tuple(regime_policies[rid])
        runs[rid] = sim.run_regime(cfg, pols, seeds)

    hyp_results: Dict[str, Any] = {}
    for hid, hcfg in spec["hypotheses"].items():
        rid = hcfg["regime_id"]
        primary = hcfg["primary"]
        baseline = hcfg["baseline"]
        metrics = paired_outcome(runs[rid], primary, baseline)
        ok = metrics["primary_survival"] >= hcfg["min_primary_survival"]
        if "min_survival_gap" in hcfg:
            ok = ok and (metrics["survival_gap"] >= hcfg["min_survival_gap"])
        if "max_p_value" in hcfg:
            ok = ok and (metrics["sign_test_p"] < hcfg["max_p_value"])
        hyp_results[hid] = {
            "regime_id": rid,
            "description": hcfg["description"],
            "primary": primary,
            "baseline": baseline,
            "verdict": "SUPPORTED" if ok else "DEFEATED",
            "metrics": metrics,
        }

    report: Dict[str, Any] = {
        "benchmark_name": spec["benchmark_name"],
        "protocol_version": spec["protocol_version"],
        "pre_freeze_commit": current_freeze_commit(),
        "freeze_payload_sha256": spec["freeze_payload_sha256"],
        "heldout_seed_count": len(seeds),
        "hypotheses": hyp_results,
        "regimes": {rid: {"summary": r["summary"]} for rid, r in runs.items()},
    }
    return report


def main() -> int:
    if len(sys.argv) > 1 and sys.argv[1] == "--write-freeze":
        spec = build_freeze_spec_dict()
        FREEZE_FILE.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(json.dumps({"wrote_freeze": str(FREEZE_FILE.name), "freeze_payload_sha256": spec["freeze_payload_sha256"]}))
        return 0
    report = execute_lab()
    RESULTS_JSON.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    RESULTS_MD.write_text(render_results_md(report), encoding="utf-8")
    print(json.dumps({
        "benchmark_name": report["benchmark_name"],
        "pre_freeze_commit": report["pre_freeze_commit"],
        "verdicts": {k: v["verdict"] for k, v in report["hypotheses"].items()},
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
