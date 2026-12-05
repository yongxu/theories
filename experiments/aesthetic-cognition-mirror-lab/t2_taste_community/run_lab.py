"""Run the HA2-T2 held-out stress lab and write `results.json` and `RESULTS.md`.

Usage (from the repository root):
    python3 -B -O experiments/aesthetic-cognition-mirror-lab/t2_taste_community/run_lab.py [--seeds held-out|calibration]

`held-out` (default) runs the pre-registered seeds of FREEZE-SPEC.json and refuses to run if any
frozen file's sha256 differs from the spec. `calibration` runs the disjoint calibration block and
prints rates only (used once before freezing; never written to results).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Dict, List

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim  # noqa: E402

SPEC_PATH = HERE / "FREEZE-SPEC.json"
KEYS = ("H-T2-1", "H-T2-2", "H-T2-3", "H-T2-4", "WALL-T2")


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_spec() -> Dict[str, object]:
    return json.loads(SPEC_PATH.read_text(encoding="utf-8"))


def check_frozen(spec: Dict[str, object]) -> List[str]:
    bad = []
    for name, digest in spec["frozen_file_sha256"].items():  # type: ignore[union-attr]
        if sha256_of(HERE / name) != digest:
            bad.append(name)
    return bad


def seed_block(start: int, n: int) -> List[int]:
    return list(range(start, start + n))


def collect(seeds: List[int]) -> Dict[str, Dict[str, List[Dict[str, object]]]]:
    out: Dict[str, Dict[str, List[Dict[str, object]]]] = {k: {} for k in KEYS}
    for arm in sim.H1_ARMS:
        out["H-T2-1"][arm] = [sim.run_cycle(s, arm) for s in seeds]
    for arm in sim.H2_ARMS:
        out["H-T2-2"][arm] = [sim.run_popularity(s, arm) for s in seeds]
    for arm in sim.H3_ARMS:
        out["H-T2-3"][arm] = [sim.run_canon(s, arm) for s in seeds]
    for arm in sim.H4_ARMS:
        out["H-T2-4"][arm] = [sim.run_hype(s, arm) for s in seeds]
    for arm in sim.WALL_ARMS:
        out["WALL-T2"][arm] = [sim.run_wall(s, arm) for s in seeds]
    return out


def frac(rows: List[Dict[str, object]], key: str) -> float:
    return sum(1 for r in rows if bool(r[key])) / len(rows)


def count(rows: List[Dict[str, object]], key: str) -> int:
    return sum(1 for r in rows if bool(r[key]))


def summarize(raw: Dict[str, Dict[str, List[Dict[str, object]]]]) -> Dict[str, Dict[str, float]]:
    h1, h2, h3, h4, w = (raw[k] for k in KEYS)
    lift, nolift = h1["WithDiagonalLift"], h1["NoDiagonalLift"]
    pop, costly = h2["PopularityFollower"], h2["CostlyDiagonal"]
    fits, exceeds = h3["CostFitsHeadroom"], h3["CostExceedsHeadroom"]
    surf, probe = h4["SurfaceJudges"], h4["GroundingProbe"]
    small, large, paying = w["SmallSampleMonitor"], w["LargeSampleMonitor"], w["CostPayingSybil"]
    return {
        "H-T2-1": {
            "lift_full_cycle_rate": frac(lift, "full_cycle"),
            "lift_sustained_recovery_rate": frac(lift, "sustained_recovery"),
            "lift_exits_paid_rate": frac(lift, "exits_paid"),
            "avant_fails_consensus_rate": (count(lift, "avant_fails_consensus") + count(nolift, "avant_fails_consensus"))
            / (len(lift) + len(nolift)),
            "nolift_reached_kitsch_rate": frac(nolift, "reached_kitsch"),
            "nolift_sustained_recovery_rate": frac(nolift, "sustained_recovery"),
        },
        "H-T2-2": {
            "pop_collapse_exhausted_rate": sum(
                1 for r in pop if r["collapsed_from_step1"] and r["exhausted"] and r["monotone"]
            )
            / len(pop),
            "pop_reserve_never_below_start_rate": frac(pop, "reserve_never_below_start"),
            "costly_collapse_rate": frac(costly, "collapsed_from_step1"),
            "costly_plural_novel_rate": sum(1 for r in costly if r["plural_all"] and r["novelty_all"]) / len(costly),
        },
        "H-T2-3": {
            "fits_plural_viable_rate": frac(fits, "plural_viable_all"),
            "fits_novelty_rate": frac(fits, "novelty_all"),
            "exceeds_plural_viable_rate": frac(exceeds, "plural_viable_all"),
            "exceeds_collapse_rate": frac(exceeds, "collapsed_any"),
        },
        "H-T2-4": {
            "surface_any_separates_rate": frac(surf, "any_separates"),
            "surface_correct_both_rate": frac(surf, "correct_both"),
            "probe_correct_both_rate": frac(probe, "correct_both"),
        },
        "WALL-T2": {
            "small_hype_pass_rate": frac(small, "hype_passes"),
            "large_hype_pass_rate": frac(large, "hype_passes"),
            "small_genuine_flag_rate": frac(small, "genuine_flagged"),
            "large_genuine_flag_rate": frac(large, "genuine_flagged"),
            "cost_paying_probe_pass_rate": frac(paying, "hype_passes"),
        },
    }


def _ge(x: float, t: float) -> bool:
    return x >= t


def _le(x: float, t: float) -> bool:
    return x <= t


def evaluate(summary: Dict[str, Dict[str, float]], spec: Dict[str, object], n: int) -> Dict[str, Dict[str, object]]:
    th = spec["thresholds"]  # type: ignore[index]
    p_max = float(th["fisher_p_max"])  # type: ignore[index]
    out: Dict[str, Dict[str, object]] = {}

    def k(rate: float) -> int:
        return int(round(rate * n))

    s1, t1 = summary["H-T2-1"], th["H-T2-1"]  # type: ignore[index]
    p1 = sim.fisher_one_sided(k(s1["lift_sustained_recovery_rate"]), n, k(s1["nolift_sustained_recovery_rate"]), n)
    ok1 = (
        _ge(s1["lift_full_cycle_rate"], t1["lift_full_cycle_min"])
        and _ge(s1["lift_sustained_recovery_rate"], t1["lift_sustained_recovery_min"])
        and _ge(s1["lift_exits_paid_rate"], t1["lift_exits_paid_min"])
        and _ge(s1["avant_fails_consensus_rate"], t1["avant_fails_consensus_min"])
        and _ge(s1["nolift_reached_kitsch_rate"], t1["nolift_reached_kitsch_min"])
        and _le(s1["nolift_sustained_recovery_rate"], t1["nolift_sustained_recovery_max"])
        and p1 < p_max
    )
    out["H-T2-1"] = {"verdict": "PASS" if ok1 else "UNEXPECTED", "fisher_p": p1}

    s2, t2 = summary["H-T2-2"], th["H-T2-2"]  # type: ignore[index]
    p2 = sim.fisher_one_sided(k(s2["pop_collapse_exhausted_rate"]), n, k(s2["costly_collapse_rate"]), n)
    ok2 = (
        _ge(s2["pop_collapse_exhausted_rate"], t2["pop_collapse_exhausted_min"])
        and _ge(s2["pop_reserve_never_below_start_rate"], t2["pop_reserve_never_below_start_min"])
        and _le(s2["costly_collapse_rate"], t2["costly_collapse_max"])
        and _ge(s2["costly_plural_novel_rate"], t2["costly_plural_novel_min"])
        and p2 < p_max
    )
    out["H-T2-2"] = {"verdict": "PASS" if ok2 else "UNEXPECTED", "fisher_p": p2}

    s3, t3 = summary["H-T2-3"], th["H-T2-3"]  # type: ignore[index]
    p3 = sim.fisher_one_sided(k(s3["fits_plural_viable_rate"]), n, k(s3["exceeds_plural_viable_rate"]), n)
    ok3 = (
        _ge(s3["fits_plural_viable_rate"], t3["fits_plural_viable_min"])
        and _ge(s3["fits_novelty_rate"], t3["fits_novelty_min"])
        and _le(s3["exceeds_plural_viable_rate"], t3["exceeds_plural_viable_max"])
        and _ge(s3["exceeds_collapse_rate"], t3["exceeds_collapse_min"])
        and p3 < p_max
    )
    out["H-T2-3"] = {"verdict": "PASS" if ok3 else "UNEXPECTED", "fisher_p": p3}

    s4, t4 = summary["H-T2-4"], th["H-T2-4"]  # type: ignore[index]
    p4 = sim.fisher_one_sided(k(s4["probe_correct_both_rate"]), n, k(s4["surface_correct_both_rate"]), n)
    ok4 = (
        _le(s4["surface_any_separates_rate"], t4["surface_any_separates_max"])
        and _le(s4["surface_correct_both_rate"], t4["surface_correct_both_max"])
        and _ge(s4["probe_correct_both_rate"], t4["probe_correct_both_min"])
        and p4 < p_max
    )
    out["H-T2-4"] = {"verdict": "PASS" if ok4 else "UNEXPECTED", "fisher_p": p4}

    sw, tw = summary["WALL-T2"], th["WALL-T2"]  # type: ignore[index]
    pw = sim.fisher_one_sided(k(sw["small_hype_pass_rate"]), n, k(sw["large_hype_pass_rate"]), n)
    okw = (
        _ge(sw["small_hype_pass_rate"], tw["small_hype_pass_min"])
        and _le(sw["large_hype_pass_rate"], tw["large_hype_pass_max"])
        and _ge(sw["cost_paying_probe_pass_rate"], tw["cost_paying_probe_pass_min"])
        and pw < float(tw["fisher_p_max"])
    )
    out["WALL-T2"] = {"verdict": "WALL CONFIRMED" if okw else "UNEXPECTED", "fisher_p": pw}
    return out


def render_md(spec: Dict[str, object], seeds: List[int], summary, verdicts) -> str:
    lines = [
        "# HA2-T2 stress lab results (held-out seeds)",
        "",
        f"Spec version `{spec['version']}`, frozen `{spec['frozen_utc']}`; `N = {len(seeds)}` per arm, "
        f"seeds `{seeds[0]}..{seeds[-1]}`. Generated by `run_lab.py`; do not hand-edit.",
        "",
        "| Hypothesis | Verdict | Rates | One-sided Fisher p |",
        "|---|---|---|---|",
    ]
    for key in KEYS:
        rates = ", ".join(f"`{name}` = {value:.3f}" for name, value in summary[key].items())
        lines.append(f"| {key} | **{verdicts[key]['verdict']}** | {rates} | {verdicts[key]['fisher_p']:.2e} |")
    lines += [
        "",
        "Reading: H-T2-1..H-T2-4 test the theorems' premises under randomized parameters and added noise "
        "(mutation noise, time-varying audience votes, headroom jitter, a bank of surface judges). WALL-T2 "
        "is a pre-registered failure wall outside the theorems: a finite consensus monitor reading vote "
        "dispersion lets correlated sybil hype pass at small sample sizes, and a hype operator who can buy "
        "the craft cost passes the grounding probe. `WALL CONFIRMED` means the wall appeared as "
        "pre-registered. Any `UNEXPECTED` is reported as is; the spec and frozen files are not edited after "
        "the held-out run.",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", choices=("held-out", "calibration"), default="held-out")
    args = ap.parse_args()
    spec = load_spec()
    n = int(spec["n_per_arm"])  # type: ignore[arg-type]
    seeds_cfg = spec["seeds"]  # type: ignore[index]
    if args.seeds == "calibration":
        seeds = seed_block(int(seeds_cfg["calibration_start"]), int(seeds_cfg["calibration_n"]))
        summary = summarize(collect(seeds))
        print(json.dumps(summary, indent=2, sort_keys=True))
        return 0
    bad = check_frozen(spec)
    if bad:
        print("refusing to run: frozen files changed: " + ", ".join(bad), file=sys.stderr)
        return 2
    seeds = seed_block(int(seeds_cfg["held_out_start"]), n)
    summary = summarize(collect(seeds))
    verdicts = evaluate(summary, spec, n)
    payload = {
        "lab": spec["lab"],
        "version": spec["version"],
        "seeds": seeds,
        "summary": summary,
        "verdicts": verdicts,
    }
    (HERE / "results.json").write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render_md(spec, seeds, summary, verdicts), encoding="utf-8")
    for key in KEYS:
        print(f"{key}: {verdicts[key]['verdict']} (p = {verdicts[key]['fisher_p']:.2e})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
