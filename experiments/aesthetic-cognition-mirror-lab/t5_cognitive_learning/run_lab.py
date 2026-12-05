"""Run the frozen HA2-T5 lab on held-out seeds and write `results.json`.

Usage (from the repository root):
    python3 -B -O experiments/aesthetic-cognition-mirror-lab/t5_cognitive_learning/run_lab.py
    python3 -B -O .../run_lab.py --seeds 75501:75510 --no-write   # quick partial run

Pure Python standard library. The analysis reads only `FREEZE-SPEC.json` and the per-seed
records; `analyze` is also called by the tests on the stored records.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim  # noqa: E402

SPEC_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_PATH = HERE / "results.json"
ORDER = ("H-T5-1", "H-T5-2", "H-T5-3", "H-T5-4", "WALL-T5")


def load_spec() -> dict:
    return json.loads(SPEC_PATH.read_text(encoding="utf-8"))


def spec_sha256() -> str:
    return hashlib.sha256(SPEC_PATH.read_bytes()).hexdigest()


def heldout_seeds(spec: dict) -> list[int]:
    s = spec["seeds"]
    return list(range(s["heldout_first"], s["heldout_last"] + 1))


def _round(obj):
    """Round floats to 9 significant digits so the stored records stay compact."""
    if isinstance(obj, float):
        return float(f"{obj:.9g}") if math.isfinite(obj) else obj
    if isinstance(obj, dict):
        return {k: _round(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_round(v) for v in obj]
    return obj


def run_records(spec: dict, seeds: list[int]) -> dict:
    out = {}
    for name in ORDER:
        params = spec["experiments"][name]["params"]
        runner = sim.RUNNERS[name]
        out[name] = [{"seed": s, **_round(runner(s, params))} for s in seeds]
    return out


def _frac(flags: list[bool]) -> float:
    return sum(1 for f in flags if f) / len(flags) if flags else 0.0


def _check(cid: str, statement: str, value, threshold, passed: bool) -> dict:
    return {"id": cid, "statement": statement, "value": value, "threshold": threshold,
            "pass": bool(passed)}


def analyze_h1(recs: list[dict], pr: dict) -> dict:
    flat_final = [r["flat"]["final_loss"] for r in recs]
    con_final = [r["concept"]["final_loss"] for r in recs]
    flat_prog = [r["flat"]["compression_progress"] for r in recs]
    con_prog = [r["concept"]["compression_progress"] for r in recs]
    a_final = sim.auc(con_final, flat_final)
    a_final_sym = max(a_final, 1.0 - a_final)
    a_prog = sim.auc(con_prog, flat_prog)
    med_flat = sim.median(flat_prog)
    ratio = sim.median(con_prog) / med_flat if med_flat > 0 else math.inf
    metrics = {
        "final_loss_median": {"flat": sim.median(flat_final), "concept": sim.median(con_final)},
        "progress_median": {"flat": med_flat, "concept": sim.median(con_prog)},
        "final_loss_auc_sym": a_final_sym, "progress_auc": a_prog, "progress_median_ratio": ratio,
    }
    checks = [
        _check("H1-a", "a memoryless final-loss reader separates the arms no better than AUC 0.75",
               a_final_sym, pr["final_loss_auc_sym_max"], a_final_sym <= pr["final_loss_auc_sym_max"]),
        _check("H1-b", "compression progress separates the arms (AUC >= 0.95)",
               a_prog, pr["progress_auc_min"], a_prog >= pr["progress_auc_min"]),
        _check("H1-c", "median progress of acquisition is at least 5x the plateau's",
               ratio, pr["progress_median_ratio_min"], ratio >= pr["progress_median_ratio_min"]),
    ]
    return {"metrics": metrics, "checks": checks}


def analyze_h2(recs: list[dict], pr: dict) -> dict:
    real = [r for r in recs if r["pre_b_loss"] >= pr["real_shift_pre_b_loss_min"]]
    frozen_rigid = all(r["frozen"]["b_loss"] == r["pre_b_loss"] for r in recs) \
        if pr["frozen_b_equals_pre_b"] else True
    beats = _frac([r["calibrated"]["total"] < min(r["frozen"]["total"], r["excessive"]["total"])
                   for r in real])
    runaway = _frac([r["excessive"]["diverged"]
                     or r["excessive"]["a_loss"] >= pr["excessive_forget_factor"] * r["calibrated"]["a_loss"]
                     for r in recs])
    retains = _frac([r["calibrated"]["a_loss"] < r["unanchored"]["a_loss"] for r in recs])
    learns = _frac([r["calibrated"]["b_loss"] < r["frozen"]["b_loss"] for r in real])
    metrics = {
        "n_real_shift": len(real), "n_seeds": len(recs),
        "median": {arm: {"a_loss": sim.median([r[arm]["a_loss"] for r in recs]),
                         "b_loss": sim.median([r[arm]["b_loss"] for r in recs])}
                   for arm in ("frozen", "calibrated", "unanchored", "excessive")},
        "excessive_diverged_frac": _frac([r["excessive"]["diverged"] for r in recs]),
        "calibrated_best_total_all_seeds_frac": _frac(
            [r["calibrated"]["total"] < min(r["frozen"]["total"], r["excessive"]["total"]) for r in recs]),
    }
    checks = [
        _check("H2-a", "zero plasticity is rigid: frozen B-loss equals the pre-shift B-loss on every seed",
               frozen_rigid, True, frozen_rigid),
        _check("H2-b", "on real shifts, calibrated beats both frozen and excessive on A+B loss",
               beats, pr["calibrated_beats_frozen_and_excessive_total_on_real_shift_frac_min"],
               beats >= pr["calibrated_beats_frozen_and_excessive_total_on_real_shift_frac_min"]),
        _check("H2-c", "excessive gain diverges or forgets A at least 5x more than calibrated",
               runaway, pr["excessive_runaway_or_forgets_frac_min"],
               runaway >= pr["excessive_runaway_or_forgets_frac_min"]),
        _check("H2-d", "the elastic anchor retains A better than unanchored plasticity",
               retains, pr["calibrated_retains_better_than_unanchored_frac_min"],
               retains >= pr["calibrated_retains_better_than_unanchored_frac_min"]),
        _check("H2-e", "on real shifts, calibrated learns B better than frozen",
               learns, pr["calibrated_learns_better_than_frozen_on_real_shift_frac_min"],
               learns >= pr["calibrated_learns_better_than_frozen_on_real_shift_frac_min"]),
    ]
    return {"metrics": metrics, "checks": checks}


def analyze_h3(recs: list[dict], pr: dict) -> dict:
    worse = _frac([r["closed"]["true_error"][-1] > r["open"]["true_error"][-1] for r in recs])
    growth = sim.median([r["closed"]["true_error"][-1] / r["gen0_true_error"] for r in recs])
    int_ratio = sim.median([r["closed"]["internal_val"][-1] / r["closed"]["internal_val"][0] for r in recs])
    lo, hi = pr["closed_internal_ratio_median_range"]
    thr = pr["internal_monitor_threshold"]
    passes = _frac([max(r["closed"]["internal_val"]) <= thr for r in recs])
    passes_open = _frac([max(r["open"]["internal_val"]) <= thr for r in recs])
    mean_int = {arm: [sum(r[arm]["internal_val"]) / len(r[arm]["internal_val"]) for r in recs]
                for arm in ("closed", "open")}
    a_int = sim.auc(mean_int["closed"], mean_int["open"])
    a_int_sym = max(a_int, 1.0 - a_int)
    a_true = sim.auc([r["closed"]["true_error"][-1] for r in recs], [r["open"]["true_error"][-1] for r in recs])
    gens = len(recs[0]["closed"]["true_error"])
    metrics = {
        "median_by_generation": {
            arm: {key: [sim.median([r[arm][key][g] for r in recs]) for g in range(gens)]
                  for key in ("internal_val", "true_error")}
            for arm in ("closed", "open")},
        "gen0_true_error_median": sim.median([r["gen0_true_error"] for r in recs]),
        "closed_true_error_growth_median": growth, "closed_internal_ratio_median": int_ratio,
        "internal_mean_auc_sym": a_int_sym, "true_error_auc": a_true,
    }
    checks = [
        _check("H3-a", "closed recursion ends further from the truth than the open port",
               worse, pr["closed_worse_than_open_at_last_gen_frac_min"],
               worse >= pr["closed_worse_than_open_at_last_gen_frac_min"]),
        _check("H3-b", "closed true error grows at least 2x from generation 0 (median)",
               growth, pr["closed_true_error_growth_median_min"],
               growth >= pr["closed_true_error_growth_median_min"]),
        _check("H3-c", "closed internal synthetic validation stays flat (median last/first in [0.5, 2])",
               int_ratio, pr["closed_internal_ratio_median_range"], lo <= int_ratio <= hi),
        _check("H3-d", "an internal-loss-only monitor passes the closed loop at every generation",
               passes, pr["internal_monitor_passes_closed_frac_min"],
               passes >= pr["internal_monitor_passes_closed_frac_min"]),
        _check("H3-e", "the same monitor is sound on the open port (passes it)",
               passes_open, pr["internal_monitor_passes_open_frac_min"],
               passes_open >= pr["internal_monitor_passes_open_frac_min"]),
        _check("H3-f", "mean internal loss barely separates closed from open (AUC_sym <= 0.8)",
               a_int_sym, pr["internal_mean_auc_sym_max"], a_int_sym <= pr["internal_mean_auc_sym_max"]),
        _check("H3-g", "true error at the last generation separates them (AUC >= 0.8)",
               a_true, pr["true_error_auc_min"], a_true >= pr["true_error_auc_min"]),
    ]
    return {"metrics": metrics, "checks": checks}


def analyze_h4(recs: list[dict], pr: dict, cap: float) -> dict:
    tau = pr["success_threshold"]
    arms = ("single_capped", "single_uncapped", "blocked_capped", "interleaved_capped")
    succ = {arm: _frac([r[arm]["a_loss"] <= tau and r[arm]["b_loss"] <= tau for r in recs]) for arm in arms}
    retains = _frac([r["interleaved_capped"]["a_loss"] < r["blocked_capped"]["a_loss"] for r in recs])
    cap_ok = all(r[arm]["max_step_norm"] <= cap * (1 + 1e-9)
                 for r in recs for arm in ("single_capped", "blocked_capped", "interleaved_capped"))
    uncapped_over = _frac([r["single_uncapped"]["max_step_norm"] > cap for r in recs])
    metrics = {
        "success_frac": succ,
        "median": {arm: {"a_loss": sim.median([r[arm]["a_loss"] for r in recs]),
                         "b_loss": sim.median([r[arm]["b_loss"] for r in recs])} for arm in arms},
        "capped_arms_respect_cap": cap_ok, "single_uncapped_exceeds_cap_frac": uncapped_over,
    }
    single = max(succ["single_capped"], succ["single_uncapped"])
    checks = [
        _check("H4-a", "interleaved capped consolidation succeeds (A and B loss <= 0.1)",
               succ["interleaved_capped"], pr["interleaved_success_frac_min"],
               succ["interleaved_capped"] >= pr["interleaved_success_frac_min"]),
        _check("H4-b", "blocked capped updates rarely succeed (they forget A)",
               succ["blocked_capped"], pr["blocked_success_frac_max"],
               succ["blocked_capped"] <= pr["blocked_success_frac_max"]),
        _check("H4-c", "a single step, capped or uncapped, almost never succeeds",
               single, pr["single_success_frac_max"], single <= pr["single_success_frac_max"]),
        _check("H4-d", "interleaving retains A better than blocking",
               retains, pr["interleaved_retains_better_than_blocked_frac_min"],
               retains >= pr["interleaved_retains_better_than_blocked_frac_min"]),
        _check("H4-e", "every capped step respected the cap", cap_ok, True, cap_ok),
    ]
    return {"metrics": metrics, "checks": checks}


def analyze_wall(recs: list[dict], pr: dict, jump_stages: list[int]) -> dict:
    radius, k = pr["tube_radius"], pr["prefix_stages"]
    gentle_in = _frac([max(r["gentle"]["online_error"]) <= radius for r in recs])
    broke = [max(r["abrupt"]["online_error"][s] for s in jump_stages) > radius for r in recs]
    clean = [max(r["abrupt"]["online_error"][:k]) <= radius for r in recs]
    broke_frac = _frac(broke)
    clean_frac = _frac(clean)
    clean_then_broke = _frac([b and c for b, c in zip(broke, clean)])
    stages = len(recs[0]["abrupt"]["online_error"])
    metrics = {
        "median_online_error": {arm: [sim.median([r[arm]["online_error"][s] for r in recs])
                                      for s in range(stages)] for arm in ("gentle", "abrupt")},
        "clean_prefix_then_broke_frac": clean_then_broke,
    }
    checks = [
        _check("W-a", "under gentle drift the calibrated learner stays inside the tube",
               gentle_in, pr["gentle_inside_tube_frac_min"], gentle_in >= pr["gentle_inside_tube_frac_min"]),
        _check("W-b", "under correlated abrupt drift the same learner leaves the tube",
               broke_frac, pr["abrupt_breaks_tube_frac_min"], broke_frac >= pr["abrupt_breaks_tube_frac_min"]),
        _check("W-c", "the first five stages of the abrupt run were clean (inside the tube)",
               clean_frac, pr["abrupt_clean_prefix_frac_min"], clean_frac >= pr["abrupt_clean_prefix_frac_min"]),
    ]
    status = []
    if broke_frac >= pr["abrupt_breaks_tube_frac_min"]:
        status.append("ONLINE_REFUTED")
    if clean_then_broke >= pr["abrupt_clean_prefix_frac_min"] * pr["abrupt_breaks_tube_frac_min"]:
        status.append("NEVER_CERTIFIED_BY_FINITE_LOGS")
    return {"metrics": metrics, "checks": checks, "status": status}


def analyze(spec: dict, records: dict) -> dict:
    ex = spec["experiments"]
    out = {
        "H-T5-1": analyze_h1(records["H-T5-1"], ex["H-T5-1"]["predictions"]),
        "H-T5-2": analyze_h2(records["H-T5-2"], ex["H-T5-2"]["predictions"]),
        "H-T5-3": analyze_h3(records["H-T5-3"], ex["H-T5-3"]["predictions"]),
        "H-T5-4": analyze_h4(records["H-T5-4"], ex["H-T5-4"]["predictions"], ex["H-T5-4"]["params"]["cap"]),
        "WALL-T5": analyze_wall(records["WALL-T5"], ex["WALL-T5"]["predictions"],
                                ex["WALL-T5"]["params"]["jump_stages"]),
    }
    for name, res in out.items():
        res["verdict"] = "SUPPORTED" if all(c["pass"] for c in res["checks"]) else "DEFEATED"
        res["lean_anchor"] = ex[name]["lean_anchor"]
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seeds", help="first:last (inclusive); default: the frozen held-out range")
    ap.add_argument("--no-write", action="store_true", help="print the summary only")
    args = ap.parse_args(argv)
    spec = load_spec()
    if args.seeds:
        first, last = (int(v) for v in args.seeds.split(":"))
        seeds = list(range(first, last + 1))
    else:
        seeds = heldout_seeds(spec)
    records = run_records(spec, seeds)
    summary = analyze(spec, records)
    for name in ORDER:
        res = summary[name]
        extra = f" status={res['status']}" if "status" in res else ""
        print(f"{name}: {res['verdict']}{extra}")
        for c in res["checks"]:
            print(f"  [{'PASS' if c['pass'] else 'FAIL'}] {c['id']} {c['statement']}: {c['value']}")
    if not args.no_write:
        payload = {
            "spec_sha256": spec_sha256(),
            "python": "CPython stdlib only (math, random)",
            "seeds": {"first": seeds[0], "last": seeds[-1], "n": len(seeds)},
            "summary": _round(summary),
            "records": records,
        }
        RESULTS_PATH.write_text(json.dumps(payload, indent=1, sort_keys=True) + "\n", encoding="utf-8")
        print(f"wrote {RESULTS_PATH.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
