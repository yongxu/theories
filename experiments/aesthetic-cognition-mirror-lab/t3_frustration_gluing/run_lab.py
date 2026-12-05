#!/usr/bin/env python3
"""Pre-registered held-out runner for `t3_frustration_gluing` (`HA2-T3`, `v1.0.0`).

Strictly `-O`-safe: every check goes through `require`.

    python3 -B -O run_lab.py --calibrate   # dev calibration seeds only; prints metrics, writes nothing
    python3 -B -O run_lab.py --freeze      # writes FREEZE-SPEC.json (hashes + criteria); refuses to overwrite
    python3 -B -O run_lab.py               # verifies the freeze, runs the held-out seeds, writes results

The thresholds in `PRE_REGISTERED` were set from the dev calibration seeds and from the theory
stated in `PROTOCOL.md`, before any held-out seed was evaluated. The held-out run reads its
criteria from `FREEZE-SPEC.json` and refuses to start if a frozen file has changed.
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import sim  # noqa: E402

LAB = "t3_frustration_gluing"
ROW = "HA2-T3"
VERSION = "1.0.0"
N_PER_ARM = 80
HELD_OUT_START = 75301
UNIT_TEST_SEEDS = [98301, 98302, 98303, 98304]
CALIBRATION_START = 98305
CALIBRATION_COUNT = 40
FROZEN_FILES = ["PROTOCOL.md", "sim.py", "run_lab.py", "test_lab.py"]

PRE_REGISTERED = {
    "H-T3-1": {
        "statement": (
            "For every cycle length L in {3, 5, 7, 12, 19, 31} and every seed: no closing "
            "step-error vector, and no point on a closure-preserving descent path, has worst-edge "
            "error below |h|/L; the equal spread attains |h|/L; the wolf vector carries exactly "
            "L times |h|/L; the descent ends at the floor; and the median ratio of a random "
            "closing vector's worst edge to the floor is strictly increasing in L."
        ),
        "thresholds": {
            "floor_violations_max": 0,
            "equal_attains_rate_min": 1.0,
            "wolf_ratio_is_length_rate_min": 1.0,
            "descent_reaches_floor_rate_min": 1.0,
            "median_random_ratio_strictly_increasing": True,
        },
    },
    "H-T3-2": {
        "statement": (
            "On connected random 3-regular graphs with 14 vertices: an assignment meeting every "
            "edge exists exactly when no fundamental cycle has odd holonomy (all three arms); "
            "gauge-planted defects always have one; all-disagreement defects are frustrated in at "
            "least 95% of graphs; the exact minimum never exceeds the number of frustrated "
            "fundamental cycles; and the mean exact unmet fraction of the all-disagreement arm "
            "lies in the calibrated band."
        ),
        "thresholds": {
            "holonomy_potential_agreement_min": 1.0,
            "planted_potential_rate_min": 1.0,
            "antiferro_frustrated_rate_min": 0.95,
            "min_le_cycles_rate_min": 1.0,
            "antiferro_mean_unsat_fraction_band": [0.09, 0.16],
        },
    },
    "H-T3-3": {
        "statement": (
            "The mean-field energy of the midpoint of two exact ground states (the second taken "
            "as its nearer copy under the global flip) exceeds the ground energy by exactly "
            "(e_in - 2 u_in) / 2 and is never below it, on the all-disagreement cubic instances "
            "and on odd-holonomy cycles of every length L in {3, 5, 7, 12, 19, 31}. On the cubic "
            "instances with two ground states at least two flips apart (at least half of the "
            "seeds), the midpoint of the farthest pair is strictly worse than both endpoints in "
            "at least 80% of them. On the cycles the farthest pair has spike exactly "
            "(floor(L/2) - 1) / 2, and ground states whose unmet edges are neighbours are one "
            "flip apart and interpolate at no cost (the declared flat-valley wall; at L = 3 "
            "every pair is such a pair)."
        ),
        "thresholds": {
            "formula_agreement_rate_min": 1.0,
            "min_spike_floor": -1e-9,
            "eligible_far_min": 40,
            "far_dead_zone_rate_min": 0.80,
            "cycle_far_law_rate_min": 1.0,
            "cycle_adjacent_flat_rate_min": 1.0,
        },
    },
    "H-T3-4": {
        "statement": (
            "WALL-T3. On the frustrated block ring (13 blocks of 5 spins, exact minimum 1): "
            "single-flip greedy descent reaches the minimum in at most 10% of seeds; descent with "
            "block-run cluster moves up to half the ring reaches it in at least 95%; descent with "
            "single-block cluster moves only (the declared failure arm) reaches it in at most 60%, "
            "and each of its failures ends with at least three unmet ring bonds no two of which "
            "are adjacent; no arm ever ends below energy 1; and the paired difference between "
            "full cluster moves and greedy descent has exact McNemar p below 0.001. Second "
            "declared failure wall, on the 14-vertex cubic all-disagreement graphs where no "
            "block structure is given: single-flip greedy descent stays above the exact minimum "
            "in at least 20% of seeds, and edge-pair cluster moves rescue none of them."
        ),
        "thresholds": {
            "greedy_ground_rate_max": 0.10,
            "cluster_full_ground_rate_min": 0.95,
            "bounded_ground_rate_max": 0.60,
            "bounded_failure_structure_rate_min": 1.0,
            "energy_floor_rate_min": 1.0,
            "mcnemar_p_max": 0.001,
            "natural_greedy_trap_rate_min": 0.20,
            "natural_pair_rescues_max": 0,
        },
    },
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rate(rows: list[dict], key: str) -> float:
    require(len(rows) > 0, f"rate of {key!r} over no rows")
    return sum(1 for r in rows if r[key]) / len(rows)


def mean(values: list[float]) -> float:
    require(len(values) > 0, "mean of an empty list")
    return sum(values) / len(values)


def held_out_seeds() -> list[int]:
    return list(range(HELD_OUT_START, HELD_OUT_START + N_PER_ARM))


def calibration_seeds() -> list[int]:
    return list(range(CALIBRATION_START, CALIBRATION_START + CALIBRATION_COUNT))


# ---------------------------------------------------------------------------------------------
# Metrics (no thresholds)
# ---------------------------------------------------------------------------------------------

def metrics_h1(seeds: list[int]) -> dict:
    by_length = {}
    floor_violations = 0
    all_rows: list[dict] = []
    for length in sim.CYCLE_LENGTHS:
        rows = [sim.evaluate_cycle(seed, length) for seed in seeds]
        all_rows.extend(rows)
        violations = sum(1 for r in rows if not r["floor_respected"])
        floor_violations += violations
        by_length[str(length)] = {
            "floor_violations": violations,
            "median_random_ratio": round(sim.median([r["random_ratio"] for r in rows]), 6),
            "max_descent_ratio": max(r["descent_ratio"] for r in rows),
            "wolf_ratio": round(mean([r["wolf_ratio"] for r in rows]), 9),
        }
    medians = [by_length[str(length)]["median_random_ratio"] for length in sim.CYCLE_LENGTHS]
    return {
        "runs": len(all_rows),
        "floor_violations": floor_violations,
        "equal_attains_rate": rate(all_rows, "equal_attains"),
        "wolf_ratio_is_length_rate": rate(all_rows, "wolf_ratio_is_length"),
        "descent_reaches_floor_rate": rate(all_rows, "descent_reaches_floor"),
        "median_random_ratio_by_length": medians,
        "median_random_ratio_strictly_increasing": all(
            medians[i] < medians[i + 1] for i in range(len(medians) - 1)
        ),
        "max_closure_error": max(
            max(r["closure_error"], r["descent_closure_error"]) for r in all_rows
        ),
        "by_length": by_length,
    }


def metrics_h2(seeds: list[int]) -> dict:
    rows = {arm: [sim.evaluate_graph_instance(seed, arm) for seed in seeds] for arm in sim.GRAPH_ARMS}
    everything = [r for arm in sim.GRAPH_ARMS for r in rows[arm]]
    return {
        "instances": len(everything),
        "holonomy_potential_agreement": rate(everything, "holonomy_potential_agree"),
        "min_le_cycles_rate": rate(everything, "min_le_frustrated_cycles"),
        "tree_unsat_equals_cycles_rate": rate(everything, "tree_unsat_equals_cycles"),
        "planted_potential_rate": rate(rows["gauge_planted"], "has_potential"),
        "planted_zero_holonomy_rate": rate(rows["gauge_planted"], "zero_holonomy"),
        "antiferro_frustrated_rate": 1.0 - rate(rows["antiferro"], "has_potential"),
        "random_sign_frustrated_rate": 1.0 - rate(rows["random_sign"], "has_potential"),
        "antiferro_mean_unsat_fraction": round(
            mean([r["unsat_fraction"] for r in rows["antiferro"]]), 6
        ),
        "antiferro_min_unsat_histogram": histogram([r["min_unsat"] for r in rows["antiferro"]]),
        "random_sign_min_unsat_histogram": histogram(
            [r["min_unsat"] for r in rows["random_sign"]]
        ),
        "mean_frustrated_cycles": {
            arm: round(mean([r["frustrated_cycles"] for r in rows[arm]]), 4)
            for arm in sim.GRAPH_ARMS
        },
        "antiferro_mean_ground_states": round(
            mean([r["ground_states"] for r in rows["antiferro"]]), 3
        ),
    }


def histogram(values: list[int]) -> dict:
    out: dict[str, int] = {}
    for v in sorted(values):
        out[str(v)] = out.get(str(v), 0) + 1
    return out


def metrics_h3(seeds: list[int]) -> dict:
    rows = [sim.evaluate_interpolation(seed) for seed in seeds]
    eligible = [r for r in rows if r["has_far_pair"]]
    cycles = {
        length: [sim.evaluate_cycle_interpolation(seed, length) for seed in seeds]
        for length in sim.CYCLE_LENGTHS
    }
    cycle_rows = [r for length in sim.CYCLE_LENGTHS for r in cycles[length]]
    both = rows + cycle_rows
    return {
        "instances": len(rows),
        "pairs_evaluated": sum(r["pairs_evaluated"] for r in rows),
        "formula_agreement_rate": sum(1 for r in both if r["formula_max_error"] <= sim.TOL)
        / len(both),
        "formula_max_error": max(r["formula_max_error"] for r in both),
        "endpoints_at_ground_rate": rate(rows, "endpoints_at_ground"),
        "min_spike": min(r["min_spike"] for r in both),
        "eligible_far": len(eligible),
        "far_dead_zone_rate": (rate(eligible, "far_dead_zone") if eligible else 0.0),
        "mean_far_distance": (
            round(mean([r["far_distance"] for r in eligible]), 4) if eligible else 0.0
        ),
        "mean_far_spike": (round(mean([r["far_spike"] for r in eligible]), 4) if eligible else 0.0),
        "any_dead_zone_rate": rate(rows, "any_dead_zone"),
        "independent_flip_pairs": sum(r["independent_flip_pairs"] for r in rows),
        "independent_max_abs_spike": max(r["independent_max_abs_spike"] for r in rows),
        "ground_states_truncated": sum(1 for r in rows if r["ground_states_truncated"]),
        "cycle_runs": len(cycle_rows),
        "cycle_ground_energy_one_rate": rate(cycle_rows, "ground_energy_one"),
        "cycle_adjacent_pairs": sum(r["adjacent_pairs"] for r in cycle_rows),
        "cycle_adjacent_flat_rate": sum(
            1 for r in cycle_rows if r["adjacent_flat"] and r["adjacent_all_distance_one"]
        )
        / len(cycle_rows),
        "cycle_far_law_rate": sum(
            1 for r in cycle_rows if r["far_law_holds"] and r["extra_law_holds"]
        )
        / len(cycle_rows),
        "cycle_far_spike_by_length": [
            round(mean([r["far_spike"] for r in cycles[length]]), 6)
            for length in sim.CYCLE_LENGTHS
        ],
    }


def metrics_h4(seeds: list[int]) -> dict:
    rows = [sim.evaluate_block_ring(seed) for seed in seeds]
    arms = {arm: [r["arms"][arm] for r in rows] for arm in sim.RING_ARMS}
    n10 = sum(
        1
        for r in rows
        if r["arms"]["cluster_full"]["ground"] and not r["arms"]["greedy_single_flip"]["ground"]
    )
    n01 = sum(
        1
        for r in rows
        if r["arms"]["greedy_single_flip"]["ground"] and not r["arms"]["cluster_full"]["ground"]
    )
    bounded_failures = [a for a in arms["cluster_bounded_J1"] if not a["ground"]]
    structured = [a for a in bounded_failures if a["walls"] >= 3 and a["min_wall_gap"] >= 2]
    all_arm_rows = [a for arm in sim.RING_ARMS for a in arms[arm]]
    natural = [r["natural"] for r in rows]
    return {
        "seeds": len(rows),
        "spins": rows[0]["spins"],
        "edges": rows[0]["edges"],
        "mean_initial_energy": round(mean([r["initial_energy"] for r in rows]), 3),
        "greedy_ground_rate": rate(arms["greedy_single_flip"], "ground"),
        "cluster_full_ground_rate": rate(arms["cluster_full"], "ground"),
        "bounded_ground_rate": rate(arms["cluster_bounded_J1"], "ground"),
        "mean_final_energy": {
            arm: round(mean([a["energy"] for a in arms[arm]]), 4) for arm in sim.RING_ARMS
        },
        "greedy_walls_histogram": histogram([a["walls"] for a in arms["greedy_single_flip"]]),
        "bounded_walls_histogram": histogram([a["walls"] for a in arms["cluster_bounded_J1"]]),
        "energy_floor_rate": sum(1 for a in all_arm_rows if a["energy"] >= 1) / len(all_arm_rows),
        "consensus_rate": rate(all_arm_rows, "consensus"),
        "bounded_failures": len(bounded_failures),
        "bounded_failure_structure_rate": (
            len(structured) / len(bounded_failures) if bounded_failures else 1.0
        ),
        "n10": n10,
        "n01": n01,
        "mcnemar_p": sim.mcnemar_exact_p(n10, n01),
        "natural_greedy_trap_rate": rate(natural, "greedy_trapped"),
        "natural_pair_rescues": sum(1 for n in natural if n["pair_rescued"]),
        "natural_glass": {
            "greedy_trap_rate": rate(natural, "greedy_trapped"),
            "pair_cluster_trap_rate": rate(natural, "pair_trapped"),
            "mean_greedy_excess": round(
                mean([n["greedy_energy"] - n["min_unsat"] for n in natural]), 4
            ),
            "mean_pair_cluster_excess": round(
                mean([n["pair_energy"] - n["min_unsat"] for n in natural]), 4
            ),
        },
    }


def compute_metrics(seeds: list[int]) -> dict:
    return {
        "H-T3-1": metrics_h1(seeds),
        "H-T3-2": metrics_h2(seeds),
        "H-T3-3": metrics_h3(seeds),
        "H-T3-4": metrics_h4(seeds),
    }


# ---------------------------------------------------------------------------------------------
# Judgement against the frozen thresholds
# ---------------------------------------------------------------------------------------------

def judge(metrics: dict, criteria: dict) -> dict:
    m1, t1 = metrics["H-T3-1"], criteria["H-T3-1"]["thresholds"]
    m2, t2 = metrics["H-T3-2"], criteria["H-T3-2"]["thresholds"]
    m3, t3 = metrics["H-T3-3"], criteria["H-T3-3"]["thresholds"]
    m4, t4 = metrics["H-T3-4"], criteria["H-T3-4"]["thresholds"]
    band = t2["antiferro_mean_unsat_fraction_band"]
    checks = {
        "H-T3-1": {
            "floor_never_violated": m1["floor_violations"] <= t1["floor_violations_max"],
            "equal_spread_attains": m1["equal_attains_rate"] >= t1["equal_attains_rate_min"],
            "wolf_carries_L_times_floor": m1["wolf_ratio_is_length_rate"]
            >= t1["wolf_ratio_is_length_rate_min"],
            "descent_reaches_floor": m1["descent_reaches_floor_rate"]
            >= t1["descent_reaches_floor_rate_min"],
            "random_ratio_increasing_in_L": m1["median_random_ratio_strictly_increasing"]
            == t1["median_random_ratio_strictly_increasing"],
        },
        "H-T3-2": {
            "zero_holonomy_iff_potential": m2["holonomy_potential_agreement"]
            >= t2["holonomy_potential_agreement_min"],
            "planted_always_has_potential": m2["planted_potential_rate"]
            >= t2["planted_potential_rate_min"],
            "antiferro_frustrated": m2["antiferro_frustrated_rate"]
            >= t2["antiferro_frustrated_rate_min"],
            "minimum_at_most_frustrated_cycles": m2["min_le_cycles_rate"]
            >= t2["min_le_cycles_rate_min"],
            "antiferro_unsat_fraction_in_band": band[0]
            <= m2["antiferro_mean_unsat_fraction"]
            <= band[1],
        },
        "H-T3-3": {
            "spike_formula_agrees": m3["formula_agreement_rate"]
            >= t3["formula_agreement_rate_min"],
            "midpoint_never_below_ground": m3["min_spike"] >= t3["min_spike_floor"],
            "enough_eligible_instances": m3["eligible_far"] >= t3["eligible_far_min"],
            "far_pair_dead_zone": m3["far_dead_zone_rate"] >= t3["far_dead_zone_rate_min"],
            "cycle_far_spike_law": m3["cycle_far_law_rate"] >= t3["cycle_far_law_rate_min"],
            "flat_valley_wall_holds": m3["cycle_adjacent_flat_rate"]
            >= t3["cycle_adjacent_flat_rate_min"],
        },
        "H-T3-4": {
            "greedy_trapped": m4["greedy_ground_rate"] <= t4["greedy_ground_rate_max"],
            "full_cluster_escapes": m4["cluster_full_ground_rate"]
            >= t4["cluster_full_ground_rate_min"],
            "bounded_cluster_fails": m4["bounded_ground_rate"] <= t4["bounded_ground_rate_max"],
            "bounded_failures_structured": m4["bounded_failure_structure_rate"]
            >= t4["bounded_failure_structure_rate_min"],
            "odd_cycle_floor_never_beaten": m4["energy_floor_rate"]
            >= t4["energy_floor_rate_min"],
            "paired_difference_significant": m4["mcnemar_p"] < t4["mcnemar_p_max"],
            "natural_glass_traps_greedy": m4["natural_greedy_trap_rate"]
            >= t4["natural_greedy_trap_rate_min"],
            "pair_cluster_rescues_none": m4["natural_pair_rescues"]
            <= t4["natural_pair_rescues_max"],
        },
    }
    verdicts = {}
    for key, parts in checks.items():
        failed = sorted(name for name, ok in parts.items() if not ok)
        verdicts[key] = {
            "status": "SUPPORTED" if not failed else "UNEXPECTED",
            "checks": parts,
            "failed_checks": failed,
        }
    return verdicts


# ---------------------------------------------------------------------------------------------
# Freeze, run, report
# ---------------------------------------------------------------------------------------------

def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def write_freeze() -> int:
    freeze_path = HERE / "FREEZE-SPEC.json"
    require(not freeze_path.exists(), "FREEZE-SPEC.json already exists; a freeze is not rewritten")
    require(not (HERE / "results.json").exists(), "results.json exists; freeze must come first")
    for fname in FROZEN_FILES:
        require((HERE / fname).exists(), f"missing {fname}")
    spec = {
        "schema_version": 1,
        "lab": LAB,
        "row": ROW,
        "version": VERSION,
        "frozen_utc": utc_now(),
        "n_per_arm": N_PER_ARM,
        "seeds": {
            "held_out_start": HELD_OUT_START,
            "held_out_count": N_PER_ARM,
            "dev_unit_test_seeds_disjoint": UNIT_TEST_SEEDS,
            "dev_calibration_start_disjoint": CALIBRATION_START,
            "dev_calibration_count": CALIBRATION_COUNT,
        },
        "frozen_file_sha256": {fname: sha256_file(HERE / fname) for fname in FROZEN_FILES},
        "pre_registered_criteria": PRE_REGISTERED,
    }
    freeze_path.write_text(json.dumps(spec, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"froze {LAB} {VERSION} at {spec['frozen_utc']}")
    return 0


def load_verified_spec() -> dict:
    freeze_path = HERE / "FREEZE-SPEC.json"
    require(freeze_path.exists(), "missing FREEZE-SPEC.json; run with --freeze first")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    for fname, expected in spec["frozen_file_sha256"].items():
        actual = sha256_file(HERE / fname)
        require(actual == expected, f"{fname} changed after the freeze")
    require(spec["pre_registered_criteria"] == PRE_REGISTERED, "criteria differ from the freeze")
    seeds = spec["seeds"]
    require(
        seeds["held_out_start"] == HELD_OUT_START and seeds["held_out_count"] == N_PER_ARM,
        "held-out seeds differ from the freeze",
    )
    dev = set(seeds["dev_unit_test_seeds_disjoint"]) | set(calibration_seeds())
    require(not (dev & set(held_out_seeds())), "held-out seeds overlap the dev seeds")
    return spec


def render_results(results: dict) -> str:
    verdicts = results["verdicts"]
    matched = sum(1 for v in verdicts.values() if v["status"] == "SUPPORTED")
    key_metrics = {
        "H-T3-1": [
            "floor_violations",
            "equal_attains_rate",
            "wolf_ratio_is_length_rate",
            "descent_reaches_floor_rate",
            "median_random_ratio_by_length",
        ],
        "H-T3-2": [
            "holonomy_potential_agreement",
            "planted_potential_rate",
            "antiferro_frustrated_rate",
            "min_le_cycles_rate",
            "antiferro_mean_unsat_fraction",
        ],
        "H-T3-3": [
            "formula_agreement_rate",
            "min_spike",
            "eligible_far",
            "far_dead_zone_rate",
            "cycle_far_law_rate",
            "cycle_far_spike_by_length",
            "cycle_adjacent_flat_rate",
        ],
        "H-T3-4": [
            "greedy_ground_rate",
            "cluster_full_ground_rate",
            "bounded_ground_rate",
            "bounded_failure_structure_rate",
            "energy_floor_rate",
            "n10",
            "n01",
            "mcnemar_p",
            "natural_greedy_trap_rate",
            "natural_pair_rescues",
        ],
    }
    lines = [
        f"# Held-Out Results: `{LAB}` (`{VERSION}`)",
        "",
        f"*Executed `{results['executed_utc']}` against `FREEZE-SPEC.json` frozen "
        f"`{results['frozen_utc']}` (`N = {N_PER_ARM}`/arm, seeds "
        f"`{HELD_OUT_START}..{HELD_OUT_START + N_PER_ARM - 1}`). "
        f"Criteria matched: **{matched}/{len(verdicts)}**.*",
        "",
        "| Criterion | Status | Key Metrics |",
        "|---|---|---|",
    ]
    for key in sorted(verdicts):
        shown = {name: results["metrics"][key][name] for name in key_metrics[key]}
        lines.append(f"| `{key}` | **{verdicts[key]['status']}** | `{json.dumps(shown)}` |")
    lines.append("")
    for key in sorted(verdicts):
        failed = verdicts[key]["failed_checks"]
        if failed:
            lines.append(f"- `{key}` failed checks, reported verbatim: `{json.dumps(failed)}`")
    natural = results["metrics"]["H-T3-4"]["natural_glass"]
    m3 = results["metrics"]["H-T3-3"]
    m4 = results["metrics"]["H-T3-4"]
    lines.extend(
        [
            "",
            "## Walls and reported-only metrics",
            "",
            f"- **Bounded-cluster failure arm (`cluster_bounded_J1`, declared):** ground rate "
            f"`{m4['bounded_ground_rate']}`, `{m4['bounded_failures']}` failures, residual-wall "
            f"histogram `{json.dumps(m4['bounded_walls_histogram'])}`. A nonlocal move of bounded "
            "reach removes only adjacent pairs of unmet bonds.",
            f"- **Flat-valley wall (declared):** `{m3['cycle_adjacent_pairs']}` pairs of cycle "
            f"ground states with neighbouring unmet edges, flat rate "
            f"`{m3['cycle_adjacent_flat_rate']}`; on the cubic instances "
            f"`{m3['independent_flip_pairs']}` evaluated pairs differ on a set with no internal "
            f"edge (largest spike `{m3['independent_max_abs_spike']}`). The dead zone is not "
            "universal: compromises that differ on a set with no internal edge interpolate at no "
            "cost, and on the triangle every pair is of that kind once the global flip is allowed.",
            f"- **Natural-glass wall (declared):** on the 14-vertex cubic all-disagreement "
            f"graphs, single-flip descent stays above the exact minimum in "
            f"`{natural['greedy_trap_rate']}` of seeds (mean excess "
            f"`{natural['mean_greedy_excess']}`); adding edge-pair cluster moves leaves "
            f"`{natural['pair_cluster_trap_rate']}` (mean excess "
            f"`{natural['mean_pair_cluster_excess']}`, rescues `{m4['natural_pair_rescues']}`). "
            "No block structure is given there, and the block-run move of the ring has no "
            "counterpart.",
            "- **Scope:** finite seeds on synthetic instances; nothing here certifies a property "
            "of any system beyond the instances run.",
            "",
        ]
    )
    return "\n".join(lines)


def run_held_out() -> int:
    spec = load_verified_spec()
    metrics = compute_metrics(held_out_seeds())
    verdicts = judge(metrics, spec["pre_registered_criteria"])
    results = {
        "schema_version": 1,
        "lab": LAB,
        "row": ROW,
        "version": VERSION,
        "frozen_utc": spec["frozen_utc"],
        "executed_utc": utc_now(),
        "freeze_spec_sha256": sha256_file(HERE / "FREEZE-SPEC.json"),
        "n_per_arm": N_PER_ARM,
        "held_out_seeds": [HELD_OUT_START, HELD_OUT_START + N_PER_ARM - 1],
        "criteria_matched": sum(1 for v in verdicts.values() if v["status"] == "SUPPORTED"),
        "criteria_total": len(verdicts),
        "verdicts": verdicts,
        "metrics": metrics,
    }
    (HERE / "results.json").write_text(
        json.dumps(results, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (HERE / "RESULTS.md").write_text(render_results(results), encoding="utf-8")
    for key in sorted(verdicts):
        print(f"{key}: {verdicts[key]['status']} {verdicts[key]['failed_checks']}")
    print(f"criteria matched: {results['criteria_matched']}/{results['criteria_total']}")
    return 0


def run_calibration() -> int:
    metrics = compute_metrics(calibration_seeds())
    print(json.dumps(metrics, indent=2))
    return 0


def main(argv: list[str]) -> int:
    require(len(argv) <= 1, "at most one flag: --calibrate or --freeze")
    if argv == ["--calibrate"]:
        return run_calibration()
    if argv == ["--freeze"]:
        return write_freeze()
    require(argv == [], f"unknown flag {argv!r}")
    return run_held_out()


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
