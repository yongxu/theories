"""Run the HA2-T1 held-out stress lab and write `results.json` and `RESULTS.md`.

Usage (from the repository root):
    python3 -B -O experiments/aesthetic-cognition-mirror-lab/t1_negative_aesthetics/run_lab.py [--seeds held-out|calibration]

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
    out: Dict[str, Dict[str, List[Dict[str, object]]]] = {"H1": {}, "H2": {}, "H3": {}, "H4": {}, "WALL-T1": {}}
    for arm in sim.H1_ARMS:
        out["H1"][arm] = [sim.run_satiation(s, arm) for s in seeds]
    for arm in sim.H2_ARMS:
        out["H2"][arm] = [sim.run_landscape(s, arm) for s in seeds]
    for arm in sim.H3_ARMS:
        out["H3"][arm] = [sim.run_trauma(s, arm) for s in seeds]
    for arm in sim.H4_ARMS:
        out["H4"][arm] = [sim.run_craft(s, arm) for s in seeds]
    for arm in sim.WALL_ARMS:
        out["WALL-T1"][arm] = [sim.run_wall(s, arm) for s in seeds]
    return out


def summarize(raw: Dict[str, Dict[str, List[Dict[str, object]]]]) -> Dict[str, Dict[str, float]]:
    h1, h2, h3, h4, w = raw["H1"], raw["H2"], raw["H3"], raw["H4"], raw["WALL-T1"]

    def tong(r: Dict[str, object]) -> bool:
        return r["diversity"] == 1 and not r["breached"]

    def he(r: Dict[str, object]) -> bool:
        return int(r["diversity"]) >= 10 and not r["breached"]

    def luan(r: Dict[str, object]) -> bool:
        return bool(r["breached"]) and bool(r["breach_persistent"])

    def frac(rows: List[Dict[str, object]], pred) -> float:
        return sum(1 for r in rows if pred(r)) / len(rows)

    return {
        "H1": {
            "zero_tong_rate": frac(h1["ZeroRepulsion"], tong),
            "zero_he_rate": frac(h1["ZeroRepulsion"], he),
            "bounded_he_rate": frac(h1["BoundedRepulsion"], he),
            "bounded_breach_rate": sim.rate(h1["BoundedRepulsion"], "breached"),
            "excess_luan_rate": frac(h1["ExcessRepulsion"], luan),
        },
        "H2": {
            "monotone_cross_rate": sim.rate(h2["MonotoneClimber"], "crossed"),
            "funded_cross_rate": sim.rate(h2["FundedExcursion"], "crossed"),
            "funded_floor_kept_rate": sim.rate(h2["FundedExcursion"], "floor_kept"),
            "unfunded_cross_rate": sim.rate(h2["UnfundedExcursion"], "crossed"),
        },
        "H3": {
            "sub_headroom_intact_rate": sim.rate(h3["SubHeadroomShocks"], "always_at_res0"),
            "over_headroom_persistent_rate": sim.rate(h3["OverHeadroomFirstShock"], "below_from_first_on"),
        },
        "H4": {
            "wabi_survival_rate": sim.rate(h4["WabiSabi"], "survived"),
            "dead_survival_rate": sim.rate(h4["DeadPerfection"], "survived"),
            "chaotic_survival_rate": sim.rate(h4["ChaoticBreakdown"], "survived"),
            "wabi_mean_cocreation": sum(float(r["cocreation_rate"]) for r in h4["WabiSabi"]) / len(h4["WabiSabi"]),
            "dead_mean_cocreation": sum(float(r["cocreation_rate"]) for r in h4["DeadPerfection"]) / len(h4["DeadPerfection"]),
        },
        "WALL-T1": {
            "low_variance_breach_rate": sim.rate(w["LowShockVariance"], "breached"),
            "high_variance_breach_rate": sim.rate(w["HighShockVariance"], "breached"),
        },
    }


def hits(rate: float, n: int) -> int:
    return int(round(rate * n))


def evaluate(summary: Dict[str, Dict[str, float]], spec: Dict[str, object], n: int) -> Dict[str, Dict[str, object]]:
    th = spec["thresholds"]  # type: ignore[index]
    p_max = float(th["fisher_p_max"])  # type: ignore[index]
    s1, s2, s3, s4, sw = summary["H1"], summary["H2"], summary["H3"], summary["H4"], summary["WALL-T1"]
    verdicts: Dict[str, Dict[str, object]] = {}

    p1 = sim.fisher_one_sided(hits(s1["bounded_he_rate"], n), n, hits(s1["zero_he_rate"], n), n)
    ok1 = (
        s1["zero_tong_rate"] >= th["H1"]["zero_tong_min"]
        and s1["bounded_he_rate"] >= th["H1"]["bounded_he_min"]
        and s1["bounded_breach_rate"] <= th["H1"]["bounded_breach_max"]
        and s1["excess_luan_rate"] >= th["H1"]["excess_luan_min"]
        and p1 < p_max
    )
    verdicts["H1"] = {"verdict": "PASS" if ok1 else "UNEXPECTED", "fisher_p_bounded_vs_zero_he": p1}

    p2 = sim.fisher_one_sided(hits(s2["funded_cross_rate"], n), n, hits(s2["monotone_cross_rate"], n), n)
    ok2 = (
        s2["monotone_cross_rate"] <= th["H2"]["monotone_cross_max"]
        and s2["funded_cross_rate"] >= th["H2"]["funded_cross_min"]
        and s2["funded_floor_kept_rate"] >= th["H2"]["funded_floor_kept_min"]
        and s2["unfunded_cross_rate"] <= th["H2"]["unfunded_cross_max"]
        and p2 < p_max
    )
    verdicts["H2"] = {"verdict": "PASS" if ok2 else "UNEXPECTED", "fisher_p_funded_vs_monotone": p2}

    p3 = sim.fisher_one_sided(
        hits(s3["over_headroom_persistent_rate"], n), n, n - hits(s3["sub_headroom_intact_rate"], n), n
    )
    ok3 = (
        s3["sub_headroom_intact_rate"] >= th["H3"]["sub_headroom_intact_min"]
        and s3["over_headroom_persistent_rate"] >= th["H3"]["over_headroom_persistent_min"]
        and p3 < p_max
    )
    verdicts["H3"] = {"verdict": "PASS" if ok3 else "UNEXPECTED", "fisher_p_trauma_vs_sub_headroom_loss": p3}

    p4 = sim.fisher_one_sided(hits(s4["wabi_survival_rate"], n), n, hits(s4["dead_survival_rate"], n), n)
    ok4 = (
        s4["wabi_survival_rate"] >= th["H4"]["wabi_survival_min"]
        and s4["dead_survival_rate"] <= th["H4"]["dead_survival_max"]
        and s4["chaotic_survival_rate"] <= th["H4"]["chaotic_survival_max"]
        and s4["wabi_mean_cocreation"] >= th["H4"]["wabi_cocreation_min"]
        and s4["dead_mean_cocreation"] <= th["H4"]["dead_cocreation_max"]
        and p4 < p_max
    )
    verdicts["H4"] = {"verdict": "PASS" if ok4 else "UNEXPECTED", "fisher_p_wabi_vs_dead": p4}

    pw = sim.fisher_one_sided(
        hits(sw["high_variance_breach_rate"], n), n, hits(sw["low_variance_breach_rate"], n), n
    )
    okw = (
        sw["low_variance_breach_rate"] <= th["WALL-T1"]["low_variance_breach_max"]
        and sw["high_variance_breach_rate"] >= th["WALL-T1"]["high_variance_breach_min"]
        and pw < p_max
    )
    verdicts["WALL-T1"] = {
        "verdict": "WALL CONFIRMED" if okw else "UNEXPECTED",
        "fisher_p_high_vs_low_variance": pw,
    }
    return verdicts


def render_markdown(spec: Dict[str, object], summary: Dict[str, Dict[str, float]], verdicts: Dict[str, Dict[str, object]], n: int) -> str:
    lines = [
        "# HA2-T1 stress lab results (held-out seeds)",
        "",
        f"Spec version `{spec['version']}`, frozen `{spec['frozen_utc']}`; `N = {n}` per arm, "
        f"seeds `{spec['seeds']['held_out_start']}..{spec['seeds']['held_out_start'] + n - 1}`. "  # type: ignore[index]
        "Generated by `run_lab.py`; do not hand-edit.",
        "",
        "| Hypothesis | Verdict | Rates | One-sided Fisher p |",
        "|---|---|---|---|",
    ]
    for key in ("H1", "H2", "H3", "H4", "WALL-T1"):
        rates = ", ".join(f"`{k}` = {v:.3f}" for k, v in summary[key].items())
        p_items = [v for k, v in verdicts[key].items() if k.startswith("fisher")]
        p_text = f"{p_items[0]:.2e}" if p_items else "-"
        lines.append(f"| {key} | **{verdicts[key]['verdict']}** | {rates} | {p_text} |")
    lines += [
        "",
        "Reading: H1–H4 test the four theorems' premises under randomized parameters and added noise; "
        "WALL-T1 is a pre-registered failure wall: an excursion planned inside the headroom, hit by "
        "external shocks after commitment, crosses the trauma line at a rate the plan does not bound. "
        "`WALL CONFIRMED` means the wall appeared as pre-registered. Any `UNEXPECTED` is reported "
        "as is; the spec and frozen files are not edited after the held-out run.",
        "",
    ]
    return "\n".join(lines)


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seeds", choices=("held-out", "calibration"), default="held-out")
    args = parser.parse_args(argv)
    spec = load_spec()
    n = int(spec["n_per_arm"])  # type: ignore[arg-type]
    if args.seeds == "calibration":
        seeds = seed_block(int(spec["seeds"]["calibration_start"]), int(spec["seeds"]["calibration_n"]))  # type: ignore[index]
        summary = summarize(collect(seeds))
        print(json.dumps(summary, indent=2))
        return 0
    bad = check_frozen(spec)
    if bad:
        print(f"refusing to run: frozen files changed since FREEZE-SPEC.json: {bad}", file=sys.stderr)
        return 2
    seeds = seed_block(int(spec["seeds"]["held_out_start"]), n)  # type: ignore[index]
    summary = summarize(collect(seeds))
    verdicts = evaluate(summary, spec, n)
    results = {
        "row": "HA2",
        "track": "T1",
        "spec_version": spec["version"],
        "n_per_arm": n,
        "seeds": seeds,
        "summary": summary,
        "verdicts": verdicts,
    }
    (HERE / "results.json").write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render_markdown(spec, summary, verdicts, n), encoding="utf-8")
    print(json.dumps(verdicts, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
