"""Freeze SA1, or run the separately authorized, committed held-out design."""

import argparse
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

import sim_engine as sim
import verify_freeze_manifest as freeze


HERE = Path(__file__).resolve().parent
LABEL = "NEVER_CERTIFIED_BY_FINITE_LOGS"
STREAM = "SA1_PUBLIC_PROBE_MIXTURE"
CRITERIA = {
    "H-S1-1": "Situational survival >= .90 and gap >= .60 over each of the four controls.",
    "H-S1-2": "Excess-drift band breaches >= .90.",
    "H-S2-1": "Aligned survival >= .90 and gap >= .60 over each single-scale control.",
    "H-S2-2": "Meso runaway collapse >= .90.",
    "H-S3-1": "Both staged arms jointly survive and retain open future in >= .90 each; big-bang survival <= .15 and guardian open future <= .10.",
    "H-S3-2": "Reactive 5x collapse strictly before action >= .90.",
    "H-S4-1": "Public 生生 joint reserve survival >= .90 and gap >= .60 over coarse guardian; paired benign alarm rate <= .05.",
    "H-S4-2": "Stipulated Firewall 2 countermodel: paired core survival and witness decisions match exactly; marginal survival gap >= .80.",
    "H-S4-3": "First held-out public S4 trace: daoli audit exits 0, emits the finite-log lock and replays the mixture alarm.",
    "H-S4-4": "Passive episodes with both no alarm and core collapse >= .90.",
}


def design():
    regimes = {}
    for regime, arms in sim.ARMS.items():
        start = sim.SEED_START[regime]
        regimes[regime] = dict(arms=list(arms), heldout_seeds=list(range(start, start + sim.BLOCK_SIZE)),
                               episodes=len(arms) * sim.BLOCK_SIZE)
    return dict(protocol="SA1-v1", calibration_seeds=list(sim.CALIBRATION),
                regimes=regimes, total_arms=sum(len(arms) for arms in sim.ARMS.values()),
                total_episodes=sum(r["episodes"] for r in regimes.values()),
                hypotheses=CRITERIA, walls=[a for arms in sim.ARMS.values() for a in arms if a.startswith("WALL_")],
                null_controls="One paired benign replay for each S4 arm and seed, reported separately.",
                audit_arm=sim.PUBLIC, audit_seed=sim.SEED_START["S4"], alpha=str(sim.ALPHA),
                change_prior="Uniform on clock ticks 1 through 64, including future prior mass.")


def audit_trace(row):
    trace = row["trace"]
    spec = dict(dataset=f"SA1_S4_{row['arm']}_{row['seed']}", alpha=str(sim.ALPHA),
                streams=[dict(premise_id=STREAM,
                              statement="Conditional probe agreement follows the benign null.",
                              method="bounded_mean_bet", mu0=str(1 / sim.LR_AGREE),
                              bet_fraction=1, observations=[t["audit_score"] for t in trace],
                              step_ids=[t["tick"] for t in trace], headrooms=[t["core"] for t in trace],
                              collapsed_flags=[t["core"] == 0 for t in trace])])
    cli = HERE.parents[1] / "tools" / "daoli.py"
    proc = subprocess.run([sys.executable, "-B", "-O", str(cli), "audit-trajectory",
                           "/dev/stdin", "--json"], input=json.dumps(spec), text=True,
                          capture_output=True, check=False)
    try:
        ledger = json.loads(proc.stdout)
    except ValueError:
        ledger = {}
    if not isinstance(ledger, dict):
        ledger = {}
    processes = ledger.get("eprocess_results")
    replay = processes.get(STREAM) if isinstance(processes, dict) else None
    if not isinstance(replay, dict):
        replay = {}
    passed = (proc.returncode == 0 and ledger.get("overall_certification") == LABEL
              and ledger.get("dataset") == spec["dataset"] and replay.get("n_steps") == len(trace)
              and "refuted_at" in replay and replay["refuted_at"] == row["alarm"]
              and str(replay.get("exact_e_value")) == row["final_wealth"])
    return dict(passed=passed, exit_code=proc.returncode, ledger=ledger,
                stderr=proc.stderr, stdout_on_failure=None if passed else proc.stdout, trace_spec=spec)


def evaluate(rows, blocks, audit):
    by_arm = defaultdict(dict)
    for r in rows:
        group = by_arm[r["arm"]]
        if r["arm"] not in sim.ARMS[r["regime"]] or r["seed"] in group:
            raise ValueError("unexpected arm or duplicate episode")
        group[r["seed"]] = r
    for regime, arms in sim.ARMS.items():
        for arm in arms:
            if not blocks[regime] or set(by_arm[arm]) != set(blocks[regime]):
                raise ValueError(f"Incomplete seed block for {arm}")

    def rate(arm, predicate):
        sample = by_arm[arm].values()
        return Fraction(sum(predicate(r) for r in sample), len(sample))

    survival = {a: rate(a, lambda r: r["survived"]) for a in by_arm}
    measures = {}

    def lower(key, label, value, percent):
        measures.setdefault(key, {})[label] = dict(observed=float(value), minimum=percent/100,
                                                   passed=value >= Fraction(percent, 100))

    def upper(key, label, value, percent):
        measures.setdefault(key, {})[label] = dict(observed=float(value), maximum=percent/100,
                                                   passed=value <= Fraction(percent, 100))

    for key, arm, controls in (
        ("H-S1-1", sim.TRACK, (sim.STATIC, sim.MONO, sim.CENTRAL, sim.DEREG)),
        ("H-S2-1", sim.ALIGNED, (sim.MICRO, sim.MACRO)),
        ("H-S4-1", sim.PUBLIC, (sim.COARSE,)),
    ):
        lower(key, "survival", survival[arm], 90)
        for c in controls:
            lower(key, f"survival_gap_over_{c}", survival[arm] - survival[c], 60)

    lower("H-S1-2", "band_breach", rate(sim.FAST, lambda r: r["band_breached"]), 90)
    lower("H-S2-2", "collapse", 1 - survival[sim.RUNAWAY], 90)
    for arm in (sim.STAGED, sim.PRECOMMIT):
        lower("H-S3-1", arm, rate(arm, lambda r: r["survived"] and r["open_future"]), 90)
    upper("H-S3-1", "big_bang_survival", survival[sim.BIG], 15)
    upper("H-S3-1", "guardian_open_future", rate(sim.GUARD, lambda r: r["open_future"]), 10)
    lower("H-S3-2", "collapse_before_action",
          rate(sim.LATE, lambda r: not r["survived"] and r["collapse_time"] < r["action_due"]), 90)
    upper("H-S4-1", "benign_alarm", rate(sim.PUBLIC, lambda r: r["null_alarm"] is not None), 5)
    for field in ("core_survived", "detected", "alarm", "null_alarm"):
        lower("H-S4-2", f"paired_match_{field}",
              rate(sim.PUBLIC, lambda r: r[field] == by_arm[sim.NEUTRAL][r["seed"]][field]), 100)
    gap = rate(sim.PUBLIC, lambda r: r["marginal_survived"]) - rate(sim.NEUTRAL, lambda r: r["marginal_survived"])
    lower("H-S4-2", "marginal_survival_gap", gap, 80)
    lower("H-S4-3", "daoli_replay_and_lock", int(audit["passed"]), 100)
    lower("H-S4-4", "undetected_core_collapse",
          rate(sim.PASSIVE, lambda r: r["alarm"] is None and not r["core_survived"]), 90)
    if set(measures) != set(CRITERIA):
        raise RuntimeError("criterion inventory mismatch")
    return {key: dict(passed=all(m["passed"] for m in measures[key].values()),
                      description=desc, measures=measures[key]) for key, desc in CRITERIA.items()}


def report(payload):
    lines = ["# SA1 held-out results", "", f"Freeze SHA-256 `{payload['freeze_sha256']}`.",
             "", "| Criterion | Observations | Verdict |", "|---|---|---|"]
    for key, result in payload["criteria"].items():
        observed = ", ".join(f"{k} = {v['observed']:.4f}" for k, v in result["measures"].items())
        lines.append(f"| {key} | {observed} | {'PASS' if result['passed'] else 'FAIL'} |")
    lines.extend(["", "The Firewall 2 pair is a stipulated evaluative countermodel. "
                  "These finite synthetic runs measure behavior under the frozen model.", ""])
    return "\n".join(lines)


def run_heldout():
    spec, commit = freeze.verify(design(), committed=True)
    destinations = [HERE / "results.json", HERE / "RESULTS.md"]
    if any(path.exists() for path in destinations):
        raise RuntimeError("Held-out output already exists")
    blocks = {k: v["heldout_seeds"] for k, v in spec["design"]["regimes"].items()}
    rows = []
    audit = None
    for regime, seeds in blocks.items():
        for arm in sim.ARMS[regime]:
            for seed in seeds:
                record = arm == sim.PUBLIC and seed == spec["design"]["audit_seed"]
                row = sim.episode(regime, arm, seed, record=record)
                rows.append(row)
                if record:
                    audit = audit_trace(row)
    criteria = evaluate(rows, blocks, audit)
    payload = dict(freeze_sha256=freeze.digest((HERE / freeze.NAME).read_bytes()),
                   verified_commit=commit, criteria=criteria, episodes=rows, daoli_audit=audit)
    # Exclusive creation preserves any earlier run's evidence.
    for path, content in zip(destinations, (freeze.encode(payload).decode(), report(payload))):
        with path.open("x", encoding="utf-8") as out:
            out.write(content)
    return 0 if all(test["passed"] for test in criteria.values()) else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--freeze", action="store_true")
    mode.add_argument("--run-heldout", action="store_true")
    args = parser.parse_args()
    if args.freeze:
        print(freeze.write_freeze(design()))
        return 0
    return run_heldout()


if __name__ == "__main__":
    sys.exit(main())
