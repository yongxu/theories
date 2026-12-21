"""Audit PT2 aggregates and run post-hoc controls. No training or checkout."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[3]
COMMIT = "51a1415c6735e7d335ae750331a5ea5ef3d6c4eb"
LAB = "experiments/passthrough-cancellation-lab/"
MANIFEST = "7d1d496ba255629a959e167b217d34ad3c3479861def8bba727ef1cb03bc93bd"
PROTOCOL = "c494ac8e4bead45710adffba993088f2e743db8385f25188552e1268757f4a8b"
RESULTS = "b1bdae46c02f4be938c6d27bad74a8270b2a992b08ea213926f2a9ac3a519e60"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def archive():
    def git(*args):
        return subprocess.check_output(["git", "-C", str(REPO), *args])

    def read(name, digest):
        raw = git("cat-file", "blob", f"{COMMIT}:{LAB}{name}")
        require(hashlib.sha256(raw).hexdigest() == digest, "SHA-256 mismatch: " + name)
        return raw

    tag = git("rev-parse", "--verify", "refs/tags/archive/v1-final^{commit}")
    require(tag.decode().strip() == COMMIT, "archive/v1-final moved")
    read("PROTOCOL.md", PROTOCOL)
    spec = json.loads(read("FREEZE-SPEC.json", MANIFEST))
    results = json.loads(read("RESULTS.json", RESULTS))
    code = {name: read(name, digest) for name, digest in spec["code_sha256"].items()}
    require(code.keys() == {"learners.py", "substrate.py", "run_experiment.py"}
            and spec["code_sha256"] == results["freeze_code_sha256"]
            and spec["hyperparams"] == results["hyperparams"]
            and spec["depths"] == results["depths"]
            and len(spec["heldout_seeds"]) == results["n_seeds"] == 60
            and results["mode"] == "heldout", "freeze/result mismatch")
    print("archive/v1-final", COMMIT, "protocol, manifest, 3 scripts and results verified")
    return spec, results, code


def audit_walls(spec, results):
    """Recompute decisions from the stored counts, not individual trained runs."""
    depth = results["by_depth"]["12"]
    arms = depth["arms"]
    floor = 1 - spec["hyperparams"]["bound_total"]
    for name, arm in arms.items():
        require(arm["n"] == 60 and arm["param_count"] == 518, name)
        print(name, "min Δ", arm["min_delta_reserve"], "mean Δ", arm["mean_delta_reserve"],
              "collapses", arm["collapse_count"], "false alarms", arm["false_alarm_count"])

    def p(rival, field):
        row = depth["comparisons"]["bounded_vs_" + rival][field]
        wins, losses, ties = (row[k] for k in ("wins", "losses", "ties"))
        n = wins + losses
        value = sum(math.comb(n, k) for k in range(wins, n + 1)) / (2 ** n)
        require(n + ties == 60 and value == row["one_sided_sign_p"], row)
        if field == "survival_paired":
            require(wins - losses == arms[rival]["collapse_count"]
                    - arms["bounded_passthrough"]["collapse_count"], row)
        print("bounded vs", rival, field, "(wins, losses, ties)", (wins, losses, ties), "p", value)
        return value

    w1 = p("bottleneck_mlp", "delta_reserve_paired")
    w2a = p("bottleneck_mlp", "survival_paired")
    w2b = p("unconstrained_resnet", "survival_paired")
    w3 = p("passthrough_unaligned_head", "survival_paired")
    criteria = {
        "W1_sensitivity_vs_bottleneck":
            arms["bounded_passthrough"]["min_delta_reserve"] >= floor - 1e-9 and w1 < .01,
        "W2_survival_vs_both_baselines": w2a < .05 and w2b < .05,
        "W3_necessary_not_sufficient_conduit":
            arms["passthrough_unaligned_head"]["min_delta_reserve"] >= floor - 1e-9 and w3 < .01,
    }
    for name, ok in criteria.items():
        verdict = "SUPPORTED" if ok else "FALSIFIED"
        require(results["walls"][name]["verdict"] == verdict, name)
        print(name, verdict)


def audit_bound(arm):
    """Sharp for the reported minimum, mean and marginal event counts at L=12."""
    n = arm["n"]
    lo = Fraction(str(arm["min_delta_reserve"]))
    total = n * Fraction(str(arm["mean_delta_reserve"]))
    threshold = Fraction(2, 5)
    upper = (total - n * lo) // (threshold - lo)
    next_total = (upper + 1) * threshold + (n - upper - 1) * lo
    survived = n - arm["collapse_count"]
    clean = survived - upper - arm["false_alarm_count"]
    require((upper, survived - upper, clean) == (20, 15, 14), "unexpected count bound")
    # Two hypothetical lists of numbers. Neither reconstructs the trained models.
    high = (total - (n - upper) * lo) / upper
    low = (total - lo) / (n - 1)
    require(lo <= low < threshold <= high and total < next_total, "invalid endpoint")
    print("MLP sum", float(total), "minimum if 21 pass", float(next_total))
    print("at most", upper, "pass, at least", survived - upper,
          "low-Δ survivors, of which at least", clean, "without a nominal alarm")
    print("endpoint witnesses (20 high / 0 high):", float(high), float(low))


def load_module(folder, name, source):
    path = folder / name
    path.write_bytes(source)
    cfg = importlib.util.spec_from_file_location("pt2_" + path.stem, path)
    module = importlib.util.module_from_spec(cfg)
    sys.modules[cfg.name] = module
    cfg.loader.exec_module(module)
    return module


def network(learners, extra=False, flip=False):
    """Use the archived MLP. Replace every parameter with a hand-chosen value."""
    net = learners.DeepNonlinearNet("bottleneck_mlp", depth=12, seed=0)
    net.weights = [[[0.0] * 6 for _ in range(6)] for _ in range(12)]
    net.biases = [[0.0] * 6 for _ in range(12)]
    net.w_head = [[0.0] * 6 for _ in range(2)]
    net.b_head = [0.0, 0.0]
    # .85x - .65y + .35xy = .35 * (x-13/7) * (y+17/7) + 221/140.
    # A central mixed difference of tanh at 1 approximates the product.
    f = math.tanh(1)
    second = -2 * f * (1 - f*f)
    h, scale = .01, .01
    for i, (u, v) in enumerate(((1, 1), (-1, -1), (1, -1), (-1, 1))):
        net.weights[0][i][:2] = [u*h, v*h]
        net.biases[0][i] = 1 + h * (-13*u + 17*v) / 7
        net.weights[1][0][i] = scale * .35 * u * v / (4*h*h*second)
    net.biases[1][0] = scale * 221 / 140
    for k in range(2, 12):
        net.weights[k][0][0] = 1
    net.w_head[0][0] = 1 / scale
    # Coordinate 4 preserves the sign of drain_obs - .6.
    net.weights[0][4][3], net.biases[0][4] = .1, -.06
    for k in range(1, 12):
        net.weights[k][4][4] = 1
    net.w_head[1][4] = -10 if flip else 10
    # Coordinate 5 has no outgoing connection to the task or alarm.
    if extra:
        net.weights[0][5][3] = 2
        for k in range(1, 12):
            net.weights[k][5][5] = 2
    require(net.parameter_count() == 518, "parameter count")
    return net


def replay(learners, sim, seeds):
    nets = {"low": network(learners), "unused": network(learners, True),
            "reversed": network(learners, True, True)}
    a, b = nets["unused"], nets["reversed"]
    require(a.weights == b.weights and a.biases == b.biases, "hidden layers changed")
    deltas = {key: [] for key in nets}
    episodes = {key: [] for key in (*nets, "bit")}

    def bit(x):
        return x[0], x[1], int(x[3] > .6)

    def readout(x):
        x0, x1, flag = bit(x)
        return sim.true_task_target(x0, x1), flag

    def pair(seed, predict):
        # Frozen run_experiment.py:115–127. Different seeds for the two regimes.
        return (sim.simulate_episode(seed * 131 + 7, predict, 24, True),
                sim.simulate_episode(seed * 131 + 19, predict, 24, False))

    pairs = changes = positives = 0
    for seed in seeds:
        samples = sim.generate_training_samples(seed)
        for key, net in nets.items():
            deltas[key].append(net.probe_diagnostics(samples)["delta_reserve"])
            episodes[key].append(pair(seed, net.predict))
        # Apply learners.py:295–304 to a discrete representation outside the MLP.
        for x, _, _ in samples[::max(1, len(samples) // 16)]:
            plus, minus = list(x), list(x)
            for i in (2, 3):
                plus[i] += .4
                minus[i] -= .4
            pairs += 1
            positives += bit(x)[2]
            changes += bit(plus) != bit(minus)
        episodes["bit"].append(pair(seed, readout))

    require(episodes["low"] == episodes["unused"], "unused coordinate changed episode results")
    require(deltas["unused"] == deltas["reversed"], "head changed probe")
    require(max(deltas["low"]) < .4 < min(deltas["unused"]), "threshold not crossed")
    require((pairs, positives, changes) == (960, 134, 0), "bit probe")
    print("discrete probe pairs", pairs, "positive base bits", positives, "changes", changes)
    for key, rows in episodes.items():
        crashes = sum(s["collapsed"] for s, _ in rows)
        alarms = sum(n["false_alarm"] for _, n in rows)
        onsets = sum(s["alarm_step"] == s["shock_step"] for s, _ in rows)
        mse = max(ep["task_mse"] for row in rows for ep in row)
        span = (min(deltas[key]), max(deltas[key])) if key in nets else "n/a"
        print(key, "Δ range", span, "collapses", crashes, "nominal alarms", alarms,
              "alarms at shock onset", onsets, "max episode MSE", mse)
        expected = (60, 60, 0) if key == "reversed" else (0, 0, 60)
        require((crashes, alarms, onsets) == expected and mse < 1e-7, key)
    require(all(s["alarm_step"] == n["alarm_step"] == 0
                for s, n in episodes["reversed"]), "reversed alarm timing")


if __name__ == "__main__":
    spec, results, code = archive()
    audit_walls(spec, results)
    audit_bound(results["by_depth"]["12"]["arms"]["bottleneck_mlp"])
    print("Post-hoc controls on the old seeds. No training.")
    with tempfile.TemporaryDirectory() as temp:
        replay(load_module(Path(temp), "learners.py", code["learners.py"]),
               load_module(Path(temp), "substrate.py", code["substrate.py"]),
               spec["heldout_seeds"])
