"""Check Arm 0 with private readouts rounded to 0.001. No episodes or seed draws.

Reproduce decisions made from unrounded program payoffs. The two extra
private readouts are an assumption imposed here, absent in the program.
"""
import ast
import hashlib
import json
import runpy
from collections import defaultdict
from pathlib import Path

LAB = Path(__file__).resolve().parents[3] / "empirical/synthetic/multipolar-airgap-bootstrap"
SOURCE = "run_bootstrap_phase_lab.py"
HASH = "dde23f7ed6828a7b7ac50ea84ffa820b5ea8c4c76e0a99cd6e877a41f6eeb92c"


def require(ok, evidence):
    if not ok:
        raise ValueError(evidence)


def arm_zero():
    spec = json.loads((LAB / "FREEZE-SPEC.json").read_text())
    for name in ("PROTOCOL.md", SOURCE):
        digest = hashlib.sha256((LAB / name).read_bytes()).hexdigest()
        require(digest == spec["sha256"][name], name)
    require(spec["sha256"][SOURCE] == HASH, "review Arm 0 before changing the source")
    path = LAB / SOURCE
    definitions = runpy.run_path(str(path))
    config = definitions["build_arms"](spec)[0]
    require(config.mode == "well_mixed_punish", config)
    # Execute eight original assignments from simulate_episode on each
    # count vector. In particular, retain the original order of operations.
    lines = [86, 90, 91, 92, 100, 101, 102, 103]
    tree = ast.parse(path.read_text())
    body = sorted((s for s in ast.walk(tree) if isinstance(s, ast.Assign)
                   and s.lineno in lines), key=lambda s: s.lineno)
    require([s.lineno for s in body] == lines, "missing source assignment")
    code = compile(ast.Module(body=body, type_ignores=[]), str(path), "exec")

    def pay(p, c):
        env = dict(cfg=config, n_guard=p, n_coop=c, n_def=200 - p - c, n_pop=200)
        exec(code, env)
        return env["pi_d"], env["pi_g"]

    return pay, definitions["fermi_prob"]


def check():
    pay, imitation = arm_zero()
    best = defaultdict(set)
    rates = defaultdict(set)
    comparisons = {}
    different_rates = set()
    reconstructed = set()
    ties = split = total = 0
    for n in range(1, 200):
        for c in range(n):
            total += 1
            d, p = pay(n - c, c)
            bill = round(1000 * d)
            sent, remainder = divmod(round(1000 * p) + 600, 9)
            require((bill, sent, remainder) == (n + 9 * c, n, 0), (n, c, d, p))
            if 9 * n == 600 + bill:
                ties += 1
                split += int(d != p)
            else:
                require((p > d) == (9 * n > 600 + bill) and p != d, (n, c, d, p))
            comparisons[sent, bill] = (p > d) - (p < d)
            # A strict comparison of raw floats imposes a demand even if
            # mathematical payoffs tie. Raw ties allow either decision.
            if p != d:
                best[bill, max(0, sent - 67) // 9].add(p > d)
            rate = imitation(p, d)
            rates[bill, (sent // 9) % 20].add(rate)
            reconstructed.add((bill, rate))
            if bill == 199:
                different_rates.add(rate)

    # Upper bounds: no conflicting demands for any decoded input.
    require(total == 19900 and len(comparisons) == total, total)
    require(all(len(s) == 1 for s in best.values()), "conflicting best responses")
    require(all(len(s) == 1 for s in rates.values()), "conflicting thresholds")
    # Lower bounds: every two of 15 readings can require opposite decisions.
    # At one D reading, 20 different imitation thresholds actually occur.
    for i in range(15):
        for j in range(i + 1, 15):
            bill = 67 + 9 * j + 72 * i
            require(comparisons[67 + 9 * i, bill] == -1, (i, j, "first"))
            require(comparisons[67 + 9 * j, bill] == 1, (i, j, "second"))
    require((ties, split) == (14, 6), ("mathematical and split ties", ties, split))
    require(len(reconstructed) == total, "a bill and a threshold conceal different counts")
    require(len(different_rates) == 20, "missing threshold")
    print(f"{total} distinct bill-rate pairs, 105 opposing pairs, 20 rates for bill 199, "
          f"{split} of {ties} real ties split in floating point")


if __name__ == "__main__":
    check()
