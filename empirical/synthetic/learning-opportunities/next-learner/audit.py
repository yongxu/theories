"""Independent replay and an explicitly post-hoc, evaluator-only branch at B.

Nothing in run.py reads this file or the counterfactual summaries.
"""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import random

import numpy as np

HERE = Path(__file__).resolve().parent
OUT = HERE / "recorded"
PRIMARY = ("initial", "raw", "rotate", "immediate", "late")
POLICIES = ("hidden", "initial", "raw", "rotate", "immediate", "main", "shuffle")


def check(ok, *msg):
    if not ok:
        raise ValueError(msg)


def questions(s, phase, i, pool):
    rng = random.Random(s * 100000 + 10000 * phase + i)
    while True:
        row = rng.sample(pool, 9)
        abc = [tuple(divmod(j, 23) for j in row[k:k+3]) for k in range(0, 9, 3)]
        if all(len(set(sum(x) % 23 for x in tri)) == 3 for tri in abc):
            break
    slope = rng.randrange(-14, 15, 2) if phase else rng.randrange(-15, 16, 2)
    intercept = rng.randint(-128, 128)
    reserve = rng.randint(1, 2)
    flags = [int(rng.randrange(8) > 0) for _ in range(6)]
    draw = rng.randint(0, 1)
    encoded = [*row, slope, intercept, reserve, *flags, draw]
    return abc, (slope, intercept), reserve, flags, draw, encoded


def channel(flags, reserve):
    # Exactly B can be refused: reserving two and having already tested A.
    return "".join("-" if not flags[j] else "r" if j == 2 and reserve == 2 and flags[0]
                   else "+" if flags[j+1] else "x" for j in (0, 2, 4))


def truth(triple, action, site):
    def read(x):
        return 17 * (x[0] - 11) + site[0] * (x[1] - 11) >= site[1]
    return int(read(triple[0]) != read(triple[action+1]))


def delta(triple, action):
    return tuple(abs(x - y) for x, y in zip(triple[0], triple[1+action]))


def evaluate_choice(abc, site, status, a, b, tie, late=False):
    examples = []
    measured = []
    for j, chosen in enumerate((a, b)):
        bit = -1 if status[j] == "-" else truth(abc[j], chosen, site)
        measured.append(bit)
        if status[j] == "+" and not (late and j == 1):
            examples.append((delta(abc[j], chosen), bit))

    def predict(v):
        if not examples:
            return -1
        return min(examples, key=lambda e: sum((x-y)**2 for x, y in zip(e[0], v)))[1]

    pred = tuple(predict(delta(abc[2], j)) for j in (0, 1))
    c = pred.index(1) if pred[0] != pred[1] else tie
    measured.append(-1 if status[2] == "-" else truth(abc[2], c, site))
    return pred, c, tuple(measured)


def stage(branches, status):
    if status[:2] != "++":
        return "not_both"
    (score0, c0, actual0), (score1, c1, actual1) = branches
    if score0 == score1:
        return "same_scores"
    if c0 == c1:
        return "same_action"
    if status[2] == "-":
        return "lost_c"
    if actual0[2] == actual1[2]:
        return "same_outcome"
    return "matters"


def branch(abc, site, status, a, tie):
    return tuple(evaluate_choice(abc, site, status, a, b, tie) for b in (0, 1))


def witness(items, sites):
    """Reuse a realised test site's two parameters, not its other attributes."""
    for case in items:
        i, abc, site, status, a, bits, b = case
        if bits[b][2][2] != 0:
            continue
        for j, alternate in enumerate(sites):
            other = branch(abc, alternate, status, a, i % 2)
            # Same A, both possible B replies, and C actions; reversed ordering of outcomes.
            if all(x[:2] == y[:2] and x[2][:2] == y[2][:2] and x[2][2] != y[2][2]
                   for x, y in zip(bits, other)):
                return dict(i=i, abc=abc, status=status, a=a, chosen_b=b, site=site, paths=bits,
                            site_only_from=j, alternate=alternate, alternate_paths=other)


def analyse(test_rows, row, traces, cheap_diff):
    stats = Counter()
    picked, changes = Counter(), Counter()
    informative = []
    visible = {}
    for i, (abc, site, reserve, _, _, _) in enumerate(test_rows):
        st = row[i]
        sample = {k: tuple(int(v[i]) for v in line[0]) for k, line in traces.items()}
        a, b, _ = sample["hidden"]
        bits = branch(abc, site, st, a, i % 2)
        group = stage(bits, st)
        stats[group] += 1
        if group == "not_both":
            check(bits[0][1] == bits[1][1] == i % 2)
        # Cheap rule proposed in the blind review. It uses only an arrived A bit
        # and both input pairs of B. It never receives any outcome from C.
        distances = [delta(abc[1], j)[0] for j in (0, 1)]
        cheap = i % 2
        if st[0] == "+" and distances[0] != distances[1]:
            cheap = distances.index(min(distances) if bits[0][2][0] == 1 else max(distances))
        stats["cheap_total"] += bits[cheap][2][2] == 1
        if bits[cheap][2][2] != bits[b][2][2]:
            cheap_diff["gain" if bits[cheap][2][2] == 1 else "loss"] += 1
        stats["ceiling"] += any(x[2][2] == 1 for x in bits)
        stats["floor"] += all(x[2][2] == 1 for x in bits)
        stats["both_different"] += st[:2] == "++" and bits[b][2][0] != bits[b][2][1]
        if group == "matters":
            informative.append((i, abc, site, st, a, bits, b))
            check(reserve == 1)
            for k in POLICIES:
                picked[k] += bits[sample[k][1]][2][2]
            picked["cheap"] += bits[cheap][2][2]
            picked["always_0"] += bits[0][2][2]
            key = (abc[0][0], abc[0][a+1], bits[0][2][0], abc[1], i % 2)
            if key in visible:
                stats["same_information"] += 1
                stats["incompatible"] += visible[key] != bits[0][2][2]
            visible[key] = bits[0][2][2]
        if b != sample["shuffle"][1]:
            changes["B"] += 1
            changes["both"] += st[:2] == "++"
            if bits[0][1] != bits[1][1]:
                changes["C"] += 1
                changes["measured"] += st[2] != "-"
                if group == "matters":
                    changes["gain" if bits[b][2][2] == 1 else "loss"] += 1
    check(stats["floor"] + stats["matters"] == stats["ceiling"])
    check(sum(stats[k] for k in ("not_both", "same_scores", "same_action", "lost_c",
                                  "same_outcome", "matters")) == 2048)
    return dict(branches=dict(stats), solved=dict(picked), shuffle_changes=dict(changes),
                example=witness(informative, [x[1] for x in test_rows]))


def verify_stage(seed, phase, pool, data, expected, cheap_diff=None):
    n = 2048 if phase else 4096
    rows = [questions(seed, phase, i, pool) for i in range(n)]
    digest = hashlib.sha256(np.asarray([r[-1] for r in rows], dtype="<i4").tobytes()).hexdigest()
    check(digest == expected["inputs"][phase])
    masks = {"all": [], "R1": [], "R2": [], "AB": []} if phase else {"train": []}
    runs = data["runs"]
    status = ["".join(x) for x in zip(*data["status"])]
    for i, (abc, site, reserve, flags, draw, _) in enumerate(rows):
        st = status[i]
        check(st == channel(flags, reserve))
        masks["all" if phase else "train"].append(i)
        if phase:
            masks[f"R{reserve}"].append(i)
            if st[:2] == "++":
                masks["AB"].append(i)
        for k, (actions, outcomes) in runs.items():
            a, b, c = [int(v[i]) for v in actions]
            measured = tuple(int(v[i]) if v[i] != "-" else -1 for v in outcomes)
            if not phase:
                check(b == draw)
            elif k == "rotate":
                check(b == i % 2)
            elif k == "late":
                check(b == int(runs["hidden"][0][1][i]))
            if k == "a_rotate":
                check(a == i % 2)
            else:
                check(a == int(runs["hidden"][0][0][i]))
            _, chosen, hits = evaluate_choice(abc, site, st, a, b, i % 2, late=k == "late")
            check(chosen == c and hits == measured, seed, phase, i, k)
    for group, positions in masks.items():
        summary = expected[group]
        check(summary["n"] == len(positions) and summary["dispatch"] == len(positions)*3)
        fees = Counter(v for i in positions for v in status[i])
        reserve = sum(rows[i][2] for i in positions)
        check(summary["reserve"] == reserve and summary["balance"] >= reserve)
        check(summary["measured"] == len(positions)*3 - fees["-"])
        check(summary["postage"] == fees["x"] + fees["+"])
        check(summary["balance"] == 7*len(positions) - summary["measured"] - summary["postage"])
        for j in range(3):
            check(Counter(status[i][j] for i in positions) == Counter(summary["by_stage"][j]))
        for k, (actions, hits) in runs.items():
            result = summary["results"][k]
            check(result["found"] == [sum(v[i] == "1" for i in positions) for v in hits])
            check(result["arrived_positive"] ==
                  [sum(v[i] == "1" and status[i][j] == "+" for i in positions) for j, v in enumerate(hits)])
            if phase and k != "hidden":
                base, old = runs["hidden"]
                diff = summary["versus"][k]
                check(diff["changed"] == [sum(v[i] != w[i] for i in positions)
                                          for v, w in zip(base, actions)])
                for name, a, b in (("gain", old[2], hits[2]), ("loss", hits[2], old[2])):
                    check(diff[name] == sum(a[i] == "1" and b[i] != "1" for i in positions))
    if phase:
        report = analyse(rows, status, runs, cheap_diff)
        score = expected["all"]["results"]
        floor = report["branches"]["floor"]
        for k in POLICIES:
            check(report["solved"][k] + floor == score[k]["found"][2])
        check(expected["N1"] == all(score["hidden"]["found"][2] > score[k]["found"][2]
                                    for k in PRIMARY))
        return report


def main():
    result = json.loads((OUT / "scores.json").read_text())
    check(hashlib.sha256((HERE / "PLAN.zh.md").read_bytes()).hexdigest() == result["plan"])
    audit = {}
    cheap_diff = Counter()
    digest = hashlib.sha256()
    with gzip.open(OUT / "decisions.jsonl.gz") as f:
        for line in f:
            digest.update(line)
            trace = json.loads(line)
            s = trace["seed"]
            check(s not in audit)
            ref = result["seeds"][str(s)]
            source = HERE.parent / "fits" / f"{s}.npz"
            check(hashlib.sha256(source.read_bytes()).hexdigest() == ref["weights"])
            with np.load(source) as f2:
                order = f2["order"].tolist()
            verify_stage(s, 0, order[400:475], trace["train"], ref)
            audit[s] = verify_stage(s, 1, order[475:], trace["test"], ref, cheap_diff)
    check(digest.hexdigest() == result["records"])
    check(sorted(audit) == list(range(615101, 615107)))
    check(result["passed"] == sum(d["N1"] for d in result["seeds"].values()))
    check(result["N1"] == (result["passed"] >= 4))
    output = dict(seeds=audit)
    for k in ("branches", "solved", "shuffle_changes"):
        output[k] = dict(sum((Counter(v[k]) for v in audit.values()), Counter()))
        print(k, output[k])
    repeated = sum(s["branches"].get("same_information", 0) for s in audit.values())
    print("Repeated visible prefixes in relevant cases within seeds:", repeated)
    print("Cheap rule versus hidden:", dict(cheap_diff))
    print("example", audit[615101]["example"])
    dest = OUT / "diagnosis.json"
    if dest.exists():
        check(json.loads(dest.read_text()) == json.loads(json.dumps(output)), "diagnosis drift")
    else:
        dest.write_text(json.dumps(output, indent=2) + "\n")
    print("Reconstructed schedules, payments, chosen outcomes, C actions, totals and N1.")


if __name__ == "__main__":
    main()
