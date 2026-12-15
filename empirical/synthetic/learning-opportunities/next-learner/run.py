"""One paid question for a later learner. The entire protocol is in PLAN.zh.md."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import random
import sys
from typing import NamedTuple

import numpy as np
import torch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "inward"))
from network import SEEDS, read_weights, require, restore, setup, sha

FITS = HERE.parent / "fits"
PLAN = "99ab34e32d108178bd47a066a662c7fc10e6ec2c16aa8be7154a1c23739c28c2"
RAW = np.array(list(np.ndindex(23, 23)))
PRIMARY = ("initial", "raw", "rotate", "immediate", "late")
NAMES = ("hidden", *PRIMARY, "main", "shuffle", "a_rotate")


class Situation(NamedTuple):
    menus: np.ndarray
    slope: np.ndarray
    cutoff: np.ndarray
    reserve: np.ndarray
    line: np.ndarray
    draw: np.ndarray


class Record(NamedTuple):
    actions: np.ndarray
    measured: np.ndarray
    received: np.ndarray


def situations(seed, testing, pool):
    """Independent randomness per episode. Never select on success or solvency."""
    n = 2048 if testing else 4096
    pool = list(map(int, pool))
    entries = []
    residue = RAW.sum(axis=1) % 23
    for i in range(n):
        rng = random.Random(100000 * seed + 10000 * testing + i)
        while True:
            q = rng.sample(pool, 9)
            if all(len({residue[x] for x in q[j:j+3]}) == 3 for j in (0, 3, 6)):
                break
        k = 2 * rng.randrange(15) - 14 if testing else 2 * rng.randrange(16) - 15
        c = rng.randrange(-128, 129)
        reserve = 1 + rng.randrange(2)
        wires = [rng.randrange(8) != 0 for _ in range(6)]
        entries.append([*q, k, c, reserve, *wires, rng.randrange(2)])
    m = np.asarray(entries, dtype="<i4")
    digest = hashlib.sha256(m.tobytes()).hexdigest()
    return Situation(m[:, :9].reshape(n, 3, 3), m[:, 9], m[:, 10], m[:, 11],
                     m[:, 12:18].astype(bool).reshape(n, 3, 2), m[:, 18]), digest


def payments(env):
    """Fees are independent of the choice. Lower case x is a paid but lost reply."""
    status = np.full(env.menus.shape[:2], "-", dtype="U1")
    funds = np.full(len(status), 7)
    for j in range(3):
        measured = env.line[:, j, 0]
        funds -= measured
        future = (2 - j) + int(j < 2)
        paid = measured & (funds > env.reserve + future)
        funds -= paid
        status[measured, j] = "r"
        status[paid, j] = "x"
        status[paid & env.line[:, j, 1], j] = "+"
    require(np.all(funds >= env.reserve), "overdrawn")
    return status, funds


def pairs(menu, action):
    return np.column_stack((menu[:, 0], menu[np.arange(len(menu)), 1 + action]))


def measure(env, status, j, action):
    """Only delivered assignments ever reach this operation. No candidate reward table."""
    valid = status[:, j] != "-"
    chosen = pairs(env.menus[valid, j], action[valid])
    x = RAW[chosen] - 11
    local = 17 * x[:, :, 0] + env.slope[valid, None] * x[:, :, 1] >= env.cutoff[valid, None]
    bit = np.full(len(action), -1)
    bit[valid] = local[:, 0] != local[:, 1]
    return bit, np.where(status[:, j] == "+", bit, -1)


def farthest(h, menu, tie):
    delta = h[menu[:, 1:]] - h[menu[:, :1]]
    return pick((delta ** 2).sum(axis=2), tie)


def pick(scores, tie):
    a, b = scores.T
    return np.where(a == b, tie, (b > a).astype(int))


def differences(view, selected, bits):
    """Do not hand an unreported pair to the reader."""
    d = np.zeros((len(bits), view.shape[1]))
    known = bits >= 0
    a, b = selected[known].T
    d[known] = np.abs(view[a] - view[b])
    return d


def later(menu, a_pairs, a_bits, b_pairs, b_bits, tie):
    """C gets its menu and whatever was delivered. Ties between examples prefer A."""
    a = differences(RAW, a_pairs, a_bits)
    b = differences(RAW, b_pairs, b_bits)
    x = np.abs(RAW[menu[:, 1:]] - RAW[menu[:, :1]])
    da = ((x - a[:, None]) ** 2).sum(axis=2)
    db = ((x - b[:, None]) ** 2).sum(axis=2)
    da[a_bits < 0] = np.inf
    db[b_bits < 0] = np.inf
    prediction = np.where(da <= db, a_bits[:, None], b_bits[:, None])
    return pick(prediction, tie)


def features(view, a_pairs, a_bits, query):
    e = differences(view, a_pairs, a_bits)
    d = np.abs(view[query[:, 0]] - view[query[:, 1]])
    valid = (a_bits >= 0)[:, None]
    y = np.where(valid, 2 * a_bits[:, None] - 1, 0)
    return np.hstack((d, e, d * e, y * d, y, valid))


def replay(view, menu, record, target, test_menu, a_action, a_bits, tie):
    train_a, train_b = record.actions[:, :2].T
    x = features(view, pairs(menu[:, 0], train_a), record.received[:, 0],
                 pairs(menu[:, 1], train_b))
    known = target >= 0
    x, y = x[known], target[known].astype(float) * 2 - 1
    center, scale = x.mean(axis=0), x.std(axis=0)
    scale[scale == 0] = 1
    x = (x - center) / scale
    bias = y.mean()
    weights = np.linalg.solve(x.T @ x + np.eye(x.shape[1]), x.T @ (y - bias))
    scores = []
    for arm in (0, 1):
        z = features(view, pairs(test_menu[:, 0], a_action), a_bits,
                     test_menu[:, 1, [0, 1 + arm]])
        scores.append(((z - center) / scale) @ weights + bias)
    result = np.column_stack(scores)
    require(np.isfinite(result).all(), "invalid fit")
    return pick(result, tie)


def first(env, status, h, rotate):
    tie = np.arange(len(status)) % 2
    action = tie if rotate else farthest(h, env.menus[:, 0], tie)
    return action, *measure(env, status, 0, action)


def finish(env, status, a, b_action, late=False):
    a_action, a_truth, a_bit = a
    b_truth, b_bit = measure(env, status, 1, b_action)
    tie = np.arange(len(status)) % 2
    c_action = later(env.menus[:, 2], pairs(env.menus[:, 0], a_action), a_bit,
                     pairs(env.menus[:, 1], b_action), b_bit if not late else -np.ones_like(b_bit), tie)
    require(np.all((c_action == tie) | ((a_bit >= 0) & (b_bit >= 0) & (a_bit != b_bit))),
            "change without distinct evidence")
    if late:
        require(np.array_equal(c_action, tie), "leak through late packet")
    c_truth, c_bit = measure(env, status, 2, c_action)
    return Record(np.column_stack((a_action, b_action, c_action)),
                  np.column_stack((a_truth, b_truth, c_truth)),
                  np.column_stack((a_bit, b_bit, c_bit)))


def shuffle_received(y, seed):
    answer = y.copy()
    values = answer[y >= 0].tolist()
    random.Random(seed + 20261215).shuffle(values)
    answer[y >= 0] = values
    return answer


@torch.no_grad()
def views(seed):
    wt = FITS / f"{seed}.npz"
    history = json.loads((FITS / f"{seed}.json").read_text())
    require(sha(wt) == history["weights"] and history["seed"] == seed, seed)
    weights = read_weights(wt, seed)
    inputs = torch.tensor(np.column_stack((RAW, np.full(len(RAW), 23))), dtype=torch.long)
    main, _, h = restore(weights, "teach")(inputs)
    _, _, h0 = restore(weights, "initial")(inputs)
    main = main.double().numpy()
    return weights["order"], {"hidden": h.double().numpy(), "initial": h0.double().numpy(),
                              "raw": RAW, "main": main - main.mean(axis=1, keepdims=True)}


def count(q):
    return int(np.count_nonzero(q))


def stats(row, mask):
    return dict(found=[count(col == 1) for col in row.measured[mask].T],
                arrived_positive=[count(col == 1) for col in row.received[mask].T])


def compare(live, other, mask):
    a, b = live.actions[mask], other.actions[mask]
    x, y = live.measured[mask, 2], other.measured[mask, 2]
    return dict(changed=[count(p != q) for p, q in zip(a.T, b.T)],
                gain=count((x == 1) & (y != 1)), loss=count((x != 1) & (y == 1)))


def summarize(rows, status, money, env, mask, ref=None):
    subset = status[mask]
    summary = dict(n=count(mask), dispatch=3 * count(mask), measured=count(subset != "-"),
                   postage=count((subset == "x") | (subset == "+")), balance=int(money[mask].sum()),
                   reserve=int(env.reserve[mask].sum()),
                   by_stage=[{k: count(col == k) for k in "-rx+"} for col in subset.T],
                   results={k: stats(row, mask) for k, row in rows.items()})
    if ref:
        summary["versus"] = {k: compare(rows[ref], row, mask) for k, row in rows.items() if k != ref}
    return summary


def encode(matrix):
    return ["".join("-" if n == -1 else str(n) for n in col.tolist()) for col in matrix.T]


def package(rows, status):
    return dict(status=["".join(col.tolist()) for col in status.T],
                runs={name: [encode(row.actions), encode(row.measured)] for name, row in rows.items()})


def run_seed(seed):
    order, table = views(seed)
    train, tr_hash = situations(seed, 0, order[400:475])
    test, te_hash = situations(seed, 1, order[475:])
    tr_status, tr_money = payments(train)
    te_status, te_money = payments(test)
    all_train, all_test = {}, {}
    tie = np.arange(len(te_status)) % 2
    for rotate in (False, True):
        a_train = first(train, tr_status, table["hidden"], rotate)
        record = finish(train, tr_status, a_train, train.draw)
        all_train["a_rotate" if rotate else "hidden"] = record
        a = first(test, te_status, table["hidden"], rotate)
        for name in (("a_rotate",) if rotate else NAMES[:-1]):
            if name == "rotate":
                b = tie
            elif name == "late":
                b = all_test["hidden"].actions[:, 1]
            else:
                view = table[name if name in table else "hidden"]
                target = record.received[:, 1 if name == "immediate" else 2]
                if name == "shuffle":
                    target = shuffle_received(target, seed)
                b = replay(view, train.menus[:, :2], record, target, test.menus[:, :2], a[0], a[2], tie)
            all_test[name] = finish(test, te_status, a, b, name == "late")
    require(not np.any((test.reserve == 2) & np.all(te_status[:, :2] == "+", axis=1)), seed)
    result = dict(inputs=[tr_hash, te_hash], weights=sha(FITS / f"{seed}.npz"),
                  train=summarize(all_train, tr_status, tr_money, train, train.reserve > 0))
    for key, mask in (("all", test.reserve > 0), ("R1", test.reserve == 1), ("R2", test.reserve == 2),
                      ("AB", np.all(te_status[:, :2] == "+", axis=1))):
        result[key] = summarize(all_test, te_status, te_money, test, mask, "hidden")
    hits = {k: row["found"][2] for k, row in result["all"]["results"].items()}
    result["N1"] = hits["hidden"] > max(hits[k] for k in PRIMARY)
    log = dict(seed=seed, train=package(all_train, tr_status), test=package(all_test, te_status))
    return result, log


def main(path):
    require(sha(HERE / "PLAN.zh.md") == PLAN, "changed plan")
    setup()
    path.mkdir(exist_ok=True)
    digest = hashlib.sha256()
    report = {}
    with (path / "decisions.jsonl.gz").open("xb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as f:
        for seed in SEEDS:
            record, trace = run_seed(seed)
            report[seed] = record
            line = (json.dumps(trace, separators=(",", ":")) + "\n").encode()
            digest.update(line)
            f.write(line)
            print(seed, record["N1"], {k: v["found"][2] for k, v in record["all"]["results"].items()},
                  flush=True)
    passed = sum(s["N1"] for s in report.values())
    result = dict(plan=PLAN, records=digest.hexdigest(), seeds=report, passed=passed, N1=passed >= 4)
    with (path / "scores.json").open("x") as f:
        json.dump(result, f, separators=(",", ":"), allow_nan=False)
        f.write("\n")
    print("N1", passed, result["N1"], digest.hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    main(parser.parse_args().destination)
