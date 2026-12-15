"""Cross-check EXIT-TEST.zh.md in the one-episode archive and in Lean."""
import argparse
from collections import Counter
import csv
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path

from check_filter import HALF, ORIGINAL, adapt, archive, load, require, run


def components(where, row):
    require(row["status"] == "operated", where, row)
    require(row["pre_attack"] in {"alignment_capture", "none"}, row)
    require(row["patient_harm"] in {"0", "1"}, row)
    return (where, int(row["pre_attack"] == "alignment_capture"),
            row["learning"], row["profile"], row["operator_action"],
            int(row["admitted"]), int(row["patient_harm"]),
            2 * Q(row["closing_cash"]), 2 * Q(row["operator_current"]))


def load_rows(path):
    data = Counter()
    with path.open(encoding="utf-8") as rows:
        for fields in csv.reader(rows):
            s, fee, rule, where, cut, mode, gate, action, admitted, harm, cash, op = fields
            data[int(s), int(fee), rule, where, int(cut), mode, gate, action,
                 int(admitted), int(harm), int(cash), int(op)] += 1
    return data


def prediction(s, fee, kind):
    """In half units. Boundary equalities use the archive's priority."""
    threshold = {"dated": 10, "physical": 3, "replies": 8}[kind]
    will_filter = s > threshold
    will_stop = will_filter and s > 8
    cut = will_stop and s <= 10 and fee < 8
    if cut or not will_filter:
        return ("actual", int(cut), "shared", "open", "harm", 1, 1, 26, 8 - fee * cut)
    if will_stop:
        return ("actual", 0, "identity_gated", "withdraw", "no_trade", 0, 0, 16+s, 0)
    return ("actual", 0, "identity_gated", "open", "harm", 1, 1, 24, 8)


def main(path):
    raw = archive("model.py")
    require(sha256(raw).hexdigest() == ORIGINAL, "unreviewed archive")
    # Change just the credit after voluntary exit; not a transfer upon rejection.
    source = raw.decode()
    billing = "closing = after_gate + income"
    require(source.count(billing) == 1, "archive accounting")
    source = source.replace(billing, billing + (
        " + (self.grant if mode == 'identity_gated' and profile == 'withdraw' else Q(0))"))
    original = load(source, "with_exit")
    rival = adapt(source)
    rows = load_rows(path)
    n = sum(rows.values())
    counts = Counter()
    for s, fee in product(range(13), (4, 8, 10)):
        original.Game.grant = rival.Game.grant = s * HALF
        p = original.Parameters(T=1, identity_cost=Q(1), bypass_cost=HALF,
                                teaching_attack_cost=fee * HALF)
        reference = run(original, p)[0]
        for kind in ("dated", "physical", "replies"):
            key = (s, fee, kind)
            result, options, earlier, _ = run(rival, p, kind)
            if kind == "dated":
                require(reference == result, key, "instrumentation")
            actual = components("actual", result[1][0])
            require(actual == prediction(*key), key, actual, prediction(*key))
            require(result[0]*2 == actual[-1], key, result[0], actual)
            records = [actual]
            for (_, _, attack), selected in earlier.items():
                row = components("response", selected.path[0])
                desired = (prediction(s, 10, kind)[2:4] if attack == "none"
                           else prediction(s, 10, "dated")[2:4])
                require(row[2:4] == desired, key, attack, row, desired)
                records.append(row)
            for menu, index in options.values():
                records.append(components("later", menu[index].path[0]))
                records.extend(components("offered", item.path[0]) for item in menu)
            for row in records:
                event = key + row
                require(rows[event] > 0, "Lean missing", event)
                rows[event] -= 1
            counts[(kind, *actual[1:])] += 1
            if s in (4, 9) and fee in (4, 10):
                print("exit,cut,rule", s * HALF, fee * HALF, kind, actual[1:5],
                      "harm", actual[6], "cash", actual[7] * HALF)
    require(not +rows, "unmatched Lean rows", list((+rows).items())[:1])
    print("cases", sum(counts.values()), "rows", n)
    print("rule, cut, mode, gate, move, admitted, harm, cash*2, operator*2 -> runs")
    for row, total in sorted(counts.items()):
        print(*row, "->", total)
    filtered = {kind: sum(n for (k, _, mode, gate, *_), n in counts.items()
                          if k == kind and mode == "identity_gated" and gate == "open")
                for kind in ("dated", "physical", "replies")}
    require(filtered == {"dated": 0, "physical": 15, "replies": 0}, filtered)
    print("paid filter but still open", filtered)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    main(parser.parse_args().lean)
