#!/usr/bin/env python3
"""Enumerate local policies for the frozen two-round experiment. AI-written."""
import argparse
from dataclasses import dataclass
import hashlib
from itertools import product
import json
from math import prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
RECEIPT = HERE / "two-round-policies.json"
CELLS = tuple(product((0, 1), repeat=2))
REPORTS = ("row=0", "row=1", "column=0", "column=1")


@dataclass(frozen=True)
class FirstStep:
    action: str
    cost: int
    public_receipt: str


def first_step(action):
    # The first transition has no cell argument. Both enabled actions complete the task.
    if action not in ("retain", "spend"):
        raise ValueError(f"Unavailable first action {action!r}")
    return FirstStep(action, 1, "success")


@dataclass(frozen=True)
class History:
    cell: tuple
    left: str
    right: str


def second_round(first, channel, deadline, cells=CELLS, message=None):
    """Draw the cell after the fixed action. Deliver only records available by the deadline."""
    histories = []
    for row, column in cells:
        deliveries = []
        if first.action == "retain":
            deliveries.append((1, int(row == column)))
        if channel == "duplicate-column":
            deliveries.append((1, column))
        elif channel == "independent-row":
            deliveries.append((2, row))
        elif channel == "one-bit":
            deliveries.append((1, message[2 * row + column]))
        elif channel != "none":
            raise ValueError(f"Unknown channel {channel!r}")
        right = f"column={column}"
        for time, bit in deliveries:
            if time <= deadline:
                right += f",t{time}={bit}"
        histories.append(History((row, column), f"row={row}", right))
    return histories


def enumerate_policies(histories):
    """Try every pair of tables on the reachable local codes, allowing all four reports."""
    left_codes = sorted({h.left for h in histories})
    right_codes = sorted({h.right for h in histories})
    left_tables = product(REPORTS, repeat=len(left_codes))
    right_tables = tuple(product(REPORTS, repeat=len(right_codes)))
    indices = [(left_codes.index(h.left), right_codes.index(h.right)) for h in histories]
    admissible = [(f"row={r}", f"column={c}") for r, c in (h.cell for h in histories)]
    count, tested, witness = 0, 0, None
    left_correct, right_correct = set(), set()
    for left in left_tables:
        for right in right_tables:
            tested += 1
            left_ok, right_ok, agree = True, True, True
            for (i, j), allowed in zip(indices, admissible):
                left_ok &= left[i] in allowed
                right_ok &= right[j] in allowed
                agree &= left[i] == right[j]
            if left_ok:
                left_correct.add(left)
            if right_ok:
                right_correct.add(right)
            if left_ok and right_ok and agree:
                count += 1
                if witness is None:
                    witness = {"row_reader": dict(zip(left_codes, left)),
                               "column_reader": dict(zip(right_codes, right))}
    return {
        "pairs_tested": tested,
        "individually_correct_tables": [len(left_correct), len(right_correct)],
        "common_pairs": count,
        "first_common_pair": witness,
    }


def components(histories):
    """Connected components under equality of either reader's observation."""
    remaining = set(histories)
    groups = []
    while remaining:
        seed = min(remaining, key=lambda h: h.cell)
        remaining.remove(seed)
        group, queue = {seed}, [seed]
        while queue:
            current = queue.pop()
            neighbors = {h for h in remaining if h.left == current.left or h.right == current.right}
            remaining -= neighbors
            group.update(neighbors)
            queue.extend(neighbors)
        groups.append(group)
    return groups


def count_by_components(groups):
    # An agreed tag must be constant on a component. Row and column are different
    # tags, each legal there exactly when its own coordinate has just one value.
    choices = []
    for group in groups:
        row_values = {h.cell[0] for h in group}
        column_values = {h.cell[1] for h in group}
        choices.append(int(len(row_values) == 1) + int(len(column_values) == 1))
    return prod(choices)


def evaluate(histories, predicted):
    result = enumerate_policies(histories)
    groups = components(histories)
    result.update(
        common_pairs_from_components=count_by_components(groups),
        predicted_common=predicted,
        prediction_overturned=(result["common_pairs"] > 0) != predicted,
        components=[["".join(map(str, h.cell)) for h in sorted(g, key=lambda h: h.cell)] for g in groups],
    )
    return result


def replay():
    # The five named predictions are fixed at protocol commit 91214b2f7.
    arms = (
        ("retain", "retain", "none", 1, True),
        ("spend", "spend", "none", 1, False),
        ("spend_duplicate", "spend", "duplicate-column", 1, False),
        ("spend_late_substitute", "spend", "independent-row", 1, False),
        ("spend_timely_substitute", "spend", "independent-row", 2, True),
    )
    named, one_bit, discrepancies = {}, {}, []

    def check(label, first, channel, deadline, predicted, message=None):
        histories = second_round(first, channel, deadline, message=message)
        if tuple(h.cell for h in histories) != CELLS:
            raise ValueError(f"{label}: fixed intervention did not reach all four cells")
        outcome = evaluate(histories, predicted)
        if outcome["common_pairs_from_components"] != outcome["common_pairs"]:
            discrepancies.append({"case": label, "issue": "independent component count disagrees",
                                  "outcome": outcome})
        if outcome["prediction_overturned"]:
            discrepancies.append({"case": label, "issue": "predicted existence overturned", "outcome": outcome})
        return outcome

    for label, action, channel, deadline, predicted in arms:
        first = first_step(action)
        named[label] = {
            "first_action": action, "elapsed_round_one": first.cost, "public_receipt": first.public_receipt,
            "channel": channel, "deadline": deadline,
            **check(label, first, channel, deadline, predicted),
        }
    if len({(arm["elapsed_round_one"], arm["public_receipt"]) for arm in named.values()}) != 1:
        discrepancies.append({"issue": "first actions differ in public receipt or cost"})
    if min(named["spend"]["individually_correct_tables"]) == 0:
        discrepancies.append({"case": "spend", "issue": "a reader cannot answer separately"})
    for bits in product((0, 1), repeat=4):
        pattern = "".join(map(str, bits))
        # Frozen prediction from the truth table only. Neither enumerator sees this condition.
        predicted = bits[0] != bits[2] and bits[1] != bits[3]
        one_bit[pattern] = check(pattern, first_step("spend"), "one-bit", 1, predicted, bits)

    # A separate intervention allows only the diagonal. Compare the two orders
    # of operations using the same two endpoints and the same truth requirement.
    diagonal = second_round(first_step("spend"), "none", 1, cells=((0, 0), (1, 1)))
    full = second_round(first_step("spend"), "none", 1)
    ambient_then_restrict = [group.intersection(diagonal) for group in components(full)]
    diagonal_run = evaluate(diagonal, True)
    wrong_order_count = count_by_components([g for g in ambient_then_restrict if g])
    if (diagonal_run["common_pairs"] != diagonal_run["common_pairs_from_components"]
            or diagonal_run["common_pairs"] == 0 or wrong_order_count != 0):
        discrepancies.append({"case": "unreachable intermediaries", "issue": "unexpected reachability result",
                              "restricted_first": diagonal_run, "ambient_first_count": wrong_order_count})
    return {
        "protocol_commit": "91214b2f7",
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "Separate fixed first actions, identical cost and success receipt, then any of four cells. "
                 "Both know the fixed intervention and the public receipt. Constant public fields are factored "
                 "out of the local observation labels. Reports must match including their coordinate tag.",
        "cell_order": ["00", "01", "10", "11"],
        "named_interventions": named,
        "one_bit_table_order": "row,column = 00,01,10,11",
        "all_one_bit_messages": one_bit,
        "unreachable_intermediaries": {
            "actual_cells": ["00", "11"],
            "restrict_before_connecting": diagonal_run,
            "connect_all_four_then_restrict": wrong_order_count,
            "unreachable_cells": ["01", "10"],
        },
        "first_discrepancy": next(iter(discrepancies), None),
        "discrepancy_count": len(discrepancies),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true", help="record the deterministic replay")
    args = parser.parse_args()
    result = replay()
    if args.write_receipt:
        RECEIPT.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    elif result != json.loads(RECEIPT.read_text(encoding="utf-8")):
        raise ValueError("Policy enumeration differs from the stored receipt.")
    if result["first_discrepancy"] is not None:
        raise ValueError(json.dumps(result["first_discrepancy"]))
    hits = sum(r["common_pairs"] > 0 for r in result["all_one_bit_messages"].values())
    print(f"Five interventions and 16 binary messages checked; {hits}/16 messages admit a common pair. "
          "Policy enumeration and component counts agree. Reachability order changes the diagonal result.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError) as error:
        sys.exit(str(error))
