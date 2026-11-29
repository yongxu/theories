"""AI-written, 29 November 2026. Fixed-budget thermal alert replay."""

import argparse
import csv
from dataclasses import dataclass
from hashlib import sha256
import io
import json
import math
from pathlib import Path
from statistics import fmean
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parents[2] / "sources/tclab-benchmark/CACE_2020_source.zip"
HORIZON = 15
EVENT_CENTIDEGREES = 200
DELAY = 10
BLOCK_STARTS = range(30, 570, 30)
OFFSETS = range(0, 30, 5)
MODELS = {"temperature_ridge": None, "fresh_command": 0, "delayed_command": DELAY}
POLICIES = ("trend", "tracking_error", *MODELS)


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Row:
    time: float
    q1: float
    q2: float
    t1: float
    t2: float
    setpoint: float
    setpoint2: float


def load(archive, member, digest):
    raw = archive.read(member)
    require(sha256(raw).hexdigest() == digest, f"member digest changed: {member}")
    reader = csv.reader(io.StringIO(raw.decode("ascii")))
    require(next(reader) == ["Time", "Q1", "Q2", "T1", "T2", "TSP1", "TSP2"],
            f"unexpected columns: {member}")
    rows = []
    for values in reader:
        fields = tuple(map(float, values))
        require(all(map(math.isfinite, fields)), f"non-finite field: {member}")
        rows.append(Row(*fields))
    require(len(rows) == 599 and rows[0].time == 0, f"unexpected record layout: {member}")
    require(all(a.time < b.time for a, b in zip(rows, rows[1:])), f"non-increasing time: {member}")
    require(all(0 <= row.q1 <= 100 and row.q2 == 0 for row in rows), f"invalid commands: {member}")
    return rows


def features(prefix, delay):
    now = prefix[-1]
    short, long = prefix[-6], prefix[-16]
    common = (now.t1, now.t2, now.setpoint, now.t1 - short.t1, now.t1 - long.t1,
              now.t2 - short.t2, now.t2 - long.t2)
    if delay is None:
        return common
    newest = len(prefix) - 1 - delay
    recent = prefix[newest - 4:newest + 1]
    return (*common, prefix[newest].q1, fmean(row.q1 for row in recent))


@dataclass(frozen=True)
class Ridge:
    centers: tuple
    scales: tuple
    weights: tuple

    def predict(self, row):
        scaled = ((value - center) / scale for value, center, scale in
                  zip(row, self.centers, self.scales))
        return self.weights[0] + math.fsum(a * b for a, b in zip(self.weights[1:], scaled))


def fit(examples, targets):
    columns = list(zip(*examples))
    centers = tuple(map(fmean, columns))
    scales = tuple(math.sqrt(fmean((v - center) ** 2 for v in col)) or 1.0
                   for col, center in zip(columns, centers))
    standardized = [(1.0,) * len(targets)]
    for col, center, scale in zip(columns, centers, scales):
        standardized.append(tuple((v - center) / scale for v in col))

    # Solve the small augmented normal system by elimination with partial pivoting.
    matrix = [[math.fsum(a * b for a, b in zip(left, right)) for right in standardized]
              + [math.fsum(a * b for a, b in zip(left, targets))] for left in standardized]
    size = len(matrix)
    for index in range(1, size):
        matrix[index][index] += 0.001 * len(targets)
    for index in range(size):
        pivot = max(range(index, size), key=lambda row: abs(matrix[row][index]))
        matrix[index], matrix[pivot] = matrix[pivot], matrix[index]
        row = matrix[index]
        matrix[index] = [value / row[index] for value in row]
        for other in range(size):
            if other != index:
                multiplier = matrix[other][index]
                matrix[other] = [a - multiplier * b for a, b in zip(matrix[other], matrix[index])]
    return Ridge(centers, scales, tuple(row[-1] for row in matrix))


def change(rows, origin):
    return round(100 * (rows[origin + HORIZON].t1 - rows[origin].t1))


def train(rows):
    origins = range(25, len(rows) - HORIZON)
    targets = [change(rows, i) / 100 for i in origins]
    return {name: fit([features(rows[1:i + 1], delay) for i in origins], targets)
            for name, delay in MODELS.items()}


def predict(prefix, models):
    now = prefix[-1]
    forecasts = {
        "trend": HORIZON * (now.t1 - prefix[-11].t1) / 10,
        "tracking_error": now.setpoint - now.t1,
    }
    forecasts.update({name: models[name].predict(features(prefix, delay))
                      for name, delay in MODELS.items()})
    return forecasts


def candidates(rows, models):
    return [[(i, predict(rows[1:i + 1], models)) for i in (start + offset for offset in OFFSETS)]
            for start in BLOCK_STARTS]


def dispatch(block, name, threshold):
    return next((i for i, scores in block if abs(scores[name]) >= threshold), block[-1][0])


def calibrate(rows, blocks):
    events = {i: abs(change(rows, i)) >= EVENT_CENTIDEGREES for block in blocks for i, _ in block}
    return {name: max((step / 4 for step in range(21)),
                      key=lambda threshold: sum(events[dispatch(block, name, threshold)]
                                                for block in blocks))
            for name in POLICIES}


def score(rows, blocks, thresholds):
    decisions = {name: [dispatch(block, name, thresholds[name]) for block in blocks] for name in POLICIES}
    events = {i: abs(change(rows, i)) >= EVENT_CENTIDEGREES for block in blocks for i, _ in block}
    spans = [rows[i + HORIZON].time - rows[i].time for i in events]
    return {
        "dispatches_per_policy": len(blocks),
        "event_bearing_blocks": sum(any(events[i] for i, _ in block) for block in blocks),
        "event_bearing_dispatches": {name: sum(events[i] for i in origins)
                                     for name, origins in decisions.items()},
        "dispatch_origins": decisions,
        "recorded_horizon_seconds_min_max": [round(min(spans), 6), round(max(spans), 6)],
        "blocks": [[{"origin": i, "change_celsius": change(rows, i) / 100,
                     "events": events[i], "scores": {name: round(value, 8) for name, value in scores.items()}}
                    for i, scores in block] for block in blocks],
    }


def compare(archive, freeze):
    training = load(archive, *freeze["members"]["train"])
    models = train(training)
    training_blocks = candidates(training, models)
    thresholds = calibrate(training, training_blocks)
    runs = {"train": score(training, training_blocks, thresholds)}
    for name in ("validation_1", "validation_2"):
        rows = load(archive, *freeze["members"][name])
        runs[name] = score(rows, candidates(rows, models), thresholds)
    gaps = {}
    for name in ("validation_1", "validation_2"):
        hits = runs[name]["event_bearing_dispatches"]
        gaps[name] = {policy: hits["fresh_command"] - hits[policy] for policy in POLICIES
                      if policy != "fresh_command"}
    return {
        "verdict": "supported" if all(gap > 0 for run in gaps.values() for gap in run.values()) else "defeated",
        "fresh_command_advantage_dispatches": gaps,
        "thresholds": thresholds,
        "ridge": {name: {key: [round(value, 10) for value in values] for key, values in vars(model).items()}
                  for name, model in models.items()},
        "runs": runs,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--record", action="store_true", help="write the first frozen outcome")
    action.add_argument("--verify", action="store_true", help="reproduce the frozen outcome")
    args = parser.parse_args()
    result = HERE / "result.json"
    if args.record:
        require(not result.exists(), "result already recorded")
    freeze = json.loads((HERE / "FREEZE.json").read_text())
    try:
        require(sha256(ARCHIVE.read_bytes()).hexdigest() == freeze["archive_sha256"], "archive digest changed")
        with ZipFile(ARCHIVE) as archive:
            report = compare(archive, freeze)
    except (OSError, ValueError) as error:
        report = {"verdict": "invalid", "guard_error": str(error)}

    receipt = json.dumps(report, indent=2, allow_nan=False) + "\n"
    if args.record:
        with result.open("x") as output:
            output.write(receipt)
    else:
        require(receipt == result.read_text(), "result receipt does not reproduce")
    print(report["verdict"], report.get("fresh_command_advantage_dispatches", report.get("guard_error")))


if __name__ == "__main__":
    main()
