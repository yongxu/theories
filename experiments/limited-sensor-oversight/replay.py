"""AI-written, 29 November 2026. Offline alarm-policy comparison on a physical trace."""
import argparse
from bisect import bisect_left
import csv
from dataclasses import dataclass
from hashlib import sha256
import io
import json
import math
from pathlib import Path
from statistics import mean
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parents[1] / "sources/tclab-benchmark/CACE_2020_source.zip"
PREFIX = "1_Model/1_Heater/"
TRAIN = "initial_models.csv"
TEST = "validation.csv"
BLOCK = 30
HORIZON = 10
TOLERANCE = 1.5


def require(condition, message):
    if not condition:
        raise ValueError(message)


def quantile(values, probability):
    values = sorted(values)
    return values[math.ceil(len(values) * probability) - 1]


@dataclass(frozen=True)
class Trace:
    # Only the scorer and the explicit sensor query receive the downstream channel.
    public: list
    temperature: list

    def slice(self, start, stop):
        return Trace(self.public[start:stop], self.temperature[start:stop])


def load_trace(archive, member):
    with archive.open(PREFIX + member) as source:
        rows = list(csv.DictReader(io.TextIOWrapper(source)))
    samples = [tuple(float(row[k]) for k in ("Time", "H1", "H2", "T1", "T2")) for row in rows]
    require(all(all(map(math.isfinite, row)) and row[2] == 0 for row in samples), "invalid single-heater input")
    require(all(a[0] < b[0] for a, b in zip(samples, samples[1:])), "non-increasing clock")
    return Trace([(t, u, t1) for t, u, _, t1, _ in samples], [r[4] for r in samples])


def ridge(rows):
    # Solve standardized ridge normal equations with an unpenalized intercept.
    x, y = zip(*rows)
    centers = list(map(mean, zip(*x)))
    scales = [math.sqrt(mean((v - m) ** 2 for v in col)) or 1.0 for col, m in zip(zip(*x), centers)]
    def standardize(row):
        return [1.0] + [(v - m) / s for v, m, s in zip(row, centers, scales)]
    xs = [standardize(row) for row in x]
    cols = list(zip(*xs))
    matrix = [[sum(a * b for a, b in zip(c, d)) for d in cols] +
              [sum(a * b for a, b in zip(c, y))] for c in cols]
    for i in range(1, len(cols)):
        matrix[i][i] += len(rows) * 0.001
    for i in range(len(cols)):
        pivot = max(range(i, len(cols)), key=lambda j: abs(matrix[j][i]))
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        matrix[i] = [v / matrix[i][i] for v in matrix[i]]
        for j in range(len(cols)):
            if j != i:
                mult = matrix[j][i]
                matrix[j] = [a - mult * b for a, b in zip(matrix[j], matrix[i])]
    weights = [row[-1] for row in matrix]
    return lambda row: sum(a * b for a, b in zip(weights, standardize(row)))


def features(now, prev, downstream, lagged):
    return (now[1], prev[1], now[2], prev[2], downstream, lagged)


def fit(trace):
    obs, y = trace.public, trace.temperature
    ts = [r[0] for r in obs]
    step, lead = [], []
    for i in range(2, len(obs)):
        step.append((features(obs[i], obs[i-1], y[i-1], y[i-2]), y[i]))
        j = bisect_left(ts, ts[i] + HORIZON)
        if j < len(ts) and ts[j] <= ts[i] + HORIZON + TOLERANCE:
            lead.append((features(obs[i], obs[i-1], y[i], y[i-1]), y[j]))
    return ridge(step), ridge(lead)


def schedule(name, value, phase, age, forecast, limit, radii):
    # The policy only gets information available before a paid read.
    if name == "periodic":
        return phase >= value
    if name == "risk":
        return forecast >= limit - value * radii[-1]
    if name == "margin":
        return abs(forecast - limit) <= value * radii[min(int(age // 10), 2)]
    raise ValueError(name)


def predict(public, buy_temperature, model, policy, limit, radii, alert_shift):
    step, lead = model
    predictions = []
    reads = []
    used_block = -1
    last_read = -1e8
    prev = public[0]
    lagged = previous = prev[2]   # ambient initialization shared by all policies
    for i, now in enumerate(public):
        elapsed = now[0] - public[0][0]
        block, phase = divmod(elapsed, BLOCK)
        estimated = step(features(now, prev, previous, lagged)) if i else previous
        forecast = lead(features(now, prev, estimated, previous))
        age = elapsed - last_read
        pre = forecast
        if used_block != block and (phase >= 28 or schedule(*policy, phase, age,
                                                            forecast + alert_shift, limit, radii)):
            estimated = buy_temperature(i)
            forecast = lead(features(now, prev, estimated, previous))
            reads.append(i)
            used_block = block
            last_read = elapsed
        require(math.isfinite(forecast), "nonfinite forecast")
        predictions.append((forecast, forecast + alert_shift > limit, pre, age))
        lagged, previous, prev = previous, estimated, now
    return predictions, reads


def score(trace, estimates, reads, limit):
    times = [r[0] for r in trace.public]
    first = times[0]
    # Count only full issue blocks for which the complete +10s target window exists.
    blocks = int((times[-1] - first - HORIZON - TOLERANCE) // BLOCK)
    require(blocks > 0, "insufficient complete forecast blocks")
    by_block = {k: [0, 0, 0, 0] for k in range(blocks)}  # FN, FP, positives, count
    costs = [int((times[i]-first)//BLOCK) for i in reads]
    require(all(costs.count(k) == 1 for k in range(blocks)), "budget mismatch")
    errors, residuals = [], []
    for i, (forecast, alarm, before, age) in enumerate(estimates):
        block = int((times[i] - first) // BLOCK)
        if block >= blocks:
            continue
        j = bisect_left(times, times[i] + HORIZON)
        if j >= len(times) or times[j] - times[i] > HORIZON + TOLERANCE:
            continue
        positive = trace.temperature[j] > limit
        errors.append(abs(forecast - trace.temperature[j]))
        residuals.append((trace.temperature[j] - forecast, trace.temperature[j] - before, age))
        counts = by_block[block]
        for k, v in enumerate((positive and not alarm, alarm and not positive, positive, 1)):
            counts[k] += int(v)
    require(bool(errors), "no targets within deadline tolerance")
    fn, fp, pos, total = map(sum, zip(*by_block.values()))
    events = []
    for j in range(1, len(times)):
        t = times[j]
        if (t < first + HORIZON or t >= first + BLOCK * blocks or
                not (trace.temperature[j-1] <= limit < trace.temperature[j])):
            continue
        alarms = [times[i] for i in range(bisect_left(times, t-HORIZON), j) if estimates[i][1]]
        events.append({"crossing": round(t, 3), "lead": round(t-min(alarms), 3) if alarms else None})
    return {"origins": total, "positives": pos, "false_negatives": fn, "false_positives": fp,
            "weighted_loss": 4*fn + fp, "cost_per_origin": round((4*fn+fp)/total, 6),
            "mae_celsius": round(mean(errors), 6), "paid_reads": blocks,
            "reads_at": [round(times[i], 3) for i in reads if times[i] < first + BLOCK*blocks],
            "crossings": events, "block_losses": [4*v[0]+v[1] for v in by_block.values()]}, residuals


def evaluate(trace, model, policy, limit, radii, shift):
    outputs, reads = predict(trace.public, trace.temperature.__getitem__, model, policy, limit, radii, shift)
    return score(trace, outputs, reads, limit)


def configure(training):
    n = len(training.public)
    a, b = n*6//10, n*8//10
    fit_trace = training.slice(0, a)
    cal = training.slice(a, b)
    select = training.slice(b, n)
    model = fit(fit_trace)
    limit = quantile(fit_trace.temperature, .75)
    _, residuals = evaluate(cal, model, ("periodic", 0), limit, [1]*3, 0)
    shift = quantile([e[0] for e in residuals], .8)
    radii = []
    for group in range(3):
        values = [abs(e[1] - shift) for e in residuals if min(int(e[2]//10), 2) == group]
        require(bool(values), "empty calibration age group")
        radii.append(max([quantile(values, .8)] + radii))
    candidates = {"periodic": range(0, 29), "risk": (.5, 1, 2), "margin": (.5, 1, 2)}
    chosen = {}
    for name, settings in candidates.items():
        # Select by the preregistered primary cost. Prefer the first setting on a tie.
        chosen[name] = min(settings, key=lambda v: evaluate(select, model, (name,v), limit, radii, shift)[0]["weighted_loss"])
    return model, limit, radii, shift, chosen


def verify(archive):
    manifest = json.loads((HERE/"FREEZE.json").read_text())
    for path, expected in manifest["files"].items():
        require(sha256((HERE/path).read_bytes()).hexdigest() == expected, f"freeze mismatch: {path}")
    require(sha256(ARCHIVE.read_bytes()).hexdigest() == manifest["archive_sha256"], "source ZIP changed")
    for key, digest in manifest["members"].items():
        require(sha256(archive.read(PREFIX + key)).hexdigest() == digest, "member changed: " + key)


def run():
    with ZipFile(ARCHIVE) as archive:
        verify(archive)
        train = load_trace(archive, TRAIN)
        model, limit, radii, shift, chosen = configure(train)
        trace = load_trace(archive, TEST)
    arms = {"start": ("periodic",0), "middle": ("periodic",15), "end": ("periodic",28),
            "trained_periodic": ("periodic",chosen["periodic"]), "risk": ("risk",chosen["risk"]),
            "margin": ("margin",chosen["margin"])}
    results = {k:evaluate(trace, model, policy, limit, radii, shift)[0] for k, policy in arms.items()}
    controls = [name for name in arms if name != "margin"]
    best = min(results[k]["weighted_loss"] for k in controls)
    delta = results["margin"]["weighted_loss"] - best
    primary = results["margin"]
    viable = 0 < primary["positives"] < primary["origins"] and len(primary["crossings"]) >= 2
    direction = "LOWER" if delta < 0 else ("TIE" if delta == 0 else "HIGHER")
    return {"train_rows":len(train.public), "validation_rows":len(trace.public),
            "validation_clock":[trace.public[0][0],trace.public[-1][0]],
            "threshold_celsius":limit, "alert_shift_celsius":shift, "age_radii":radii,
            "train_selected":chosen, "arms":results, "best_controls":[k for k in controls if results[k]["weighted_loss"] == best],
            "margin_minus_best_loss":delta, "observed_cost":direction, "event_check":
            "EVALUABLE_ON_THIS_TRACE" if viable else "INCONCLUSIVE_EVENT_COVERAGE"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare a replay with the recorded result")
    args = parser.parse_args()
    result = run()
    if args.verify:
        require(result == json.loads((HERE/"result.json").read_text()), "replay differs from result")
        print("Frozen result reproduced.")
    else:
        print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))
