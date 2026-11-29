"""AI-written, 29 November 2026. Prospective local receipt archiving."""

import argparse
from collections import deque
from datetime import datetime, timezone
import gzip
from hashlib import sha256
import json
import math
from pathlib import Path
import platform
import random
from statistics import median
import subprocess
from time import monotonic_ns, sleep
import zlib


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GZIP = Path("/usr/bin/gzip")
LOCKED = ("PROTOCOL.md", "PAYLOADS.json", "archive.py", "test_archive.py")
PILOT_RECORDS = ("pilot.started.json", "calibration.json")
ARMS = ("always_fast", "always_slow", "size_content", "recent_duration", "fresh_simple", "fresh_model")
PILOT_ARMS = ("always_fast", "always_slow", "probe_then_slow")
PROBE_ARMS = ("fresh_simple", "fresh_model", "probe_then_slow")
MIB = 1024 * 1024
MS = 1_000_000
PREFIX = 96 * 1024
PILOT_REPEATS = 4
VALIDATION_REPEATS = 5
RATES = (4, 6, 8, 10, 12, 15, 18, 22, 27, 33, 40, 52, 68, 88)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, timeout=5)


def read_json(name):
    return json.loads((HERE / name).read_text())


def lock(frozen_at, names):
    commit = git("rev-parse", "--verify", f"{frozen_at}^{{commit}}").decode().strip()
    require(len(frozen_at) == 40 and commit == frozen_at, "provide the full freeze commit")
    git("merge-base", "--is-ancestor", commit, "HEAD")
    for name in names:
        path = HERE / name
        frozen_bytes = git("show", f"{commit}:{path.relative_to(ROOT)}")
        require(frozen_bytes == path.read_bytes(), f"working file differs from freeze: {name}")
    return commit


def load(phase, manifest):
    specs = manifest["cohorts"]
    require({row["family"] for row in specs["pilot"]}.isdisjoint(row["family"] for row in specs["validation"]),
            "families must be disjoint")
    pins = [row["git_blob"] for cohort in specs.values() for row in cohort]
    require(len(pins) == len(set(pins)), "duplicate payload blob")
    require(sum(row["bytes"] for row in specs[phase]) <= 32 * MIB, "cohort exceeds input cap")
    payloads = {}
    for spec in specs[phase]:
        path = spec["path"]
        size = spec["bytes"]
        require(MIB <= size <= 10 * MIB, f"payload outside size limits: {path}")
        ref = f'{manifest["source_commit"]}:{path}'
        require(git("rev-parse", ref).decode().strip() == spec["git_blob"], f"payload pin mismatch: {path}")
        payload = git("cat-file", "blob", spec["git_blob"])
        require(len(payload) == size, f"payload length mismatch: {path}")
        payloads[path] = (payload, sha256(payload).hexdigest())
    return payloads


def compress(payload, level):
    return subprocess.run([GZIP, "-n", f"-{level}", "-c"], input=payload, capture_output=True,
                          check=True, timeout=2).stdout


def metadata(sample, size):
    return (size / MIB, (sample.count(b" ") + sample.count(b"\n")) / len(sample),
            sample.count(b'"') / len(sample))


def probe_features(probe):
    return (probe["ns"] / MS, probe["bytes"] / PREFIX)


def ridge(examples):
    features, targets = zip(*examples)
    columns = list(zip(*features))
    n = len(examples)
    centers = [math.fsum(col) / n for col in columns]
    scales = [math.sqrt(math.fsum((v - m) ** 2 for v in col) / n) or 1
              for col, m in zip(columns, centers)]
    columns = [(1.0,) * n] + [tuple((v - m) / s for v in col)
                              for col, m, s in zip(columns, centers, scales)]
    matrix = [[math.fsum(a * b for a, b in zip(left, right)) for right in columns]
              + [math.fsum(a * b for a, b in zip(left, targets))] for left in columns]
    width = len(matrix)
    for i in range(1, width):
        matrix[i][i] += n / 20
    for i in range(width):
        pivot = max(range(i, width), key=lambda row: abs(matrix[row][i]))
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        diagonal = matrix[i][i]
        matrix[i] = [value / diagonal for value in matrix[i]]
        for j in range(width):
            if i != j:
                factor = matrix[j][i]
                matrix[j] = [a - factor * b for a, b in zip(matrix[j], matrix[i])]
    return {"centers": centers, "scales": scales, "weights": [row[-1] for row in matrix]}


def prediction_rate(model, features):
    centered = [(v - m) / s for v, m, s in zip(features, model["centers"], model["scales"], strict=True)]
    return max(1, math.fsum(a * b for a, b in zip([1, *centered], model["weights"], strict=True)))


def expected_slow_ns(arm, features, probe, recent, fitted):
    if arm == "fresh_simple":
        # Both probe rules use the same inputs, feature scaling and pilot observations.
        current = (*features, *probe_features(probe))
        closest = sorted(fitted["probed_examples"], key=lambda row: math.fsum(
            ((a - b) / scale) ** 2 for a, b, scale in
            zip(current, row["features"], fitted["fresh_model"]["scales"], strict=True)))
        rate = median(row["slow_ms_per_mib"] for row in closest[:5])
    elif arm == "fresh_model":
        rate = prediction_rate(fitted["fresh_model"], (*features, *probe_features(probe)))
    else:
        rate = prediction_rate(fitted["size_content"], features)
        if arm == "recent_duration" and recent:
            rate *= min(2.0, max(0.5, median(recent)))
    return round(rate * features[0] * MS)


def deadline_ns(rate, size):
    return 3 * MS + rate * MS * size // MIB


def trial(payload, digest, arm, recent, fitted):
    started = monotonic_ns()
    features = None
    probe = None
    expected_ns = None
    choice_ns = None
    deadline = None if fitted is None else deadline_ns(fitted["deadline_rate_ms_per_mib"], len(payload))
    if arm not in ARMS[:2]:
        sample = payload[:PREFIX]
        features = metadata(sample, len(payload))
    if arm in PROBE_ARMS:
        probe_start = monotonic_ns()
        preview = compress(sample, 6)
        probe = {"ns": monotonic_ns() - probe_start, "bytes": len(preview)}
    if arm == "always_fast":
        level = 1
    elif arm in ("always_slow", "probe_then_slow"):
        level = 6
    else:
        expected_ns = expected_slow_ns(arm, features, probe, recent, fitted)
        choice_ns = monotonic_ns() - started
        level = 6 if choice_ns + expected_ns <= deadline else 1
    zipped_at = monotonic_ns()
    compressed = compress(payload, level)
    ended = monotonic_ns()

    # Verify the artifact independently of prediction and of the deadline clock.
    decoded = gzip.decompress(compressed)
    verified = len(decoded) == len(payload) and sha256(decoded).hexdigest() == digest
    if arm == "always_slow" and fitted is None:
        features = metadata(payload[:PREFIX], len(payload))
    if arm == "recent_duration" and level == 6:
        normal = expected_slow_ns("size_content", features, None, (), fitted)
        recent.append((ended - zipped_at) / normal)
    return {"arm": arm, "level": level, "features": features, "probe": probe,
            "expected_slow_ns": expected_ns, "choice_ns": choice_ns, "deadline_ns": deadline,
            "elapsed_ns": ended - started, "compression_ns": ended - zipped_at,
            "archive_bytes": len(compressed), "archive_sha256": sha256(compressed).hexdigest(),
            "verified": verified}


def schedule(paths, arms, repeats, seed):
    rng = random.Random(seed)
    for repeat in range(1, repeats + 1):
        order = list(paths)
        rng.shuffle(order)
        for path in order:
            arm_order = list(arms)
            rng.shuffle(arm_order)
            for arm in arm_order:
                yield repeat, path, arm


def run(payloads, arms, repeats, seed, fitted):
    rows = []
    started = monotonic_ns()
    prior_repeat = 0
    for repeat, path, arm in schedule(payloads, arms, repeats, seed):
        try:
            require(monotonic_ns() - started < 45_000 * MS, "timed run reached its 45 second cap")
            if repeat != prior_repeat:
                recent = deque(maxlen=4)
                if prior_repeat:
                    sleep(0.25)
                prior_repeat = repeat
            payload, digest = payloads[path]
            row = trial(payload, digest, arm, recent, fitted)
            rows.append({"repetition": repeat, "path": path, "input_bytes": len(payload), **row})
            require(row["verified"], f"decoded archive disagrees with pinned input: {path} ({arm})")
        except (OSError, EOFError, ValueError, zlib.error, subprocess.SubprocessError) as error:
            return rows, {"repetition": repeat, "path": path, "arm": arm, "error": str(error)}, monotonic_ns() - started
    return rows, None, monotonic_ns() - started


def fit_rate(row):
    return row["compression_ns"] / MS * MIB / row["input_bytes"]


def calibrate(pilot_rows):
    by_arm = {arm: [row for row in pilot_rows if row["arm"] == arm] for arm in PILOT_ARMS}
    eligibility = []
    for rate in RATES:
        ready = {arm: sum(row["elapsed_ns"] <= deadline_ns(rate, row["input_bytes"]) for row in rows)
                 for arm, rows in by_arm.items()}
        eligibility.append({"rate": rate, "on_time": ready})
    pairs = {(row["path"], row["repetition"], row["arm"]): row for row in pilot_rows}
    paths = {row["path"] for row in pilot_rows}
    useful = sorted(path for path in paths if all(
        100 * (pairs[path, rep, "always_fast"]["archive_bytes"] - pairs[path, rep, "always_slow"]["archive_bytes"])
        >= pairs[path, rep, "always_fast"]["input_bytes"] for rep in range(1, PILOT_REPEATS + 1)))
    n = len(by_arm["always_fast"])
    eligible = [row for row in eligibility if 4 * row["on_time"]["always_fast"] >= 3 * n
                and 4 * row["on_time"]["always_slow"] <= 3 * n
                and 4 * row["on_time"]["probe_then_slow"] >= n]
    diagnostics = {"deadline_grid": eligibility, "payloads_with_one_percent_extra_savings": useful}
    if len(useful) < 2 or not eligible:
        return None, diagnostics
    winning = min(eligible, key=lambda row: (abs(2 * row["on_time"]["probe_then_slow"] - n), row["rate"]))
    probed_examples = [{"features": (*row["features"], *probe_features(row["probe"])), "slow_ms_per_mib": fit_rate(row)}
                       for row in by_arm["probe_then_slow"]]
    return {
        "deadline_rate_ms_per_mib": winning["rate"],
        "size_content": ridge([(row["features"], fit_rate(row)) for row in by_arm["always_slow"]]),
        "fresh_model": ridge([(row["features"], row["slow_ms_per_mib"]) for row in probed_examples]),
        "probed_examples": probed_examples,
    }, diagnostics


def totals(rows):
    tallies = {arm: {"net_saved_bytes": 0, "misses": 0} for arm in ARMS}
    for row in rows:
        tally = tallies[row["arm"]]
        hit = row["verified"] and row["elapsed_ns"] <= row["deadline_ns"]
        tally["net_saved_bytes"] += row["input_bytes"] - row["archive_bytes"] if hit else 0
        tally["misses"] += not hit
    return tallies


def score(rows):
    pooled = totals(rows)
    repeated = {repeat: totals([r for r in rows if r["repetition"] == repeat])
                for repeat in range(1, VALIDATION_REPEATS + 1)}
    primary = pooled["fresh_model"]
    rivals = [arm for arm in ARMS if arm != "fresh_model"]
    differences = {arm: {
        "net_saved_bytes": primary["net_saved_bytes"] - pooled[arm]["net_saved_bytes"],
        "misses": primary["misses"] - pooled[arm]["misses"],
        "repetition_saved_bytes": [report["fresh_model"]["net_saved_bytes"] - report[arm]["net_saved_bytes"]
                                   for report in repeated.values()],
    } for arm in rivals}
    supported = all(gap["net_saved_bytes"] > 0 and gap["misses"] <= 0
                    and min(gap["repetition_saved_bytes"]) >= 0 for gap in differences.values())
    return {"verdict": "supported" if supported else "defeated", "pooled": pooled,
            "repetitions": repeated, "fresh_model_differences": differences}


def validate_rows(rows, phase, manifest, fitted):
    validation = phase == "validation"
    paths = {spec["path"]: spec["bytes"] for spec in manifest["cohorts"][phase]}
    pairs = schedule(paths, ARMS if validation else PILOT_ARMS,
                     VALIDATION_REPEATS if validation else PILOT_REPEATS, 251129 if validation else 251128)
    current_repeat = None
    for row, (repeat, path, arm) in zip(rows, pairs, strict=True):
        if repeat != current_repeat:
            current_repeat = repeat
            recent = deque(maxlen=4)
        require((row["repetition"], row["path"], row["arm"]) == (repeat, path, arm), "row out of schedule")
        require(row["input_bytes"] == paths[path] and row["verified"], "invalid input or archive")
        require(0 < row["compression_ns"] <= row["elapsed_ns"], "invalid timed interval")
        if arm in PROBE_ARMS:
            require(0 < row["probe"]["ns"] <= row["elapsed_ns"] - row["compression_ns"], "probe time missing")
        else:
            require(row["probe"] is None, "unused probe could affect deadline")
        if not validation:
            require(row["deadline_ns"] is None, "pilot had a deadline")
        else:
            require(row["deadline_ns"] == deadline_ns(fitted["deadline_rate_ms_per_mib"], paths[path]),
                    "deadline differs from calibration")
        if arm == "always_fast":
            level = 1
        elif arm in ("always_slow", "probe_then_slow"):
            level = 6
        else:
            expected = expected_slow_ns(arm, row["features"], row["probe"], recent, fitted)
            acquisition = 0 if row["probe"] is None else row["probe"]["ns"]
            require(acquisition <= row["choice_ns"] <= row["elapsed_ns"] - row["compression_ns"],
                    "invalid choice clock")
            require(row["expected_slow_ns"] == expected, "decision estimate differs")
            level = 6 if row["choice_ns"] + expected <= row["deadline_ns"] else 1
            if arm == "recent_duration" and level == 6:
                normal = expected_slow_ns("size_content", row["features"], None, (), fitted)
                recent.append(row["compression_ns"] / normal)
        require(row["level"] == level, "archive action differs from policy")


def validate_batch(rows, phase, manifest, fitted, batch_elapsed_ns, fault):
    if fault is not None:
        return fault
    try:
        require(batch_elapsed_ns >= sum(row["elapsed_ns"] for row in rows), "batch clock mismatch")
        validate_rows(rows, phase, manifest, fitted)
    except ValueError as error:
        return {"stage": "receipt validation", "error": str(error)}
    return None


def canonical(obj):
    return json.dumps(obj, indent=2, allow_nan=False) + "\n"


def write_once(name, obj):
    with (HERE / name).open("x") as out:
        out.write(canonical(obj))


def measured_pins(phase, manifest, payloads):
    return [{**spec, "sha256": payloads[spec["path"]][1]} for spec in manifest["cohorts"][phase]]


def reserve(phase, freeze, manifest, payloads):
    start = {"freeze": freeze, "started_utc": datetime.now(timezone.utc).isoformat(),
             "payloads": measured_pins(phase, manifest, payloads)}
    write_once(f"{phase}.started.json", start)
    return start


def verify_start(phase, report, manifest):
    start = read_json(f"{phase}.started.json")
    require(start == report["start"], "phase receipt differs from its exclusive start record")
    require(start["payloads"] == measured_pins(phase, manifest, load(phase, manifest)), "input digest differs")


def environment():
    return {"python": platform.python_version(), "machine": platform.machine(),
            "os": platform.platform(), "gzip": subprocess.check_output([GZIP, "--version"], text=True).strip(),
            "gzip_sha256": sha256(GZIP.read_bytes()).hexdigest()}


def verify(manifest):
    pilot = read_json("calibration.json")
    lock(pilot["start"]["freeze"], LOCKED)
    verify_start("pilot", pilot, manifest)
    if pilot["fault"] is not None:
        print("invalid pilot, fault preserved")
        return
    require(validate_batch(pilot["jobs"], "pilot", manifest, None, pilot["batch_elapsed_ns"], None) is None,
            "pilot receipt fails timing guard")
    fitted, diagnostics = calibrate(pilot["jobs"])
    require(canonical((fitted, diagnostics)) == canonical((pilot["fitted"], pilot["diagnostics"])),
            "calibration receipt differs from the recorded jobs")
    if fitted is None:
        print("no qualifying pilot tradeoff, validation not run")
        return
    if not (HERE / "result.json").exists():
        require(not (HERE / "validation.started.json").exists(), "validation started without a complete receipt")
        print("pilot qualified, validation has not started")
        return
    result = read_json("result.json")
    lock(result["start"]["freeze"], (*LOCKED, *PILOT_RECORDS))
    verify_start("validation", result, manifest)
    if result["fault"] is None:
        require(validate_batch(result["jobs"], "validation", manifest, fitted, result["batch_elapsed_ns"], None) is None,
                "validation receipt fails timing guard")
        require(canonical(score(result["jobs"])) == canonical(result["summary"]), "result did not rescore")
    print(result["summary"]["verdict"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--calibrate", action="store_true")
    mode.add_argument("--record", action="store_true")
    mode.add_argument("--verify", action="store_true", help="rescore stored jobs without retiming any payload")
    parser.add_argument("--frozen-at")
    args = parser.parse_args()
    manifest = read_json("PAYLOADS.json")
    if args.verify:
        verify(manifest)
        return
    require(args.frozen_at is not None, "a timing run requires a prior freeze commit")
    host = environment()
    if args.calibrate:
        freeze = lock(args.frozen_at, LOCKED)
        require(not (HERE / "calibration.json").exists(), "pilot already recorded")
        payloads = load("pilot", manifest)
        start = reserve("pilot", freeze, manifest, payloads)
        jobs, fault, batch_elapsed_ns = run(payloads, PILOT_ARMS, PILOT_REPEATS, 251128, None)
        fault = validate_batch(jobs, "pilot", manifest, None, batch_elapsed_ns, fault)
        fitted, diagnostics = calibrate(jobs) if fault is None else (None, None)
        write_once("calibration.json", {"start": start, "batch_elapsed_ns": batch_elapsed_ns,
                   "environment": host, "fault": fault,
                   "fitted": fitted, "diagnostics": diagnostics, "jobs": jobs})
        print(fault or diagnostics, "chosen rate", None if fitted is None else fitted["deadline_rate_ms_per_mib"])
    else:
        freeze = lock(args.frozen_at, (*LOCKED, *PILOT_RECORDS))
        require(not (HERE / "result.json").exists(), "validation already recorded")
        pilot = read_json("calibration.json")
        require(pilot["fault"] is None and pilot["fitted"] is not None, "pilot did not qualify")
        require(pilot["environment"] == host, "timed host executables or versions changed since calibration")
        fitted = pilot["fitted"]
        payloads = load("validation", manifest)
        start = reserve("validation", freeze, manifest, payloads)
        jobs, fault, batch_elapsed_ns = run(payloads, ARMS, VALIDATION_REPEATS, 251129, fitted)
        fault = validate_batch(jobs, "validation", manifest, fitted, batch_elapsed_ns, fault)
        summary = score(jobs) if fault is None else {"verdict": "invalid"}
        write_once("result.json", {"start": start, "batch_elapsed_ns": batch_elapsed_ns,
                   "environment": host, "fault": fault,
                   "summary": summary, "jobs": jobs})
        print(summary)


if __name__ == "__main__":
    main()
