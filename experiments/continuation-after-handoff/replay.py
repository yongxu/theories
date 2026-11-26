"""AI-written retrospective verifier of retained evidence for the handoff study."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zlib


STUDY = Path(__file__).resolve().parent
RAW = ("policy-runs.jsonl", "forced-paths.jsonl")
REPORTS = ("scores.json", "path-audit.json", "verdicts.json")
FROZEN = ("verify.py", "check_paths.py", "verdicts.py", "workloads.py", "oracle.py", "policies.json")


def unique_object(items):
    result = {}
    for key, value in items:
        if key in result:
            raise ValueError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def read_json(path):
    with path.open(encoding="utf-8") as stream:
        return json.load(stream, object_pairs_hook=unique_object)


def verify_hash(path, expected):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    if digest.hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch for {path.name}")


def extract_scorers(staging, revision):
    if not isinstance(revision, str) or not re.fullmatch(r"[0-9a-f]{7,64}", revision):
        raise ValueError("freeze_commit must be a Git commit hash")
    git = ["git", "-C", str(STUDY)]
    prefix = subprocess.check_output([*git, "rev-parse", "--show-prefix"], text=True).rstrip("\n")
    commit = subprocess.check_output([*git, "rev-parse", "--verify", f"{revision}^{{commit}}"],
                                     text=True).strip()
    for name in FROZEN:
        source = subprocess.check_output([*git, "cat-file", "blob", f"{commit}:{prefix}{name}"])
        (staging / name).write_bytes(source)
    return commit


def replay(evidence):
    manifest = read_json(evidence / "manifest.json")
    stored = {name + ".gz" for name in RAW} | set(REPORTS)
    if set(manifest["sha256"]) != stored or set(manifest["uncompressed_sha256"]) != set(RAW):
        raise ValueError("manifest does not name the complete expected evidence set")
    for name in sorted(stored):
        verify_hash(evidence / name, manifest["sha256"][name])

    with tempfile.TemporaryDirectory(prefix="handoff-replay-") as directory:
        staging = Path(directory)
        commit = extract_scorers(staging, manifest["freeze_commit"])
        for name in RAW:
            with gzip.open(evidence / (name + ".gz"), "rb") as source, (staging / name).open("wb") as dest:
                shutil.copyfileobj(source, dest)
            verify_hash(staging / name, manifest["uncompressed_sha256"][name])

        policy, paths = RAW
        commands = (
            ("scores.json", ["verify.py", policy, "policies.json"]),
            ("path-audit.json", ["check_paths.py", paths, "--profiles", "policies.json"]),
            ("verdicts.json", ["verdicts.py", policy, paths, "policies.json"]),
        )
        for report, args in commands:
            subprocess.run([sys.executable, "-E", "-s", "-B", "-O", *args, "--out", report],
                           cwd=staging, check=True)
            original = json.dumps(read_json(evidence / report), sort_keys=True, allow_nan=False)
            regenerated = json.dumps(read_json(staging / report), sort_keys=True, allow_nan=False)
            if original != regenerated:
                raise ValueError(f"frozen scorer disagrees with {report}")
    return commit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, default=STUDY / "evidence")
    args = parser.parse_args()
    try:
        commit = replay(args.evidence)
    except (KeyError, TypeError, ValueError, OSError, EOFError, zlib.error,
            subprocess.CalledProcessError) as error:
        parser.exit(1, f"replay failed: {error}\n")
    print(f"Verified 5 retained files, 2 decompressed logs, and 3 regenerated reports at {commit}.")


if __name__ == "__main__":
    main()
