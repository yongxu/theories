"""AI-written. Verify receiver evidence and regenerate reports from each study's freeze."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import zlib


STUDY = Path(__file__).resolve().parent
REPORTS = {"scores.json": "score.py", "runtime.json": "runtime_case.py"}
ARCHIVE = "observations.jsonl.gz"


def unique_fields(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON field {key!r}")
        result[key] = value
    return result


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_fields)


def file_digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def frozen_tree(destination, revision, registration, reports):
    if not isinstance(revision, str) or not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", revision):
        raise ValueError("freeze_commit must be a full Git object ID")
    git = ["git", "-C", str(STUDY)]
    root = Path(subprocess.check_output([*git, "rev-parse", "--show-toplevel"], text=True).strip())
    commit = subprocess.check_output([*git, "rev-parse", "--verify", f"{revision}^{{commit}}"],
                                     text=True).strip()
    if commit != revision:
        raise ValueError("freeze_commit does not name the commit directly")
    study = STUDY.relative_to(root)
    index = study / registration
    registered = subprocess.check_output([*git, "cat-file", "blob", f"{commit}:{index}"])
    if (root / index).read_bytes() != registered:
        raise ValueError("local pre-registration differs from the frozen commit")
    paths = set()
    for line in registered.decode("utf-8").splitlines():
        entry = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if entry is None:
            raise ValueError(f"malformed freeze entry {line!r}")
        digest, name = entry.groups()
        path = Path(name)
        if path.is_absolute() or ".." in path.parts or str(path) != name or path in paths:
            raise ValueError(f"invalid or duplicate freeze path {name!r}")
        paths.add(path)
        data = subprocess.check_output([*git, "cat-file", "blob", f"{commit}:{name}"])
        if hashlib.sha256(data).hexdigest() != digest or file_digest(root / path) != digest:
            raise ValueError(f"freeze hash mismatch for {name}")
        target = destination / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    if any(study / script not in paths for script in reports.values()):
        raise ValueError("missing scorer in frozen input list")
    (destination / index).write_bytes(registered)
    return destination / study, len(paths)


def replay(evidence, manifest_name="manifest.json", registration="pre-registration.sha256",
           archive=ARCHIVE, reports=REPORTS):
    manifest = read_json(evidence / manifest_name)
    if set(manifest["sha256"]) != {archive, *reports}:
        raise ValueError(f"unexpected file list in {manifest_name}")
    for name, digest in manifest["sha256"].items():
        if file_digest(evidence / name) != digest:
            raise ValueError(f"retained evidence hash mismatch for {name}")
    with TemporaryDirectory(prefix="receiver-replay-") as directory:
        temp = Path(directory)
        source, count = frozen_tree(temp / "frozen", manifest["freeze_commit"], registration, reports)
        raw = temp / archive.removesuffix(".gz")
        with gzip.open(evidence / archive, "rb") as stream, raw.open("wb") as target:
            shutil.copyfileobj(stream, target)
        if file_digest(raw) != manifest["uncompressed_sha256"]:
            raise ValueError("decompressed observations hash mismatch")
        for name, script in reports.items():
            output = temp / name
            subprocess.run([sys.executable, "-E", "-s", "-B", str(source / script),
                            str(raw), "--out", str(output)], cwd=source, check=True)
            original = json.dumps(read_json(evidence / name), sort_keys=True, allow_nan=False)
            regenerated = json.dumps(read_json(output), sort_keys=True, allow_nan=False)
            if original != regenerated:
                raise ValueError(f"frozen replay differs from retained {name}")
    return count, manifest["freeze_commit"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, default=STUDY / "evidence")
    args = parser.parse_args()
    try:
        count, commit = replay(args.evidence)
        print(f"Verified {count} frozen inputs at {commit}, the original archive and both reports.")
        if (args.evidence / "timed-manifest.json").exists():
            count, commit = replay(args.evidence, "timed-manifest.json", "timed-pre-registration.sha256",
                                   "timed-observations.jsonl.gz", {"timed-scores.json": "timed_score.py"})
            print(f"Verified {count} frozen inputs at {commit}, the timed archive and its report.")
    except (KeyError, TypeError, ValueError, OSError, EOFError, zlib.error,
            subprocess.CalledProcessError) as error:
        parser.exit(1, f"replay failed: {error}\n")


if __name__ == "__main__":
    main()
