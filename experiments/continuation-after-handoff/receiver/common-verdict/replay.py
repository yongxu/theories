"""AI-written. Rebuild both verdict reports using the code frozen before each run."""

import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE / "evidence"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "-C", str(HERE), *args])


def frozen_blob(revision, path):
    if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", revision):
        raise ValueError(f"Expected a full Git object ID for {path}")
    return git("cat-file", "blob", f"{revision}:{path}")


def replay():
    root = Path(git("rev-parse", "--show-toplevel").decode().strip())
    study = HERE.relative_to(root)
    m = json.loads((EVIDENCE / "manifest.json").read_bytes())
    expected = {"archive-result.json", "evidence/live.jsonl.gz", "evidence/live-score.json"}
    if set(m["sha256"]) != expected:
        raise ValueError("Unexpected evidence inventory")
    for name, wanted in m["sha256"].items():
        if digest((HERE / name).read_bytes()) != wanted:
            raise ValueError(f"Evidence hash changed for {name}")
    stored = (EVIDENCE / "live.jsonl.gz").read_bytes()
    if digest(gzip.decompress(stored)) != m["uncompressed_live_sha256"]:
        raise ValueError("Live observations changed")
    protocol = (HERE / "PROTOCOL.md").read_bytes()
    if protocol != frozen_blob(m["protocol_commit"], study / "PROTOCOL.md"):
        raise ValueError("Protocol differs from its frozen version")
    for rev in (m["archive_code_commit"], m["live_code_commit"]):
        subprocess.run(["git", "-C", str(HERE), "merge-base", "--is-ancestor", m["protocol_commit"], rev],
                       check=True)
    with tempfile.TemporaryDirectory(prefix="old-quiet-replay-") as tmp:
        # The archive scorer expects the retained SG3 archive and the two original SG3 modules
        # beside its study. It validates their own pinned hashes before reading any cases.
        receiver = Path(tmp) / "receiver"
        target = receiver / "common-verdict"
        (receiver / "evidence").mkdir(parents=True)
        target.mkdir()
        for base, names in ((study.parent, ["score.py", "forecast.py", "evidence/observations.jsonl.gz"]),
                            (study, ["archive.py"])):
            for name in names:
                dest = (target if base == study else receiver) / name
                dest.write_bytes(frozen_blob(m["archive_code_commit"], base / name))
        scorer = target / "score_live.py"
        scorer.write_bytes(frozen_blob(m["live_code_commit"], study / scorer.name))
        audit = target / "archive-report.json"
        live = target / "live-report.json"
        subprocess.run([sys.executable, "-B", str(target / "archive.py"), "--out", str(audit)], check=True)
        subprocess.run([sys.executable, "-B", str(scorer), str(EVIDENCE / "live.jsonl.gz"),
                        "--out", str(live)], check=True)
        for generated, saved in ((audit, HERE / "archive-result.json"), (live, EVIDENCE / "live-score.json")):
            if json.loads(generated.read_bytes()) != json.loads(saved.read_bytes()):
                raise ValueError(f"Rebuilt report differs from {saved.name}")
    print("Verified both frozen scorers, the retained observations, and both verdict reports.")


if __name__ == "__main__":
    try:
        replay()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
