"""Check the frozen SA1 design and bytes; --committed also requires a Git receipt."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAME = "FREEZE-SPEC.json"
OWNED = ("PROTOCOL.md", "sim_engine.py", "run_lab.py", "test_societal_allostasis_lab.py",
         "verify_freeze_manifest.py", "test_verify_freeze_manifest.py")
AUDITOR = ("tools/daoli.py",
           "experiments/guarded-alignment-runtime/guarded_alignment/cli.py",
           "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return (json.dumps(value, indent=2, ensure_ascii=False, allow_nan=False,
                       sort_keys=True) + "\n").encode("utf-8")


def manifest(design):
    return dict(design=design, sha256={name: digest((HERE / name).read_bytes()) for name in OWNED},
                auditor_sha256={name: digest((ROOT / name).read_bytes()) for name in AUDITOR})


def write_freeze(design):
    path = HERE / NAME
    frozen = encode(manifest(design))
    try:
        with path.open("xb") as out:
            out.write(frozen)
    except FileExistsError:
        if path.read_bytes() != frozen:
            raise ValueError("Existing freeze differs; refusing to replace it")
    return digest(frozen)


def check_bytes(data, expected):
    # Byte equality also rejects duplicate JSON keys, omissions and unregistered fields.
    if data != encode(expected):
        raise ValueError("Frozen design, file inventory, or SHA-256 mismatch")


def git_read(*args):
    proc = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, check=False)
    if proc.returncode:
        raise ValueError(f"Committed freeze unavailable: {proc.stderr.decode().strip()}")
    return proc.stdout


def check_commit():
    commit = git_read("rev-parse", "--verify", "HEAD^{commit}").decode().strip()
    for path in [*(HERE / n for n in (*OWNED, NAME)), *(ROOT / n for n in AUDITOR)]:
        if git_read("show", f"{commit}:{path.relative_to(ROOT)}") != path.read_bytes():
            raise ValueError(f"Working bytes differ from committed bytes for {path.name}")
    return commit


def verify(design, *, committed=False):
    spec = manifest(design)
    check_bytes((HERE / NAME).read_bytes(), spec)
    return spec, check_commit() if committed else None


if __name__ == "__main__":
    from run_lab import design

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--committed", action="store_true")
    args = parser.parse_args()
    _, receipt = verify(design(), committed=args.committed)
    print(f"Verified {NAME} {digest((HERE / NAME).read_bytes())}" +
          (f" at {receipt}" if receipt else ""))
