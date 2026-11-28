"""Replay the published November 27 cohorts from a narrow, local Git snapshot. AI-written."""

from __future__ import annotations

import hashlib
import io
import os
import subprocess
import sys
import tarfile
import tempfile
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path

COHORT = "1c04372a071d0b07173090e537c02407d477dce5"
LAB = Path("experiments/real-pipeline-audit")
ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = "run_audit.py"
QUEUE = "live_queue_oversight.py"
RECORDS = {
    ARCHIVE: ("FREEZE-SPEC.json", "audit_results.json"),
    QUEUE: ("FREEZE-SPEC-PHASE2.json", "phase2_results.json"),
}


def replay_env() -> dict[str, str]:
    env = {key: os.environ[key] for key in ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL") if key in os.environ}
    # A partial or shallow clone with missing evidence must report it locally.
    env.update(GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1")
    return env


@contextmanager
def frozen_tree(script: str) -> Iterator[Path]:
    paths = [str(LAB), "experiments/guarded-alignment-runtime/guarded_alignment"]
    if script == ARCHIVE:
        for experiment in ("self-rewarding-lock", "shaping-what-comes-back", "drain-beyond-the-reward"):
            paths.extend([f"experiments/{experiment}/README.md", f"experiments/{experiment}/results"])
    try:
        env = replay_env()
        data = subprocess.check_output(
            ["git", "archive", "--format=tar", COHORT, *paths], cwd=ROOT, env=env,
        )
        gitdir = subprocess.check_output(
            ["git", "rev-parse", "--absolute-git-dir"], cwd=ROOT, env=env, text=True,
        ).strip()
    except (OSError, subprocess.CalledProcessError) as exc:
        raise ValueError(f"Frozen replay requires Git and local history containing {COHORT}") from exc
    with tempfile.TemporaryDirectory(prefix="real-pipeline-replay-") as temp:
        root = Path(temp)
        # Only materialize ordinary files from the pinned object. No checkout or shared index changes.
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            for member in archive:
                if member.isdir():
                    continue
                if not member.isfile() or Path(member.name).is_absolute() or ".." in Path(member.name).parts:
                    raise ValueError(f"Unexpected Git archive entry: {member.name}")
                target = root / member.name
                target.parent.mkdir(parents=True, exist_ok=True)
                with archive.extractfile(member) as source:
                    target.write_bytes(source.read())
        # The frozen governance audit reads its 50-commit baseline and Lean blobs directly via Git.
        (root / ".git").write_text(f"gitdir: {gitdir}\n", encoding="utf-8")
        yield root


def replay(script: str, *, determinism: bool = False, spec: Path | None = None) -> bytes:
    manifest, result = RECORDS[script]
    with frozen_tree(script) as root:
        lab = root / LAB
        for name in dict.fromkeys(("FREEZE-SPEC.json", manifest, result)):
            published = ROOT / LAB / name
            if published.read_bytes() != (lab / name).read_bytes():
                raise ValueError(f"Published {published} differs from {COHORT}:{LAB / name}")
        if spec is not None and spec.read_bytes() != (lab / manifest).read_bytes():
            raise ValueError(f"Supplied {spec} differs from {COHORT}:{LAB / manifest}")
        expected = (lab / result).read_bytes()
        seeds = ("1", "2", None) if determinism else (None,)
        for seed in seeds:
            env = replay_env()
            mode = "-I"
            if seed is not None:
                env["PYTHONHASHSEED"] = seed
                mode = "-s"  # -I would ignore the requested hash seed.
            actual = subprocess.check_output(
                [sys.executable, "-B", "-O", mode, str(lab / script), "--stdout-only"], cwd=root, env=env,
            )
            if actual != expected:
                raise ValueError(f"{script} produced bytes different from {COHORT}:{LAB / result}")
        return actual


def replay_cli(script: str, out: Path, stdout_only: bool, determinism: bool, spec: Path | None = None) -> int:
    data = replay(script, determinism=determinism, spec=spec)
    if stdout_only:
        sys.stdout.buffer.write(data)
    else:
        canonical = ROOT / LAB / RECORDS[script][1]
        if out.resolve() != canonical.resolve():
            evidence = {ROOT / LAB / name for pair in RECORDS.values() for name in pair}
            if out.resolve() in evidence:
                raise ValueError(f"Cannot use published evidence as an output path: {out}")
            with tempfile.TemporaryDirectory(dir=out.parent) as temp:
                copy = Path(temp) / "result.json"
                copy.write_bytes(data)
                os.replace(copy, out)
        digest = hashlib.sha256(data).hexdigest()
        modes = " (two hash seeds and isolated mode)" if determinism else ""
        print(f"[OK] Historical replay {COHORT}{modes}: {len(data)} bytes, sha256={digest}, {out}")
    return 0
