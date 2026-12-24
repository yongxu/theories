"""Find what the bridge tests need, or skip and say what is missing.

Some inputs left the working tree at v1.0 and live only in the read-only tag `archive/v1-final`.
Most WASM modules must be built first. A test that lacks either is skipped, never passed.
"""
from __future__ import annotations

import atexit
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
_TAG = "archive/v1-final"
_scratch: Path | None = None


def archived(rel: str) -> Path:
    """A copy of `rel` as it stands in the archive tag."""
    global _scratch
    show = subprocess.run(["git", "-C", str(ROOT), "show", f"{_TAG}:{rel}"],
                          capture_output=True, check=False)
    if show.returncode != 0:
        raise unittest.SkipTest(f"{rel} is only in the git tag {_TAG}, which is not available here")
    if _scratch is None:
        _scratch = Path(tempfile.mkdtemp(prefix="wen-bridge-"))
        atexit.register(shutil.rmtree, _scratch, ignore_errors=True)
    target = _scratch / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(show.stdout)
    return target


def built(module: str) -> bool:
    name = {"stage2": "wen-stage2"}.get(module, f"daoli_{module}_wasm")
    places = ("wen/target/wasm32-unknown-unknown/release", "wen/web/dist", "wen/target/phase4b")
    return any((ROOT / place / f"{name}.wasm").is_file() for place in places)


def needs(*modules: str):
    missing = [m for m in modules if not built(m)]
    return unittest.skipIf(missing, f"WASM module not built: {', '.join(missing)}")
