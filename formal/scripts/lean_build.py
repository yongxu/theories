"""Check a local Dao-only build before a proof export or executable comparison."""
from __future__ import annotations

from collections.abc import Iterable
import json
import os
from pathlib import Path
import subprocess


def checked_dao_env(
    project: Path, module: str, closure: Iterable[str], *, toolchain: str,
    lake: Path, timeout_s: int | None = None,
) -> dict[str, str]:
    """Keep a single project and its exact imports. Never build, mix trees or fetch."""
    modules = set(closure)
    if module not in modules:
        raise ValueError(f"Expected the closure to include {module}")
    build = project / ".lake" / "build"
    lib = build / "lib" / "lean"
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    env["ELAN_TOOLCHAIN"] = toolchain
    check = subprocess.run(
        [str(lake), "--offline", "--no-build", "--no-cache", "--rehash", "build", module],
        cwd=project, env=env, capture_output=True, text=True, timeout=timeout_s, check=False,
    )
    if check.returncode:
        raise ValueError(f"Lake requires a fresh build of {module}: {check.stdout}{check.stderr}")
    setup_path = (build / "ir" / Path(*module.split("."))).with_suffix(".setup.json")
    setup = json.loads(setup_path.read_text(encoding="utf-8"))
    expected = {}
    for name in sorted(modules):
        art = (lib / Path(*name.split("."))).with_suffix(".olean")
        if art.resolve() != art or not art.is_file():
            raise ValueError(f"Expected a local compiled module: {name}")
        # Lake rehashes the actual artifact above. Check the root too, since
        # it has no downstream import whose trace would notice drift.
        trace = json.loads(art.with_suffix(".trace").read_text(encoding="utf-8"))
        actual = art.with_suffix(".olean.hash").read_text(encoding="utf-8").strip()
        outputs = trace.get("outputs") if isinstance(trace, dict) else None
        if not actual or not isinstance(outputs, dict) or outputs.get("o") != [actual + ".olean"]:
            raise ValueError(f"Compiled output differs from Lake trace: {name}")
        if name != module:
            expected[name] = [str(art)]
    if not isinstance(setup, dict) or setup.get("name") != module or setup.get("importArts") != expected:
        raise ValueError(f"Compiled import paths differ from the current Dao closure: {module}")
    env["LEAN_PATH"] = str(lib)
    return env
