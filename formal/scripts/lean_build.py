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
    project = project.resolve()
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
    expected = {}
    root_trace = None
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
        if name == module:
            root_trace = trace
        else:
            expected[name] = [str(art)]
    setup_path = (build / "ir" / Path(*module.split("."))).with_suffix(".setup.json")
    if setup_path.is_file():
        setup = json.loads(setup_path.read_text(encoding="utf-8"))
        if not isinstance(setup, dict) or setup.get("name") != module or setup.get("importArts") != expected:
            raise ValueError(f"Compiled import paths differ from the current Dao closure: {module}")
    else:
        # Modules restored from Lake's artifact cache (restoreAllArtifacts = true) skip
        # compileLeanModule and write a synthetic fetch trace without a .setup.json file.
        # Query Lake offline with --no-build --no-cache to verify the exact transitive import
        # closure and local .olean artifact paths.
        if not isinstance(root_trace, dict) or root_trace.get("synthetic") is not True:
            raise ValueError(f"Missing setup metadata for locally compiled module: {module}")
        dep_names = sorted(expected)
        query_targets = [f"{module}:setup", f"{module}:transImports", *(f"{dep}:olean" for dep in dep_names)]
        q = subprocess.run(
            [str(lake), "--offline", "--no-build", "--no-cache", "--json", "query", *query_targets],
            cwd=project, env=env, capture_output=True, text=True, timeout=timeout_s, check=False,
        )
        if q.returncode:
            raise ValueError(f"Lake failed to query setup metadata for {module}: {q.stdout}{q.stderr}")
        lines = [line for line in q.stdout.splitlines() if line.strip()]
        if len(lines) != len(query_targets):
            raise ValueError(f"Unexpected Lake query output for {module}: {q.stdout!r}")
        setup = json.loads(lines[0])
        trans_imports = json.loads(lines[1])
        dep_oleans = [json.loads(line) for line in lines[2:]]
        direct_arts = setup.get("importArts") if isinstance(setup, dict) else None
        if (
            not isinstance(setup, dict)
            or setup.get("name") != module
            or not isinstance(direct_arts, dict)
            or not isinstance(trans_imports, list)
            or len(trans_imports) != len(expected)
            or set(trans_imports) != set(expected)
            or any(k not in expected or v != expected[k] for k, v in direct_arts.items())
            or any([olean] != expected[dep] for dep, olean in zip(dep_names, dep_oleans))
        ):
            raise ValueError(f"Compiled import paths differ from the current Dao closure: {module}")
    env["LEAN_PATH"] = str(lib)
    return env
