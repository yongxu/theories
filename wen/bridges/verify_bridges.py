#!/usr/bin/env python3
"""Verify the Wen <-> Dao bridges (standard library only; safe under python3 -B -O).

Steps:
  1. Wen freshness: when cargo is available (and --no-regen is not given), regenerate the native
     referee's Lean export and compare it byte for byte with wen/bridges/export/NativeCorpus.lean;
  2. Dao freshness: for every Dao module the bridges import or name (with its `import Dao.*`
     closure), the source in the formal directory compiled against must be byte-identical to this
     tree's formal/ source, and its .olean must not be older than its .lean;
  3. compile, in a temporary directory, the export to an .olean, then Common.lean and every bridge
     file against it and against the compiled Dao library of that formal directory (read-only,
     through Lean with `-DwarningAsError=true`; nothing is built and nothing is written inside
     formal/). Independent bridges compile concurrently (`--jobs N`) with persistent content-
     addressed caching under `~/.cache/theories-wen-bridges` (overridable via
     `$WEN_BRIDGES_CACHE_DIR`, `$XDG_CACHE_HOME/theories-wen-bridges`, or `--cache-dir`; disable
     with `--no-cache`);
  4. fail on any Lean error or warning, on any axiom printed by `#print axioms`, or when a bridge's
     guard (`WenBridges.Guard.run`) does not pass; check that each record's `exported_as` is the
     law's own cone by name (`WenCone.<law>.DaoliKernelV2Export.<law>`, a cone that ends with the
     law) and that the Wen source states the law with the recorded binder names;
  5. write wen/spec/bridges_ledger.json, or with --check compare it with what is committed.
     With `--only`, run only the selected bridge(s), print `[PARTIAL]`, and never overwrite the
     committed full ledger.

Usage:
  python3 -B -O wen/bridges/verify_bridges.py [--formal-dir DIR] [--no-regen] [--require-fresh]
                                              [--update-export] [--check] [--keep-tmp]
                                              [--jobs N] [--no-cache] [--cache-dir DIR]
                                              [--only NAME1,NAME2]
The formal directory defaults to $WEN_BRIDGES_FORMAL_DIR, else <repo>/formal when it has a built
Dao library, else the formal/ of the main checkout that owns this worktree.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
if str(REPO) not in sys.path:
    sys.path.insert(0, str(REPO))
from formal.scripts.lean_source import (  # noqa: E402
    dao_closure,
    dao_imports,
    import_lines,
    scrub_lean_comments_and_strings,
)

EXPORT = HERE / "export" / "NativeCorpus.lean"
LEDGER = REPO / "wen" / "spec" / "bridges_ledger.json"
SPINE_EXTRACT = REPO / "docs" / "design" / "formal-spine-review" / "extract" / "stable-laws.json"
# Common is compiled first; every other *.lean here is a bridge.
COMMON = "Common"
LAKE_SIDE_EFFECT = re.compile(r"\b(Building|Downloading|Fetching|Compiling|Cloning|Updating)\b")
LEAN_ERROR_OR_WARNING = re.compile(r"(^|:\d+:\d+: )(error|warning)", re.M)
CACHE_SCHEMA_VERSION = "wen-bridges-cache/v1"
LEAN_FLAGS = ("-DwarningAsError=true",)
_LEAN_ENV_CACHE: dict[tuple[str, str], tuple[str, str]] = {}
_LEAN_ENV_LOCK = threading.Lock()


class BridgeError(Exception):
    """Recoverable verification error raised inside helpers/workers and converted via fail()."""


def fail(msg):
    print("FAIL: " + msg, file=sys.stderr)
    sys.exit(1)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256(path):
    return sha256_bytes(Path(path).read_bytes())


def canonical_hash(payload) -> str:
    encoded = json.dumps(
        payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True
    ).encode("utf-8")
    return sha256_bytes(encoded)


def default_cache_dir() -> Path:
    env_dir = os.environ.get("WEN_BRIDGES_CACHE_DIR")
    if env_dir:
        return Path(env_dir).expanduser().resolve()
    xdg = os.environ.get("XDG_CACHE_HOME")
    if xdg:
        return (Path(xdg).expanduser() / "theories-wen-bridges").resolve()
    return (Path.home() / ".cache" / "theories-wen-bridges").resolve()


def default_jobs() -> int:
    return max(1, min(4, os.cpu_count() or 2))


def platform_tag() -> str:
    return f"{sys.platform}/{platform.machine()}"


def ensure_safe_cache_dir(cache_dir: Path, formal: Path) -> Path:
    resolved = cache_dir.expanduser().resolve()
    formal_res = formal.resolve()
    repo_formal_res = (REPO / "formal").resolve()
    for forbidden in (formal_res, repo_formal_res):
        if resolved == forbidden or forbidden in resolved.parents:
            raise BridgeError("cache directory must not be inside formal/: " + str(resolved))
    repo_res = REPO.resolve()
    if resolved == repo_res or repo_res in resolved.parents:
        raise BridgeError("cache directory must not be inside the repository: " + str(resolved))
    return resolved


def built(formal):
    return (formal / ".lake" / "build" / "lib" / "lean" / "Dao").is_dir()


def find_formal(arg):
    if arg:
        return Path(arg).resolve()
    env = os.environ.get("WEN_BRIDGES_FORMAL_DIR")
    if env:
        return Path(env).resolve()
    local = REPO / "formal"
    if built(local):
        return local
    try:
        common = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "rev-parse", "--path-format=absolute",
             "--git-common-dir"], cwd=REPO, capture_output=True, text=True, check=True).stdout.strip()
        main_formal = Path(common).parent / "formal"
        if built(main_formal):
            return main_formal
    except (OSError, subprocess.CalledProcessError):
        pass
    return local


def check_lake_packages(formal):
    """Every package of formal/lake-manifest.json must already be materialised, so that loading
    the workspace cannot clone or update anything inside formal/."""
    manifest = formal / "lake-manifest.json"
    if not manifest.exists():
        fail("no lake-manifest.json in " + str(formal))
    data = json.loads(manifest.read_text(encoding="utf-8"))
    pdir = formal / data.get("packagesDir", ".lake/packages")
    missing = [p["name"] for p in data.get("packages", []) if not (pdir / p["name"]).is_dir()]
    if missing:
        fail("packages missing under " + str(pdir) + ": " + ", ".join(missing)
             + " (lake would fetch them inside formal/; not running it)")


def check_outputs(formal, toolchain, roots):
    """Check the transitive build with Lake, without compiling or fetching anything."""
    targets = sorted(set(roots))
    if not targets:
        raise ValueError("no Dao import targets found")
    cmd = ["lake", "+" + toolchain, "--offline", "--no-build", "--no-cache", "--rehash", "build", *targets]
    if subprocess.run(cmd, cwd=formal, stdout=sys.stderr).returncode:
        raise ValueError("missing or stale Dao outputs. In formal/ run ./lakew build " + " ".join(targets))


def check_dao_fresh(formal, modules):
    """Sources compiled against = this tree's sources, and oleans not older than sources.
    Returns {relative source path: sha256}."""
    here = REPO / "formal"
    same_tree = here.resolve() == formal.resolve()
    out = {}
    for m in modules:
        rel = Path(*m.split(".")).with_suffix(".lean")
        src = formal / rel
        olean = formal / ".lake" / "build" / "lib" / "lean" / rel.with_suffix(".olean")
        if not same_tree:
            mine = here / rel
            if not mine.exists():
                fail("formal/" + str(rel) + " is missing in this tree")
            if mine.read_bytes() != src.read_bytes():
                fail("formal/" + str(rel) + " in this tree differs from " + str(src)
                     + ": the compiled Dao library is not this tree's. Pass --formal-dir to a "
                     "formal/ built from these sources.")
        if not olean.exists():
            fail("no compiled " + str(olean))
        trace = olean.with_suffix(".trace")
        fresh_mtime = olean.stat().st_mtime
        if trace.is_file():
            fresh_mtime = max(fresh_mtime, trace.stat().st_mtime)
        if fresh_mtime < src.stat().st_mtime:
            fail(str(olean) + " is older than its source: the Dao library is stale")
        out["formal/" + str(rel)] = sha256(src)
    return out


def wen_bridge_imports(source: str, prefix: str = "WenBridges.") -> list[str]:
    """Return imported modules under `prefix` in source order."""
    lines = import_lines(scrub_lean_comments_and_strings(source))
    return [name for names in lines.values() for name in names if name.startswith(prefix)]


def _memo_sha256(path: Path, memo: dict[Path, str] | None) -> str:
    if memo is None:
        return sha256(path)
    resolved = path.resolve()
    hit = memo.get(resolved)
    if hit is not None:
        return hit
    digest = sha256(resolved)
    memo[resolved] = digest
    return digest


def dao_dep_digests(formal: Path, modules, *, hash_memo: dict[Path, str] | None = None) -> list[dict]:
    """Hash both source (.lean) and compiled (.olean + optional sidecars) for each Dao module."""
    out = []
    for m in sorted(set(modules)):
        rel = Path(*m.split(".")).with_suffix(".lean")
        src = formal / rel
        olean = formal / ".lake" / "build" / "lib" / "lean" / rel.with_suffix(".olean")
        if not src.is_file():
            raise BridgeError("missing Dao source: " + str(src))
        if not olean.is_file():
            raise BridgeError("missing Dao .olean: " + str(olean))
        entry = {
            "module": m,
            "src_sha256": _memo_sha256(src, hash_memo),
            "olean_sha256": _memo_sha256(olean, hash_memo),
        }
        for sidecar in (".olean.private", ".olean.server"):
            sc_path = olean.with_name(olean.stem + sidecar)
            if sc_path.is_file():
                entry[sidecar.lstrip(".") + "_sha256"] = _memo_sha256(sc_path, hash_memo)
        out.append(entry)
    return out


def _atomic_write_bytes(dst: Path, data: bytes) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=str(dst.parent), prefix=".tmp-" + dst.name[:16] + "-")
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
        os.replace(tmp_path, dst)
    except BaseException:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise


def _atomic_copy_file(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=str(dst.parent), prefix=".tmp-" + dst.name[:16] + "-")
    tmp_path = Path(tmp_name)
    try:
        os.close(fd)
        shutil.copyfile(src, tmp_path)
        os.replace(tmp_path, dst)
    except BaseException:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise


def _valid_stdout_clean(out: str) -> bool:
    if LAKE_SIDE_EFFECT.search(out):
        return False
    if LEAN_ERROR_OR_WARNING.search(out):
        return False
    if re.search(r"^'([^']+)' depends on axioms: (.*)$", out, re.M):
        return False
    return True


def _is_safe_report_name(name: str) -> bool:
    return (
        isinstance(name, str)
        and bool(name)
        and name.endswith(".json")
        and Path(name).name == name
        and "/" not in name
        and "\\" not in name
    )


def load_olean_cache(
    cache_subdir: Path,
    key: str,
    expected_schema: str,
    expected_module: str,
    dst_olean: Path,
) -> tuple[str, str] | None:
    meta_path = cache_subdir / (key + ".meta.json")
    olean_path = cache_subdir / (key + ".olean")
    if not meta_path.is_file() or not olean_path.is_file():
        return None
    try:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        if not isinstance(meta, dict):
            raise ValueError("meta not dict")
        if (
            meta.get("schema") != expected_schema
            or meta.get("key") != key
            or meta.get("module") != expected_module
        ):
            raise ValueError("meta identity mismatch")
        stdout = meta.get("stdout")
        if not isinstance(stdout, str):
            raise ValueError("stdout not str")
        if meta.get("stdout_sha256") != sha256_bytes(stdout.encode("utf-8")):
            raise ValueError("stdout hash mismatch")
        if not _valid_stdout_clean(stdout):
            raise ValueError("cached stdout failed cleanliness check")
        olean_size = meta.get("olean_size")
        olean_sha = meta.get("olean_sha256")
        if (
            not isinstance(olean_size, int)
            or isinstance(olean_size, bool)
            or not isinstance(olean_sha, str)
        ):
            raise ValueError("invalid olean metadata")
        olean_bytes = olean_path.read_bytes()
        if len(olean_bytes) != olean_size:
            raise ValueError("olean size mismatch")
        actual_sha = sha256_bytes(olean_bytes)
        if actual_sha != olean_sha:
            raise ValueError("olean sha256 mismatch")
        dst_olean.parent.mkdir(parents=True, exist_ok=True)
        dst_olean.write_bytes(olean_bytes)
        return stdout, actual_sha
    except (OSError, ValueError, TypeError, json.JSONDecodeError) as exc:
        print(
            f"cache miss (corrupt entry ignored for {expected_module}: {exc})",
            file=sys.stderr,
        )
        return None


def store_olean_cache(
    cache_subdir: Path,
    key: str,
    schema: str,
    module: str,
    src_olean: Path,
    stdout: str,
) -> str:
    olean_sha = sha256(src_olean)
    olean_size = src_olean.stat().st_size
    meta = {
        "schema": schema,
        "key": key,
        "module": module,
        "olean_sha256": olean_sha,
        "olean_size": olean_size,
        "stdout": stdout,
        "stdout_sha256": sha256_bytes(stdout.encode("utf-8")),
    }
    try:
        _atomic_copy_file(src_olean, cache_subdir / (key + ".olean"))
        _atomic_write_bytes(
            cache_subdir / (key + ".meta.json"),
            (json.dumps(meta, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8"),
        )
    except OSError as exc:
        print(f"cache write warning ({module}): {exc}", file=sys.stderr)
    return olean_sha


def load_bridge_cache(
    cache_subdir: Path,
    key: str,
    expected_schema: str,
    expected_module: str,
    *,
    dst_olean: Path | None = None,
) -> dict | None:
    meta_path = cache_subdir / (key + ".meta.json")
    olean_path = cache_subdir / (key + ".olean")
    if not meta_path.is_file():
        return None
    if dst_olean is not None and not olean_path.is_file():
        return None
    try:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        if not isinstance(meta, dict):
            raise ValueError("meta not dict")
        if (
            meta.get("schema") != expected_schema
            or meta.get("key") != key
            or meta.get("module") != expected_module
        ):
            raise ValueError("meta identity mismatch")
        stdout = meta.get("stdout")
        if not isinstance(stdout, str):
            raise ValueError("stdout not str")
        if meta.get("stdout_sha256") != sha256_bytes(stdout.encode("utf-8")):
            raise ValueError("stdout hash mismatch")
        if not _valid_stdout_clean(stdout) or "guard passed" not in stdout:
            raise ValueError("cached stdout failed guard/cleanliness check")
        raw_reports = meta.get("reports")
        if not isinstance(raw_reports, list) or not raw_reports:
            raise ValueError("cached reports empty or invalid")
        parsed_reports = []
        seen_names = set()
        for item in raw_reports:
            if not isinstance(item, dict):
                raise ValueError("report item not dict")
            rname = item.get("name")
            rcontent = item.get("content")
            rsha = item.get("sha256")
            if not _is_safe_report_name(rname) or rname in seen_names:
                raise ValueError("invalid or duplicate report name")
            if not isinstance(rcontent, str) or not isinstance(rsha, str):
                raise ValueError("invalid report payload")
            if sha256_bytes(rcontent.encode("utf-8")) != rsha:
                raise ValueError("report sha256 mismatch")
            rec = json.loads(rcontent)
            if not isinstance(rec, dict):
                raise ValueError("report JSON not dict")
            seen_names.add(rname)
            parsed_reports.append((rname, rec))
        parsed_reports.sort(key=lambda pair: pair[0])

        actual_olean_sha = None
        if dst_olean is not None:
            olean_size = meta.get("olean_size")
            olean_sha = meta.get("olean_sha256")
            if (
                not isinstance(olean_size, int)
                or isinstance(olean_size, bool)
                or not isinstance(olean_sha, str)
            ):
                raise ValueError("invalid olean metadata")
            olean_bytes = olean_path.read_bytes()
            if len(olean_bytes) != olean_size:
                raise ValueError("olean size mismatch")
            actual_olean_sha = sha256_bytes(olean_bytes)
            if actual_olean_sha != olean_sha:
                raise ValueError("olean sha256 mismatch")
            dst_olean.parent.mkdir(parents=True, exist_ok=True)
            dst_olean.write_bytes(olean_bytes)
        return {
            "stdout": stdout,
            "reports": parsed_reports,
            "olean_sha256": actual_olean_sha,
        }
    except (OSError, ValueError, TypeError, json.JSONDecodeError) as exc:
        print(
            f"cache miss (corrupt entry ignored for {expected_module}: {exc})",
            file=sys.stderr,
        )
        return None


def store_bridge_cache(
    cache_subdir: Path,
    key: str,
    schema: str,
    module: str,
    stdout: str,
    report_items: list[tuple[str, str]],
    *,
    src_olean: Path | None = None,
) -> str | None:
    olean_sha = None
    olean_size = None
    if src_olean is not None:
        olean_sha = sha256(src_olean)
        olean_size = src_olean.stat().st_size
    encoded_reports = [
        {"name": name, "content": content, "sha256": sha256_bytes(content.encode("utf-8"))}
        for name, content in sorted(report_items, key=lambda pair: pair[0])
    ]
    meta = {
        "schema": schema,
        "key": key,
        "module": module,
        "stdout": stdout,
        "stdout_sha256": sha256_bytes(stdout.encode("utf-8")),
        "reports": encoded_reports,
    }
    if olean_sha is not None:
        meta["olean_sha256"] = olean_sha
        meta["olean_size"] = olean_size
    try:
        if src_olean is not None:
            _atomic_copy_file(src_olean, cache_subdir / (key + ".olean"))
        _atomic_write_bytes(
            cache_subdir / (key + ".meta.json"),
            (json.dumps(meta, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8"),
        )
    except OSError as exc:
        print(f"cache write warning ({module}): {exc}", file=sys.stderr)
    return olean_sha


def load_downstream_cache(
    cache_subdir: Path,
    key: str,
    expected_schema: str,
    expected_module: str,
) -> str | None:
    meta_path = cache_subdir / (key + ".meta.json")
    if not meta_path.is_file():
        return None
    try:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        if not isinstance(meta, dict):
            raise ValueError("meta not dict")
        if (
            meta.get("schema") != expected_schema
            or meta.get("key") != key
            or meta.get("module") != expected_module
        ):
            raise ValueError("meta identity mismatch")
        stdout = meta.get("stdout")
        if not isinstance(stdout, str):
            raise ValueError("stdout not str")
        if meta.get("stdout_sha256") != sha256_bytes(stdout.encode("utf-8")):
            raise ValueError("stdout hash mismatch")
        if not _valid_stdout_clean(stdout):
            raise ValueError("cached stdout failed cleanliness check")
        return stdout
    except (OSError, ValueError, TypeError, json.JSONDecodeError) as exc:
        print(
            f"cache miss (corrupt entry ignored for {expected_module}: {exc})",
            file=sys.stderr,
        )
        return None


def store_downstream_cache(
    cache_subdir: Path,
    key: str,
    schema: str,
    module: str,
    stdout: str,
) -> None:
    meta = {
        "schema": schema,
        "key": key,
        "module": module,
        "stdout": stdout,
        "stdout_sha256": sha256_bytes(stdout.encode("utf-8")),
    }
    try:
        _atomic_write_bytes(
            cache_subdir / (key + ".meta.json"),
            (json.dumps(meta, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8"),
        )
    except OSError as exc:
        print(f"cache write warning ({module}): {exc}", file=sys.stderr)


def select_bridges(
    all_bridges: list[str],
    bridge_dir: Path,
    only_args: list[str] | None,
) -> tuple[list[str], bool]:
    """Filter bridges by stem or Dao module name. Never returns an empty selection."""
    if not only_args:
        return list(all_bridges), False
    tokens: list[str] = []
    for raw in only_args:
        for part in raw.split(","):
            tok = part.strip()
            if tok:
                tokens.append(tok)
    if not tokens:
        raise BridgeError("--only requires at least one non-empty bridge stem or Dao module name")

    texts = {}
    scrubbed = {}
    imports_by_bridge = {}
    for b in all_bridges:
        txt = (bridge_dir / (b + ".lean")).read_text(encoding="utf-8")
        texts[b] = txt
        scrubbed[b] = scrub_lean_comments_and_strings(txt)
        imports_by_bridge[b] = set(dao_imports(txt))

    selected: set[str] = set()
    for tok in tokens:
        matched = []
        dao_pat = None
        if tok.startswith("Dao."):
            dao_pat = re.compile(
                r"(?<![A-Za-z0-9_.])" + re.escape(tok) + r"(?:\.|(?![A-Za-z0-9_]))"
            )
        for b in all_bridges:
            if tok == b or tok == b + ".lean":
                matched.append(b)
            elif tok in imports_by_bridge[b]:
                matched.append(b)
            elif dao_pat is not None and dao_pat.search(scrubbed[b]):
                matched.append(b)
        if not matched:
            raise BridgeError(
                f"--only selector {tok!r} matched no bridge (available stems: {', '.join(all_bridges)})"
            )
        selected.update(matched)
    return [b for b in all_bridges if b in selected], True


def bridge_layers(selected: list[str], bridge_deps: dict[str, list[str]]) -> list[list[str]]:
    """Group bridges into deterministic topological layers for safe parallel compilation."""
    selected_set = set(selected)
    remaining = {b: set(d for d in bridge_deps.get(b, ()) if d in selected_set and d != b) for b in selected}
    layers: list[list[str]] = []
    while remaining:
        ready = sorted(b for b, deps in remaining.items() if not deps)
        if not ready:
            raise BridgeError("cyclic inter-bridge imports: " + ", ".join(sorted(remaining)))
        layers.append(ready)
        ready_set = set(ready)
        for b in ready:
            del remaining[b]
        for deps in remaining.values():
            deps.difference_update(ready_set)
    return layers


def regenerate_export(out_path):
    env = dict(os.environ)
    env.setdefault("CARGO_BUILD_JOBS", "2")
    env["WEN_NATIVE_EXPORT_PATH"] = str(out_path)
    cmd = ["cargo", "test", "--manifest-path", str(REPO / "wen" / "Cargo.toml"),
           "-p", "daoli-wen-referee", "--test", "native_corpus_e2e"]
    print("regenerating the export: " + " ".join(cmd))
    r = subprocess.run(cmd, cwd=REPO, env=env, capture_output=True, text=True)
    if r.returncode != 0 or not out_path.exists():
        sys.stderr.write(r.stdout[-4000:] + r.stderr[-4000:])
        fail("could not regenerate the native export (cargo test native_corpus_e2e failed)")


def lean_env(formal, toolchain):
    """Resolve `lean` executable and base `LEAN_PATH` from Lake without building anything."""
    key = (str(Path(formal).resolve()), toolchain)
    with _LEAN_ENV_LOCK:
        cached = _LEAN_ENV_CACHE.get(key)
        if cached is not None:
            return cached
        try:
            r = subprocess.run(
                ["lake", "+" + toolchain, "env", "sh", "-c", "command -v lean && printf '%s' \"$LEAN_PATH\""],
                cwd=formal, capture_output=True, text=True,
            )
        except FileNotFoundError:
            fail("lake not found (install elan, or put lake on PATH)")
        combined = r.stdout + r.stderr
        if LAKE_SIDE_EFFECT.search(combined):
            sys.stderr.write(combined[-4000:])
            fail("lake started building or downloading in " + str(formal) + "; stopped")
        if r.returncode != 0 or "\n" not in r.stdout:
            sys.stderr.write(combined)
            fail("could not query lean environment from Lake")
        lean_bin, base_path = r.stdout.split("\n", 1)
        result = (lean_bin.strip(), base_path.strip())
        _LEAN_ENV_CACHE[key] = result
        return result


def _run_lean_process(
    formal,
    toolchain,
    root,
    module,
    report_dir,
    *,
    run_args=None,
    lean_bin=None,
    base_lean_path=None,
    num_threads=None,
):
    src = root / Path(*module.split(".")).with_suffix(".lean")
    olean = src.with_suffix(".olean")
    if lean_bin is None or base_lean_path is None:
        lean_bin, base_lean_path = lean_env(formal, toolchain)
    env = dict(os.environ)
    if num_threads is not None:
        env["LEAN_NUM_THREADS"] = str(num_threads)
    else:
        env["LEAN_NUM_THREADS"] = env.get("LEAN_NUM_THREADS", "1")
    parts = [str(root)]
    if base_lean_path:
        parts.append(base_lean_path)
    env["LEAN_PATH"] = os.pathsep.join(parts)
    env["WEN_BRIDGES_REPORT_DIR"] = str(report_dir)
    cmd = [lean_bin, *LEAN_FLAGS, "-R", str(root)]
    if run_args is None:
        cmd.extend(["-o", str(olean), str(src)])
    else:
        cmd.extend(["-j1", "--run", str(src), *map(str, run_args)])
    t0 = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=formal, env=env, capture_output=True, text=True)
    except FileNotFoundError as exc:
        raise BridgeError("lean not found at " + str(lean_bin)) from exc
    elapsed = time.monotonic() - t0
    out = r.stdout + r.stderr
    if LAKE_SIDE_EFFECT.search(out):
        raise BridgeError("lake started building or downloading in " + str(formal) + "; stopped\n" + out[-4000:])
    if r.returncode != 0 or LEAN_ERROR_OR_WARNING.search(out):
        raise BridgeError("Lean rejected " + module + "\n" + out[-8000:])
    return out, elapsed


def lean(
    formal,
    toolchain,
    root,
    module,
    report_dir,
    *,
    run_args=None,
    lean_bin=None,
    base_lean_path=None,
    num_threads=None,
    quiet=False,
):
    try:
        out, elapsed = _run_lean_process(
            formal,
            toolchain,
            root,
            module,
            report_dir,
            run_args=run_args,
            lean_bin=lean_bin,
            base_lean_path=base_lean_path,
            num_threads=num_threads,
        )
    except BridgeError as exc:
        msg = str(exc)
        if "\n" in msg:
            head, tail = msg.split("\n", 1)
            sys.stderr.write(tail + ("\n" if not tail.endswith("\n") else ""))
            fail(head)
        fail(msg)
    if not quiet:
        print("lean " + module + ": %.1f s" % elapsed, flush=True)
    return out


def check_axiom_lines(module, out):
    clean = re.findall(r"^'([^']+)' does not depend on any axioms$", out, re.M)
    dirty = re.findall(r"^'([^']+)' depends on axioms: (.*)$", out, re.M)
    if dirty:
        fail(module + ": " + "; ".join(n + " depends on " + a for n, a in dirty))
    return clean


CONE_NS = "WenCone"
INNER_NS = "DaoliKernelV2Export"


def export_cones(text):
    """{top-level export namespace: names of its theorems in order (inner namespace stripped)}."""
    out, ns = {}, None
    for line in text.splitlines():
        m = re.match(r"^namespace (\S+)$", line)
        if m and ns is None:
            ns = m.group(1)
            out.setdefault(ns, [])
            continue
        if ns is not None and line == "end " + ns:
            ns = None
            continue
        m = re.match(r"^theorem (\S+?)(?:\.\{[^}]*\})? :", line)
        if m and ns is not None:
            out[ns].append(m.group(1))
    return out


def check_exported_as(rec, export_text, *, cones=None):
    """The recorded export name is the law's own cone, by name: the referee puts the cone of the
    law `L` into `WenCone.L`, and that cone ends with `L` itself. Copies of `L` inside other laws'
    cones are named after those laws, so they cannot be mistaken for it."""
    law = rec["wen"]["name_en"]
    home = CONE_NS + "." + law
    expected = home + "." + INNER_NS + "." + law
    full = rec["wen"]["exported_as"]
    if cones is None:
        cones = export_cones(export_text)
    copies = sorted(ns for ns, thms in cones.items() if law in thms and ns != home)
    if home not in cones:
        fail(rec["id"] + ": the export has no cone " + home + " (the law's own cone)"
             + ("; the law occurs only inside " + ", ".join(copies) if copies else "")
             + ". Either the referee no longer exports it on its own (it is declared by an earlier"
             " cone) or its English name is not the Lean name the referee gave it")
    if not cones[home] or cones[home][-1] != law:
        fail(rec["id"] + ": " + home + " does not end with the theorem " + law)
    if full != expected:
        fail(rec["id"] + ": exported_as is " + full + ", the law's own cone is " + expected
             + "; update the bridge's namespace")


def wen_telescope_names(text, pair):
    """Top-level binder names of the law `pair` (`中文|english`) in a `.wenz` source: after the
    name come an optional universe list `[u v]`, the tag `(理)`, then the telescope `( [x : T] … )`.
    Only binders at the telescope's own depth count (`[b : B]` inside a `(全 ([b : B]) …)` type is
    not a binder of the law)."""
    i = text.index(pair) + len(pair)

    def skip_ws(i):
        while i < len(text) and text[i].isspace():
            i += 1
        return i

    def skip_group(i):
        depth = 0
        while i < len(text):
            c = text[i]
            if c in "([":
                depth += 1
            elif c in ")]":
                depth -= 1
                if depth == 0:
                    return i + 1
            i += 1
        return None

    i = skip_ws(i)
    if i < len(text) and text[i] == "[":
        i = skip_group(i)
        i = skip_ws(i)
    if i is None or i >= len(text) or text[i] != "(":
        return None
    i = skip_group(i)  # the tag, e.g. (理)
    if i is None:
        return None
    i = skip_ws(i)
    if i >= len(text) or text[i] != "(":
        return None
    end = skip_group(i)
    if end is None:
        return None
    names, depth, j = [], 0, i
    while j < end:
        c = text[j]
        if c in "([":
            depth += 1
            if c == "[" and depth == 2:
                m = re.match(r"\[(\S+) :", text[j:])
                if m:
                    names.append(m.group(1))
        elif c in ")]":
            depth -= 1
        j += 1
    return names


def check_wen_source(rec):
    """The Wen source states the law under the recorded name pair, with the recorded binder names
    (carriers and premises, in order)."""
    zh, en = rec["wen"]["name_zh"], rec["wen"]["name_en"]
    pair = zh + "|" + en
    for key in ("file", "wen_core_file"):
        path = REPO / rec["wen"][key]
        if not path.exists():
            fail(rec["id"] + ": " + rec["wen"][key] + " not found")
        if pair not in path.read_text(encoding="utf-8"):
            fail(rec["id"] + ": " + rec["wen"][key] + " does not contain " + pair)
    text = (REPO / rec["wen"]["file"]).read_text(encoding="utf-8")
    names = wen_telescope_names(text, pair)
    if names is None:
        fail(rec["id"] + ": cannot read the telescope of " + pair + " in " + rec["wen"]["file"])
    if rec["correspondence"]["grade"] == "c":
        side = [(e["index"], e["name"]) for e in rec["wen_entries"] if e["sort"] != "conclusion"]
    else:
        side = [(e["wen"]["index"], e["wen"]["name"]) for e in rec["entries"] if e["sort"] != "conclusion"]
    recorded = [n for _, n in sorted(side)]
    if names != recorded:
        fail(rec["id"] + ": Wen binder names in " + rec["wen"]["file"] + " are " + str(names)
             + ", the bridge records " + str(recorded))


LEGACY_SPINE_MODULE_MAP = (
    ("Dao.Core.Observation.", "Dao.Core.Kernel.Observation."),
    ("Dao.Core.Unfolding.", "Dao.Core.Kernel.Unfolding."),
    ("Dao.Core.Persistence.", "Dao.Core.Kernel.Fixpoint."),
    ("Dao.Core.Boundaries.", "Dao.Core.Kernel.Boundaries."),
    ("Dao.Core.Composition.", "Dao.Core.Structure.OrderAndCycles."),
    ("Dao.Core.Openness.", "Dao.Core.Kernel.Openness."),
    ("Dao.Core.ScaleUnit.", "Dao.Core.Structure.HorizonAtlas."),
    ("Dao.Core.CausalCompression.", "Dao.Core.Structure.CausalCompression."),
)


def _normalize_spine_name(name):
    for old_prefix, new_prefix in LEGACY_SPINE_MODULE_MAP:
        if name.startswith(old_prefix):
            return new_prefix + name[len(old_prefix):]
    return name


def spine_reading(dao_name, *, spine_data=None):
    if spine_data is None:
        if not SPINE_EXTRACT.exists():
            print("spine extract: " + str(SPINE_EXTRACT.relative_to(REPO)) + " not found; not compared")
            return None
        spine_data = json.loads(SPINE_EXTRACT.read_text(encoding="utf-8"))
    for law in spine_data.get("laws", []):
        if _normalize_spine_name(law.get("name", "")) == dao_name and law.get("kind") == "theorem":
            unused = [t["name"] for t in law["telescope"]
                      if t["sort"] == "premise" and t["status"] == "unused"]
            leaves = [(c["path"], sorted(c["premises_used"])) for c in law["conjuncts"]]
            return unused, leaves
    print("spine extract: no record for " + dao_name + "; not compared")
    return None


STABLE_LIST = HERE / "stable_list.json"
OUTCOMES = {"bridged", "native_counterpart", "walled", "wen_core_only", "no_counterpart"}


def check_stable_list(records, require_fresh=False):
    """Every theorem of the spine review's stable list (the theorems of the spine extract) has
    exactly one row in wen/bridges/stable_list.json; a `bridged` row names the verified records
    that bridge it (and every record whose Dao theorem has a row is named by that row); any other
    row gives its reason. A record whose Dao theorem is off the stable list needs no row (it is
    reported). Without the spine extract the rows are not compared with it: a failure under
    --require-fresh, a printed notice otherwise.
    Returns the rows as written into the ledger, with each bridge's grade and status."""
    if not STABLE_LIST.exists():
        fail("missing " + str(STABLE_LIST.relative_to(REPO)))
    rows = json.loads(STABLE_LIST.read_text(encoding="utf-8"))["theorems"]
    names = [r["dao"] for r in rows]
    if len(set(names)) != len(names):
        fail("stable_list.json: a Dao theorem has two rows")
    if SPINE_EXTRACT.exists():
        data = json.loads(SPINE_EXTRACT.read_text(encoding="utf-8"))
        extract = sorted(_normalize_spine_name(l["name"]) for l in data.get("laws", []) if l.get("kind") == "theorem")
        if sorted(names) != extract:
            fail("stable_list.json lists " + str(sorted(set(names) ^ set(extract)))
                 + " differently from " + str(SPINE_EXTRACT.relative_to(REPO)))
    elif require_fresh:
        fail("spine extract " + str(SPINE_EXTRACT.relative_to(REPO))
             + " not found: cannot check that stable_list.json covers the stable list")
    else:
        print("spine extract: " + str(SPINE_EXTRACT.relative_to(REPO))
              + " not found; stable_list.json not compared with it")
    by_id = {r["id"]: r for r in records}
    claimed = set()
    out = []
    for row in rows:
        if row["outcome"] not in OUTCOMES:
            fail("stable_list.json: " + row["dao"] + ": unknown outcome " + row["outcome"])
        row = dict(row)
        if row["outcome"] == "bridged":
            ids = row.get("bridges", [])
            if not ids:
                fail("stable_list.json: " + row["dao"] + " is bridged but names no bridge")
            row["bridge_status"] = []
            for i in ids:
                rec = by_id.get(i)
                if rec is None or rec["dao"]["name"] != row["dao"]:
                    fail("stable_list.json: " + row["dao"] + ": no verified bridge " + i + " of it")
                claimed.add(i)
                row["bridge_status"].append({
                    "id": i, "wen": rec["wen"]["name_zh"] + "|" + rec["wen"]["name_en"],
                    "grade": rec["correspondence"]["grade"],
                    "relation": rec["correspondence"]["relation"],
                    "status": rec["status"],
                    "usage_agree": rec["usage_cross_check"]["agree"]})
        else:
            if row.get("bridges"):
                fail("stable_list.json: " + row["dao"] + " is " + row["outcome"] + " but names bridges")
            if not row.get("reason"):
                fail("stable_list.json: " + row["dao"] + ": a row without a bridge needs a reason")
        out.append(row)
    listed = set(names)
    stray = sorted(i for i, r in by_id.items() if i not in claimed and r["dao"]["name"] in listed)
    if stray:
        fail("bridges of stable-list theorems not named by their row: " + ", ".join(stray))
    off = sorted(i for i, r in by_id.items() if r["dao"]["name"] not in listed)
    if off:
        print("bridges of Dao theorems off the stable list (no row needed): " + ", ".join(off))
    return out


def _compile_or_load_downstream(
    formal,
    toolchain,
    root,
    reports,
    src: Path,
    module: str,
    *,
    run_args=None,
    lean_bin=None,
    base_lean_path=None,
    cache_ctx=None,
):
    shutil.copyfile(src, root / "WenBridges" / src.name)
    if run_args is not None or cache_ctx is None:
        out = lean(
            formal,
            toolchain,
            root,
            module,
            reports,
            run_args=run_args,
            lean_bin=lean_bin,
            base_lean_path=base_lean_path,
        )
        return out

    src_text = src.read_text(encoding="utf-8")
    bridge_imps = wen_bridge_imports(src_text, "WenBridges.")
    bridge_deps = []
    for bmod in sorted(set(bridge_imps)):
        if bmod not in cache_ctx["bridge_artifacts"]:
            raise BridgeError(f"{module} imports uncompiled bridge {bmod}")
        bridge_deps.append({"module": bmod, **cache_ctx["bridge_artifacts"][bmod]})
    dao_mods = dao_closure(formal, dao_imports(src_text))
    key = canonical_hash({
        "schema": CACHE_SCHEMA_VERSION + ":classic:downstream",
        "platform": platform_tag(),
        "toolchain": toolchain,
        "lean_flags": list(LEAN_FLAGS),
        "lake_manifest_sha256": cache_ctx["lake_manifest_sha256"],
        "module": module,
        "source_sha256": sha256(src),
        "bridge_deps": bridge_deps,
        "dao_deps": dao_dep_digests(formal, dao_mods, hash_memo=cache_ctx["hash_memo"]),
    })
    cache_subdir = cache_ctx["cache_dir"] / "classic" / "v1" / "downstream"
    schema = CACHE_SCHEMA_VERSION + ":classic:downstream"
    cached = load_downstream_cache(cache_subdir, key, schema, module)
    if cached is not None:
        print("lean " + module + ": 0.0 s (cached)", flush=True)
        return cached
    out = lean(
        formal,
        toolchain,
        root,
        module,
        reports,
        lean_bin=lean_bin,
        base_lean_path=base_lean_path,
        num_threads=1,
    )
    store_downstream_cache(cache_subdir, key, schema, module, out)
    return out


def check_repair_example(
    formal,
    toolchain,
    root,
    reports,
    *,
    lean_bin=None,
    base_lean_path=None,
    cache_ctx=None,
):
    """Use the compiled bridge downstream, outside the bridge ledger."""
    src = REPO / "wen" / "proofs" / "RepairFromWen.lean"
    roots = dao_imports(src.read_text(encoding="utf-8"))
    check_dao_fresh(formal, dao_closure(formal, roots))
    out = _compile_or_load_downstream(
        formal,
        toolchain,
        root,
        reports,
        src,
        "WenBridges.RepairFromWen",
        lean_bin=lean_bin,
        base_lean_path=base_lean_path,
        cache_ctx=cache_ctx,
    )
    checked = check_axiom_lines(src.stem, out)
    required = ["WenBridges.RepairFromWen." + name
                for name in ("oneWord", "withRepairIff", "oneBit", "permissionIff")]
    if sorted(checked) != sorted(required):
        fail(f"{src.stem}: expected axiom reports for {required}, got {checked}")


def check_reading_example(
    formal,
    toolchain,
    root,
    reports,
    *,
    run_args=None,
    lean_bin=None,
    base_lean_path=None,
    cache_ctx=None,
):
    """Check the same downstream proof in the bridge gate and in the reader's replay."""
    src = REPO / "wen" / "proofs" / "ReadingFromWen.lean"
    # The standalone replay has already checked the whole import closure with Lake --rehash.
    if run_args is None:
        roots = dao_imports(src.read_text(encoding="utf-8"))
        check_dao_fresh(formal, dao_closure(formal, roots))
    module = "WenBridges.ReadingFromWen"
    out = _compile_or_load_downstream(
        formal,
        toolchain,
        root,
        reports,
        src,
        module,
        run_args=run_args,
        lean_bin=lean_bin,
        base_lean_path=base_lean_path,
        cache_ctx=cache_ctx,
    )
    if "reading guard passed" not in out:
        fail(f"{src.stem}: the guard did not report")
    required = [module + ".blocked", module + ".certified"]
    if sorted(check_axiom_lines(module, out)) != required:
        fail(f"{src.stem}: expected axiom reports for {required}")


def check_shengsheng_example(
    formal,
    toolchain,
    root,
    reports,
    *,
    lean_bin=None,
    base_lean_path=None,
    cache_ctx=None,
):
    """Use the compiled bridges downstream on ShengshengBoundary, outside the bridge ledger."""
    src = REPO / "wen" / "proofs" / "ShengshengFromWen.lean"
    roots = dao_imports(src.read_text(encoding="utf-8"))
    check_dao_fresh(formal, dao_closure(formal, roots))
    out = _compile_or_load_downstream(
        formal,
        toolchain,
        root,
        reports,
        src,
        "WenBridges.ShengshengFromWen",
        lean_bin=lean_bin,
        base_lean_path=base_lean_path,
        cache_ctx=cache_ctx,
    )
    if "shengsheng guard passed" not in out:
        fail(f"{src.stem}: the guard did not report")
    checked = check_axiom_lines(src.stem, out)
    required = ["WenBridges.ShengshengFromWen." + name
                for name in ("persistentCompatUnfoldFoldFromWen",
                             "guardZeroDissentWallFromWen",
                             "landedCatchCoarseSplitFromWen",
                             "crossedFloorNonTotalizableFromWen",
                             "crossedRightsCompatNonTotalizableFromWen")]
    if sorted(checked) != sorted(required):
        fail(f"{src.stem}: expected axiom reports for {required}, got {checked}")


def check_partial_ledger(ledger_path: Path, records: list[dict], export_sha: str, toolchain: str) -> None:
    """Under --only --check, compare only the selected records against the committed ledger."""
    if not ledger_path.exists():
        raise BridgeError(str(ledger_path.relative_to(REPO)) + " does not exist")
    committed = json.loads(ledger_path.read_text(encoding="utf-8"))
    if committed.get("export", {}).get("sha256") != export_sha:
        raise BridgeError("committed ledger export sha256 differs from current export")
    if committed.get("dao_toolchain") != toolchain:
        raise BridgeError("committed ledger dao_toolchain differs from current toolchain")
    by_id = {r["id"]: r for r in committed.get("bridges", [])}
    for rec in records:
        rid = rec["id"]
        if rid not in by_id:
            raise BridgeError("selected bridge record " + rid + " is missing from committed ledger")
        if json.dumps(by_id[rid], sort_keys=True) != json.dumps(rec, sort_keys=True):
            raise BridgeError("selected bridge record " + rid + " differs from committed ledger")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--formal-dir")
    ap.add_argument("--no-regen", action="store_true", help="skip the cargo freshness check")
    ap.add_argument("--require-fresh", action="store_true",
                    help="fail when the export's freshness cannot be checked (for gates)")
    ap.add_argument("--update-export", action="store_true",
                    help="copy a regenerated export over the committed one instead of failing")
    ap.add_argument("--check", action="store_true", help="compare the ledger instead of writing it")
    ap.add_argument("--keep-tmp", action="store_true")
    ap.add_argument("--jobs", type=int, default=default_jobs(),
                    help="parallel Lean worker count for independent bridges (default: min(4, cpu_count))")
    ap.add_argument("--no-cache", action="store_true",
                    help="disable persistent content-addressed cache and force full re-elaboration")
    ap.add_argument("--cache-dir",
                    help="override cache directory (default: $WEN_BRIDGES_CACHE_DIR or ~/.cache/theories-wen-bridges)")
    ap.add_argument("--only", action="append",
                    help="verify only selected bridge stem(s) or Dao module name(s), comma-separated; "
                         "marks run [PARTIAL] and never overwrites the full ledger")
    args = ap.parse_args()

    if args.jobs < 1:
        fail("--jobs must be >= 1")
    if not EXPORT.exists():
        fail("missing " + str(EXPORT.relative_to(REPO)))
    formal = find_formal(args.formal_dir)
    if not built(formal):
        fail("no compiled Dao library under " + str(formal) + "/.lake/build (pass --formal-dir)")
    toolchain = (formal / "lean-toolchain").read_text(encoding="utf-8").strip()
    print("compiling against: " + str(formal) + " (" + toolchain + ")"
          + ("" if formal.resolve() == (REPO / "formal").resolve()
             else "; sources compared with " + str(REPO / "formal")))
    check_lake_packages(formal)

    cache_dir = None
    if not args.no_cache:
        raw_cache = Path(args.cache_dir) if args.cache_dir else default_cache_dir()
        cache_dir = ensure_safe_cache_dir(raw_cache, formal)

    all_bridges = sorted(p.stem for p in HERE.glob("*.lean") if p.stem != COMMON)
    bridges, partial = select_bridges(all_bridges, HERE, args.only)
    if partial:
        print(
            f"[PARTIAL] --only selected {len(bridges)}/{len(all_bridges)} bridge(s): "
            + ", ".join(bridges)
        )

    # Expand transitive inter-bridge imports if any selected bridge ever imports another bridge.
    bridge_texts = {name: (HERE / (name + ".lean")).read_text(encoding="utf-8") for name in all_bridges}
    all_bridge_set = set(all_bridges)
    bridge_internal_deps: dict[str, list[str]] = {}
    for name in all_bridges:
        deps = []
        for imp in wen_bridge_imports(bridge_texts[name], "WenBridges."):
            stem = imp[len("WenBridges."):]
            if stem in all_bridge_set and stem != name:
                deps.append(stem)
        bridge_internal_deps[name] = sorted(set(deps))

    if partial:
        expanded = set(bridges)
        stack = list(bridges)
        while stack:
            cur = stack.pop()
            for dep in bridge_internal_deps[cur]:
                if dep not in expanded:
                    expanded.add(dep)
                    stack.append(dep)
        bridges = [b for b in all_bridges if b in expanded]

    common_text = (HERE / (COMMON + ".lean")).read_text(encoding="utf-8")
    roots = set(dao_imports(common_text))
    for name in bridges:
        roots.update(dao_imports(bridge_texts[name]))

    downstream_specs = (
        ("RepairFromWen", check_repair_example),
        ("ReadingFromWen", check_reading_example),
        ("ShengshengFromWen", check_shengsheng_example),
    )
    selected_set = set(bridges)
    active_downstream = []
    for example, fn in downstream_specs:
        src = REPO / "wen" / "proofs" / (example + ".lean")
        src_text = src.read_text(encoding="utf-8")
        req_bridges = {
            imp[len("WenBridges."):]
            for imp in wen_bridge_imports(src_text, "WenBridges.")
            if imp[len("WenBridges."):] in all_bridge_set
        }
        if not partial or req_bridges.issubset(selected_set):
            active_downstream.append((example, fn, src, src_text))

    tmp = Path(tempfile.mkdtemp(prefix="wen-bridges-"))
    try:
        # 1. Wen freshness
        fresh = False
        freshness = "NOT checked (cargo not found)"
        if args.no_regen:
            freshness = "NOT checked (--no-regen)"
        elif shutil.which("cargo"):
            regen = tmp / "regen.lean"
            regenerate_export(regen)
            if regen.read_bytes() != EXPORT.read_bytes():
                if args.update_export:
                    shutil.copyfile(regen, EXPORT)
                    print("export updated from the referee")
                else:
                    fail("wen/bridges/export/NativeCorpus.lean is stale: the referee's export differs "
                         "byte for byte. Rerun with --update-export, then re-check every bridge.")
            fresh = True
            freshness = "checked (byte-identical to the referee's export)"
        print("export freshness: " + freshness)
        if args.require_fresh and not fresh:
            fail("--require-fresh: the export's freshness was not checked")
        export_text = EXPORT.read_text(encoding="utf-8")
        export_sha = sha256_bytes(export_text.encode("utf-8"))
        cones = export_cones(export_text)
        export_dao_imports = dao_imports(export_text)
        roots.update(export_dao_imports)

        # 2. Dao freshness (modules imported by the bridges; the records' files are added below)
        dao_sources = check_dao_fresh(formal, dao_closure(formal, roots))
        checked_roots = set(roots)
        for _, _, _, src_text in active_downstream:
            checked_roots.update(dao_imports(src_text))
        try:
            check_outputs(formal, toolchain, checked_roots)
        except ValueError as exc:
            fail(str(exc))
        print("Dao sources: " + str(len(dao_sources)) + " module(s) match this tree and are compiled")

        # Precompute Dao source + .olean hashes once on the main thread (read-only across workers).
        hash_memo: dict[Path, str] = {}
        full_dao_closure = dao_closure(formal, checked_roots)
        dao_dep_digests(formal, full_dao_closure, hash_memo=hash_memo)
        lake_manifest_sha = sha256(formal / "lake-manifest.json")

        # 3. compile
        root = tmp / "root"
        pkg = root / "WenBridges"
        (pkg / "Export").mkdir(parents=True)
        shutil.copyfile(EXPORT, pkg / "Export" / "NativeCorpus.lean")
        for name in [COMMON] + bridges:
            shutil.copyfile(HERE / (name + ".lean"), pkg / (name + ".lean"))
        reports = tmp / "reports"
        reports.mkdir()
        def get_lean_env():
            return lean_env(formal, toolchain)

        # 3a. Export
        export_mod = "WenBridges.Export.NativeCorpus"
        export_olean = pkg / "Export" / "NativeCorpus.olean"
        export_schema = CACHE_SCHEMA_VERSION + ":classic:export"
        export_key = canonical_hash({
            "schema": export_schema,
            "platform": platform_tag(),
            "toolchain": toolchain,
            "lean_flags": list(LEAN_FLAGS),
            "lake_manifest_sha256": lake_manifest_sha,
            "module": export_mod,
            "source_sha256": export_sha,
            "dao_deps": dao_dep_digests(
                formal, dao_closure(formal, export_dao_imports), hash_memo=hash_memo
            ),
        })
        export_hit = None
        if cache_dir is not None:
            export_hit = load_olean_cache(
                cache_dir / "classic" / "v1" / "export",
                export_key,
                export_schema,
                export_mod,
                export_olean,
            )
        if export_hit is not None:
            _, export_olean_sha = export_hit
            print("lean " + export_mod + ": 0.0 s (cached)", flush=True)
            print("compiled the export (cache hit)")
        else:
            lb, blp = get_lean_env()
            export_out = lean(
                formal, toolchain, root, export_mod, reports,
                lean_bin=lb, base_lean_path=blp, num_threads=1,
            )
            if cache_dir is not None:
                export_olean_sha = store_olean_cache(
                    cache_dir / "classic" / "v1" / "export",
                    export_key,
                    export_schema,
                    export_mod,
                    export_olean,
                    export_out,
                )
            else:
                export_olean_sha = sha256(export_olean)
            print("compiled the export")

        # 3b. Common
        common_mod = "WenBridges." + COMMON
        common_olean = pkg / (COMMON + ".olean")
        common_schema = CACHE_SCHEMA_VERSION + ":classic:common"
        common_dao_mods = dao_closure(formal, dao_imports(common_text))
        common_key = canonical_hash({
            "schema": common_schema,
            "platform": platform_tag(),
            "toolchain": toolchain,
            "lean_flags": list(LEAN_FLAGS),
            "lake_manifest_sha256": lake_manifest_sha,
            "module": common_mod,
            "source_sha256": sha256_bytes(common_text.encode("utf-8")),
            "export_key": export_key,
            "export_olean_sha256": export_olean_sha,
            "dao_deps": dao_dep_digests(formal, common_dao_mods, hash_memo=hash_memo),
        })
        common_hit = None
        if cache_dir is not None:
            common_hit = load_olean_cache(
                cache_dir / "classic" / "v1" / "common",
                common_key,
                common_schema,
                common_mod,
                common_olean,
            )
        if common_hit is not None:
            _, common_olean_sha = common_hit
            print("lean " + common_mod + ": 0.0 s (cached)", flush=True)
            print("compiled Common (cache hit)")
        else:
            lb, blp = get_lean_env()
            common_out = lean(
                formal, toolchain, root, common_mod, reports,
                lean_bin=lb, base_lean_path=blp, num_threads=1,
            )
            if cache_dir is not None:
                common_olean_sha = store_olean_cache(
                    cache_dir / "classic" / "v1" / "common",
                    common_key,
                    common_schema,
                    common_mod,
                    common_olean,
                    common_out,
                )
            else:
                common_olean_sha = sha256(common_olean)
            print("compiled Common")

        # 3c. Bridges (parallel by topological layer, isolated per-bridge report_dir)
        bridge_schema = CACHE_SCHEMA_VERSION + ":classic:bridge"
        bridge_cache_subdir = (cache_dir / "classic" / "v1" / "bridges") if cache_dir is not None else None
        bridge_artifacts: dict[str, dict] = {}
        bridge_results: dict[str, dict] = {}

        def _verify_one_bridge(name: str, dep_artifacts: list[dict]) -> dict:
            module = "WenBridges." + name
            bridge_olean = pkg / (name + ".olean")
            bridge_dao_mods = dao_closure(formal, dao_imports(bridge_texts[name]))
            b_key = canonical_hash({
                "schema": bridge_schema,
                "platform": platform_tag(),
                "toolchain": toolchain,
                "lean_flags": list(LEAN_FLAGS),
                "lake_manifest_sha256": lake_manifest_sha,
                "module": module,
                "source_sha256": sha256_bytes(bridge_texts[name].encode("utf-8")),
                "export_key": export_key,
                "export_olean_sha256": export_olean_sha,
                "common_key": common_key,
                "common_olean_sha256": common_olean_sha,
                "bridge_deps": dep_artifacts,
                "dao_deps": dao_dep_digests(formal, bridge_dao_mods, hash_memo=hash_memo),
            })
            if bridge_cache_subdir is not None:
                hit = load_bridge_cache(
                    bridge_cache_subdir,
                    b_key,
                    bridge_schema,
                    module,
                    dst_olean=bridge_olean,
                )
                if hit is not None:
                    return {
                        "name": name,
                        "module": module,
                        "key": b_key,
                        "cached": True,
                        "elapsed": 0.0,
                        "stdout": hit["stdout"],
                        "reports": hit["reports"],
                        "olean_sha256": hit["olean_sha256"],
                    }

            bridge_report_dir = reports / name
            bridge_report_dir.mkdir(parents=True, exist_ok=True)
            lb, blp = get_lean_env()
            out, elapsed = _run_lean_process(
                formal,
                toolchain,
                root,
                module,
                bridge_report_dir,
                lean_bin=lb,
                base_lean_path=blp,
                num_threads=1,
            )
            if "guard passed" not in out:
                raise BridgeError(name + ": the guard did not report")
            dirty = re.findall(r"^'([^']+)' depends on axioms: (.*)$", out, re.M)
            if dirty:
                raise BridgeError(name + ": " + "; ".join(n + " depends on " + a for n, a in dirty))
            reps = sorted(bridge_report_dir.glob("*.json"))
            if not reps:
                raise BridgeError(name + ": no report written")
            report_raw: list[tuple[str, str]] = []
            parsed_reports: list[tuple[str, dict]] = []
            for rp in reps:
                raw_text = rp.read_text(encoding="utf-8")
                rec = json.loads(raw_text)
                rp.unlink()
                report_raw.append((rp.name, raw_text))
                parsed_reports.append((rp.name, rec))
            if bridge_cache_subdir is not None:
                olean_sha = store_bridge_cache(
                    bridge_cache_subdir,
                    b_key,
                    bridge_schema,
                    module,
                    out,
                    report_raw,
                    src_olean=bridge_olean,
                )
            else:
                olean_sha = sha256(bridge_olean)
            return {
                "name": name,
                "module": module,
                "key": b_key,
                "cached": False,
                "elapsed": elapsed,
                "stdout": out,
                "reports": parsed_reports,
                "olean_sha256": olean_sha,
            }

        layers = bridge_layers(bridges, bridge_internal_deps)
        for layer in layers:
            dep_map = {
                name: [
                    {"module": "WenBridges." + d, **bridge_artifacts["WenBridges." + d]}
                    for d in bridge_internal_deps[name]
                ]
                for name in layer
            }
            if args.jobs == 1 or len(layer) == 1:
                layer_res = [_verify_one_bridge(name, dep_map[name]) for name in layer]
            else:
                workers = min(args.jobs, len(layer))
                with ThreadPoolExecutor(max_workers=workers) as pool:
                    futs = {name: pool.submit(_verify_one_bridge, name, dep_map[name]) for name in layer}
                    layer_res = [futs[name].result() for name in layer]
            for res in layer_res:
                bridge_results[res["name"]] = res
                bridge_artifacts[res["module"]] = {
                    "key": res["key"],
                    "olean_sha256": res["olean_sha256"],
                }

        # 4. Deterministic Python-side integrity checks on every bridge (both cache hits & misses)
        spine_data = None
        if SPINE_EXTRACT.exists():
            spine_data = json.loads(SPINE_EXTRACT.read_text(encoding="utf-8"))
        else:
            print("spine extract: " + str(SPINE_EXTRACT.relative_to(REPO)) + " not found; not compared")

        records = []
        cache_hits = 0
        for name in bridges:
            res = bridge_results[name]
            if res["cached"]:
                cache_hits += 1
                print("lean " + res["module"] + ": 0.0 s (cached)", flush=True)
            else:
                print("lean " + res["module"] + ": %.1f s" % res["elapsed"], flush=True)
            out = res["stdout"]
            clean = check_axiom_lines(name, out)
            if "guard passed" not in out:
                fail(name + ": the guard did not report")
            if not res["reports"]:
                fail(name + ": no report written")
            for _, rec in res["reports"]:
                rec = dict(rec)
                rec["source"] = "wen/bridges/" + name + ".lean"
                rec["print_axioms_clean"] = len(clean)
                check_exported_as(rec, export_text, cones=cones)
                check_wen_source(rec)
                dao_file = rec["dao"]["file"]
                if not dao_file.startswith("formal/"):
                    fail(rec["id"] + ": dao.file must be a path under formal/")
                dao_mod = dao_file[len("formal/"):-len(".lean")].replace("/", ".")
                dao_sources.update(check_dao_fresh(formal, dao_closure(formal, [dao_mod])))
                rec["dao"]["source_sha256"] = dao_sources[dao_file]
                rec["export_sha256"] = export_sha
                # the Dao-side reading must also match the spine line's extract (same proof, two
                # readers: a mismatch is a bug in one of them, so it fails)
                spine = spine_reading(rec["dao"]["name"], spine_data=spine_data) if spine_data is not None else None
                ucc = rec["usage_cross_check"]
                if spine is None:
                    ucc["spine_extract_agrees"] = None
                else:
                    s_unused, s_leaves = spine
                    mine = [(l["dao_path"], sorted(l["dao_premises_used"]))
                            for l in ucc["leaves"] if l["dao_path"] is not None]
                    ucc["spine_extract_agrees"] = (sorted(s_unused) == sorted(ucc["dao_unused_premises"])
                                                   and s_leaves == mine)
                    if not ucc["spine_extract_agrees"]:
                        fail(name + ": the Dao reading differs from " + str(SPINE_EXTRACT.relative_to(REPO)))
                if rec["correspondence"]["grade"] == "c":
                    rec["status"] = ("verified (grade c, " + rec["correspondence"]["relation"]
                                     + "; one transport, Wen from Dao)")
                else:
                    rec["status"] = "verified" if ucc["agree"] else "verified; usage differs"
                records.append(rec)
                print("bridge " + name + ": " + rec["status"] + " (" + str(len(clean))
                      + " #print axioms lines clean)")

        if cache_dir is not None:
            print(f"bridge cache: {cache_hits}/{len(bridges)} hit(s) (dir: {cache_dir})")

        cache_ctx = None
        if cache_dir is not None:
            cache_ctx = {
                "cache_dir": cache_dir,
                "lake_manifest_sha256": lake_manifest_sha,
                "bridge_artifacts": bridge_artifacts,
                "hash_memo": hash_memo,
            }

        if partial:
            print("[PARTIAL] stable_list check skipped under --only")
            for example, fn, _, _ in active_downstream:
                ex_reports = reports / ("downstream_" + example)
                ex_reports.mkdir(parents=True, exist_ok=True)
                fn(
                    formal, toolchain, root, ex_reports,
                    cache_ctx=cache_ctx,
                )
            if args.check:
                check_partial_ledger(LEDGER, records, export_sha, toolchain)
                print(
                    f"[PARTIAL] ledger: {len(records)} selected record(s) match committed ledger "
                    "(full ledger not checked)"
                )
            else:
                print(
                    "[PARTIAL] full ledger write disabled under --only "
                    "(run without --only to update " + str(LEDGER.relative_to(REPO)) + ")"
                )
            tail = "" if fresh else ", export freshness " + freshness
            print(
                f"[PARTIAL] OK: {len(records)} bridge(s) verified "
                f"(filtered {len(bridges)}/{len(all_bridges)}; full suite not run)" + tail
            )
            return

        stable = check_stable_list(records, args.require_fresh)
        for example, fn, _, _ in active_downstream:
            ex_reports = reports / ("downstream_" + example)
            ex_reports.mkdir(parents=True, exist_ok=True)
            fn(
                formal, toolchain, root, ex_reports,
                cache_ctx=cache_ctx,
            )

        ledger = {
            "schema": "wen-bridges-ledger/v3",
            "note": "written by wen/bridges/verify_bridges.py; see wen/bridges/README.md",
            "export": {
                "path": "wen/bridges/export/NativeCorpus.lean",
                "sha256": export_sha,
                "regenerate": "WEN_NATIVE_EXPORT_PATH=<abs path> cargo test --manifest-path wen/Cargo.toml "
                              "-p daoli-wen-referee --test native_corpus_e2e",
            },
            "dao_sources_sha256": dict(sorted(dao_sources.items())),
            "dao_toolchain": toolchain,
            "bridges": records,
            "stable_list": stable,
        }
        text = json.dumps(ledger, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
        if args.check:
            if not LEDGER.exists() or LEDGER.read_text(encoding="utf-8") != text:
                fail("wen/spec/bridges_ledger.json is out of date; rerun without --check")
            print("ledger: up to date")
        else:
            LEDGER.write_text(text, encoding="utf-8")
            print("ledger: wrote " + str(LEDGER.relative_to(REPO)))
        tail = "" if fresh else ", export freshness " + freshness
        print("OK: " + str(len(records)) + " bridge(s) verified" + tail)
    finally:
        if args.keep_tmp:
            print("kept " + str(tmp))
        else:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    try:
        main()
    except (BridgeError, ValueError) as exc:
        msg = str(exc)
        if "\n" in msg:
            head, tail = msg.split("\n", 1)
            sys.stderr.write(tail + ("\n" if not tail.endswith("\n") else ""))
            fail(head)
        fail(msg)
