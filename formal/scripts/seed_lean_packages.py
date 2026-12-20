"""Seed a fresh linked checkout from the primary checkout using APFS clones."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib


def git(directory, *args):
    return subprocess.check_output(
        ["git", "--no-optional-locks", "-c", "core.fsmonitor=false", *args],
        cwd=directory, text=True,
    ).strip()


def check_packages(directory, pins):
    if not pins or {p.name for p in directory.iterdir()} != set(pins):
        raise ValueError("incomplete or unexpected package set")
    for name, rev in pins.items():
        pkg = directory / name
        meta = pkg / ".git"
        if (pkg.is_symlink() or meta.is_symlink() or not meta.is_dir()
                or (pkg / ".lake").is_symlink()
                or (pkg / ".lake/build").is_symlink()
                or (meta / "objects/info/alternates").exists()
                or (meta / "worktrees").exists() or any(meta.glob("*.lock"))
                or git(pkg, "rev-parse", "HEAD") != rev
                or git(pkg, "status", "--porcelain", "-unormal")):
            raise ValueError(f"{name} is not a clean standalone checkout at {rev}")


def darwin_call(fn, source, target, flags):
    if fn(os.fsencode(source), os.fsencode(target), flags):
        code = ctypes.get_errno()
        raise OSError(code, os.strerror(code), str(target))


def seed(source, dest):
    lake = dest / ".lake"
    target = lake / "packages"
    if source == dest or lake.is_symlink() or os.path.lexists(target):
        return False
    packages = source / ".lake/packages"
    if not packages.is_dir() or packages.is_symlink() or (source / ".lake").is_symlink():
        return False
    for name in ("lean-toolchain", "lake-manifest.json"):
        if (source / name).read_bytes() != (dest / name).read_bytes():
            raise ValueError(f"different {name}")
    src_lf = (source / "lakefile.toml").read_bytes()
    dst_lf = (dest / "lakefile.toml").read_bytes()
    if src_lf != dst_lf:
        try:
            src_req = tomllib.loads(src_lf.decode("utf-8")).get("require")
            dst_req = tomllib.loads(dst_lf.decode("utf-8")).get("require")
        except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
            raise ValueError("different lakefile.toml") from exc
        if not src_req or src_req != dst_req:
            raise ValueError("different lakefile.toml")
    manifest = json.loads((dest / "lake-manifest.json").read_text())
    pins = {p["name"]: p["rev"] for p in manifest["packages"] if p["type"] == "git"}
    if manifest["packagesDir"] != ".lake/packages" or len(pins) != len(manifest["packages"]):
        raise ValueError("expected only pinned Git packages")
    check_packages(packages, pins)
    lake.mkdir(exist_ok=True)
    libc = ctypes.CDLL(None, use_errno=True)
    # clonefile never falls back to copying file contents on an unsupported volume.
    with tempfile.TemporaryDirectory(prefix=".seed-", dir=lake) as tmp:
        staged = Path(tmp) / "packages"
        darwin_call(libc.clonefile, packages, staged, 1)  # CLONE_NOFOLLOW
        check_packages(staged, pins)
        # Publish the complete directory only if Lake hasn't created it meanwhile.
        darwin_call(libc.renamex_np, staged, target, 4)  # RENAME_EXCL
    return True


def main():
    dest = Path(__file__).resolve().parents[1]
    if sys.platform != "darwin" or os.path.lexists(dest / ".lake/packages"):
        return
    try:
        common = Path(git(dest, "rev-parse", "--path-format=absolute", "--git-common-dir"))
        if common.name == ".git" and seed(common.parent / "formal", dest):
            print("lakew: seeded private copy-on-write dependencies", file=sys.stderr)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        print(f"lakew: skipping dependency reuse ({exc})", file=sys.stderr)


if __name__ == "__main__":
    main()
