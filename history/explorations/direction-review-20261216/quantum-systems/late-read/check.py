"""Check fixed measurements and, optionally, preservation of the next admission."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import runpy
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CONTACT = HERE.parents[1] / "contact-readout"
base = runpy.run_path(str(CONTACT / "check.py"))
ROOT, require = base["ROOT"], base["require"]


CHECKS = {
    "LateRead": ("LateRead",
        "directStorage bornForm probForm totalProb nonneg radial spread pairBound upper "
        "attainedFixed hintFromReceipts oneHint comparison belowBit zero"),
    "SelectiveRead": ("SelectiveRead", "implement replaced pairUpper upper attained guarded"),
}


def verify(cache, formal, with_room=False):
    """Check sources, not the provenance of arbitrary compiled objects."""
    for lock in ("lean-toolchain", "lake-manifest.json"):
        require((formal / lock).read_bytes() == (ROOT / "formal" / lock).read_bytes(), lock)
    require((cache / "lean-toolchain").read_bytes() == (formal / "lean-toolchain").read_bytes(),
            "Toolchain mismatch")
    libs = sorted((formal / ".lake/packages").glob("*/.lake/build/lib/lean"))
    require(any((lib / "Mathlib.olean").is_file() for lib in libs), "Need pinned Mathlib")
    entries = subprocess.check_output(["git", "ls-tree", "--full-tree", "-r", base["ARCHIVE"]], cwd=ROOT)
    archive = {path: info.split()[-1] for info, path in
               (line.split(b"\t", 1) for line in entries.splitlines())}
    done = set()

    def visit(name):
        key = name.partition(".")[0]
        if name in done or key in {"Init", "Std", "Lean", "Mathlib", "Aesop", "Qq", "Batteries"}:
            return
        done.add(name)
        rel = Path(name.replace(".", "/") + ".lean")
        raw = (cache / rel).read_bytes()
        if key in base["DIRS"]:
            src = Path(base["DIRS"][key]) / rel
            digest = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest().encode()
            require(archive[os.fsencode(src)] == digest, f"Archive mismatch: {src}")
        else:
            src = ROOT / "formal" if key == "Dao" else CONTACT if name in base["CHECKS"] else CONTACT.parent
            require((src / rel).read_bytes() == raw, f"Source mismatch: {rel}")
        require((cache / rel.with_suffix(".olean")).is_file(), f"Missing object: {rel}")
        for dep in re.findall(r"^(?:(?:public|private|meta) )*import ([A-Z][\w.]*)\s*$",
                              raw.decode(), re.M):
            visit(dep)

    visit("ContactRepair")
    if with_room:
        visit("RoomToCorrect")
    print(f"Source match: {len(done)} modules including ContactRepair", flush=True)
    return libs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True, help="trusted contact-readout --save directory")
    parser.add_argument("--formal", type=Path, default=ROOT / "formal")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--with-room", action="store_true",
                        help="include the 28/18 obligation, requires RoomToCorrect in the build")
    args = parser.parse_args()
    cache = args.build.resolve()
    libs = verify(cache, args.formal.resolve(), args.with_room)
    if args.verify_only:
        return
    modules = ["LateRead", "SelectiveRead"] if args.with_room else ["LateRead"]
    with TemporaryDirectory() as tmp:
        search = os.pathsep.join(map(str, [tmp, cache, *libs]))
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=search)
        count = 0
        for name in modules:
            src = HERE / f"{name}.lean"
            result = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", str(HERE),
                                     "-o", str(Path(tmp) / f"{name}.olean"), str(src)],
                                    cwd=ROOT / "formal", env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            print(result.stdout, end="", flush=True)
            require(result.returncode == 0 and "sorryAx" not in result.stdout, f"{name} failed")
            count += len(base["audit"](name, result.stdout, CHECKS))
        print(f"OK: {count} axiom checks")


if __name__ == "__main__":
    main()
