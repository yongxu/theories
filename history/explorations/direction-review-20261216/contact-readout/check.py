"""Replay the imported archive sources and contact readout results, single threaded.

No lake update or build. Supply --formal from an existing checkout with
the pinned Mathlib already built. --reuse-archive trusts a local build of
this exact tag. Only the historical modules may be reused.
"""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ARCHIVE = "archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean"
CHECKS = {
    "Phases": ("ContactEcho", "projective vec_unit readSource readBath"),
    "ContactEcho": ("ContactEcho", "original accounting recovered erased law localOnly"),
    "RepairVisit": ("RepairVisit",
        "paidHistory choice accepted installed transfer "
        "finish correctIff noSecondRead"),
    "BitLimit": ("RepairVisit", "oneBit publicCoin attained threeSymbols"),
    "FixedRead": ("RepairVisit", "fixedRead"),
    "ContactRepair": ("ContactRepair", "beforeLoss byBranch sameTotals rate range average threshold"),
    "EntryOutcome": ("EntryOutcome", "response boundary window actual leak"),
    "ContactEntry": ("ContactEntry", "detector gateLaw authority timePrice"),
    "AfterShield": ("AfterShield", "irreversible keeps diagnosis"),
    "RoomToCorrect": ("RoomToCorrect",
        "paid wrong shared response optimal "
        "diagnostic noCertificate bitBest reversal accessible otherAxis"),
    "ReadCalibration": ("ReadCalibration",
        "positive anyFile falsify opportunityIff indistinguishable "
        "noClearance"),
}
# srcDir entries for these imports in the archived lakefile.toml.
DIRS = {
    "GenerativeCore": "", "InquirySufficiency": "inquiry-root/sufficiency",
    "AlignmentReals": "alignment-reals", "Becoming": "becoming",
    "RelationalRenewal": "deeper", "ProbabilityCore": "probability-core",
    "EncounterEntry": "encounter-entry", "LivingLanguageDynamics": "living-language-dynamics",
    "CausalFlowPhysics": "causal-flow-physics", "UmegakiDPI": "umegaki-dpi",
    "OperationalSpace": "operational-space", "QuantumMultiBody": "quantum-multi-body",
    "QuantumOperatorLayer": "quantum-operator-layer",
    "ObservationalChannels": "observational-channels",
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def audit(module, text, checks=CHECKS):
    """Require one actual Lean report for each expected name, in source order."""
    namespace, names = checks[module]
    lines = [s for s in text.splitlines() if "axioms" in s]
    expected = [f"'{namespace}.{name}'" for name in names.split()]
    require([line.split(" ", 1)[0] for line in lines] == expected, f"{module}: {text}")
    for line in lines:
        _, report = line.split(" ", 1)
        if report == "does not depend on any axioms":
            continue
        hits = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", report)
        require(hits and set(hits[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, line)
    return lines


def replay(args, dest):
    local = ROOT / "formal"
    packages = args.formal.resolve() / ".lake/packages"
    for lock in ("lean-toolchain", "lake-manifest.json"):
        require((args.formal / lock).read_bytes() == (local / lock).read_bytes(), lock)
    require((packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file(),
            "Use --formal with an existing build of the pinned Mathlib")
    search = [dest, *sorted(packages.glob("*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, search)))
    shutil.copyfile(local / "lean-toolchain", dest / "lean-toolchain")
    done = set()
    old = set()
    count = 0

    def visit(module):
        nonlocal count
        key = module.split(".")[0]
        if module in done or key in {"Init", "Std", "Lean", "Mathlib", "Aesop", "Qq", "Batteries"}:
            return
        rel = Path(module.replace(".", "/") + ".lean")
        src = dest / rel
        src.parent.mkdir(parents=True, exist_ok=True)
        if key in DIRS:
            original = Path(DIRS[key]) / rel
            raw = subprocess.check_output(["git", "show", f"{ARCHIVE}/{original}"], cwd=ROOT)
            old.add(module)
        else:
            folder = local if key == "Dao" else HERE if module in CHECKS else HERE.parent
            raw = (folder / rel).read_bytes()
        src.write_bytes(raw)
        # The selected files have one single-line import per module.
        for dep in re.findall(r"^(?:(?:public|private|meta) )*import ([A-Z][\w.]*)\s*$",
                              raw.decode(), re.M):
            visit(dep)
        obj = rel.with_suffix(".olean")
        if module in old and args.reuse_archive:
            cache = args.reuse_archive
            require((cache / rel).read_bytes() == raw, f"Source mismatch: {rel}")
            shutil.copyfile(cache / obj, dest / obj)
        else:
            print("Checking", module, flush=True)
            cmd = ["lean", "-j1", "-R", ".", "-o", str(obj)]
            if module in CHECKS:
                cmd.append("-DwarningAsError=true")
            result = subprocess.run([*cmd, str(rel)], cwd=dest, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            text = result.stdout
            if result.returncode or "sorryAx" in text or "declaration uses 'sorry'" in text:
                raise RuntimeError(text)
            if module in CHECKS:
                lines = audit(module, text)
                for line in lines:
                    print(line)
                count += len(lines)
        done.add(module)

    for module in CHECKS:
        visit(module)
    print(f"OK: {count} axiom checks, {len(old)} archive modules, {len(done)-len(old)} current modules")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, default=ROOT / "formal")
    parser.add_argument("--reuse-archive", type=Path, help="trusted, source-matched local archive stage")
    parser.add_argument("--save", type=Path, help="retain replay in a new directory outside the checkout")
    args = parser.parse_args()
    if args.save:
        dest = args.save.resolve()
        require(ROOT not in dest.parents, "Keep the build outside the checkout")
        dest.mkdir()
        replay(args, dest)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            replay(args, Path(tmp))


if __name__ == "__main__":
    main()
