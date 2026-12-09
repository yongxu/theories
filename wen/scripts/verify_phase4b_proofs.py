"""Replay Step 6B type oracles and require an empty transitive axiom report."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from phase4b_surface_lex import verification_sources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ORACLES = HERE / "oracles"
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean"
NODE = "/opt/homebrew/Cellar/node/23.11.0/bin/node"
MAIN = {
    "TaintPreservation": "taint_preserved_across_erasure_and_lowering",
    "TriSurfaceRoundtrip": "tri_surface_roundtrip_total",
    "FiniteWitnessSoundness": "target_b_replay_and_kernel_soundness",
}


PUBLIC = {
    "TaintPreservation": ("TaintPreservation", [
        MAIN["TaintPreservation"], "«污点降维不失»", "clean_s1_preserved_across_lowering",
        "refute_mutant_closure_capture_drop", "refute_mutant_dead_let_drop",
        "refute_mutant_erased_prop_arg_drop",
    ]),
    "TriSurfaceRoundtrip": ("TriSurfaceRoundtrip", [
        MAIN["TriSurfaceRoundtrip"], "«三表往返同构»", "fuel_boundary",
        *(f"pr{i}_necessary" for i in range(1, 6)),
    ]),
    "FiniteWitnessSoundness": ("FiniteWitness", [
        MAIN["FiniteWitnessSoundness"], "«有限见证必过核»", "wrong_goal_cert_rejected",
        "replay_refutes", "modal_witness", "enriched_witness", "gfp_scc_witness",
        "competing_clocks_witness", "coupled_pair_scale_witness", "param_indep_witness",
        "anti_ranking_witness",
    ]),
}


class TypeCheckError(ValueError):
    pass


class DependencyError(ValueError):
    def __init__(self, dependencies, reports):
        super().__init__(dependencies)
        self.reports = reports


def compile_lean(source):
    return subprocess.run([LEAN, "-DwarningAsError=true", "--stdin"], input=source, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def lean_reports(source, oracle, *, exported=False):
    queries = re.findall(r"^#print axioms (\S+)$", oracle, re.MULTILINE)
    if not queries or len(set(queries)) != len(queries):
        raise ValueError("missing or duplicate axiom oracle")
    if len(re.findall(r"^example\s*:", oracle, re.MULTILINE)) < len(queries):
        raise ValueError("every queried theorem needs an independent expected type")
    imports = re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([^\n]+)", source, re.MULTILINE)
    if any(line.strip() != "Init" for line in imports):
        raise ValueError(f"expected only Init, found {imports}")
    if not all(f"set_option {opt} false" in source for opt in ["autoImplicit", "genInjectivity"]):
        raise ValueError("proof source is missing required elaboration options")
    replay = compile_lean(source + "\n" + oracle + "\n")
    if replay.returncode:
        raise TypeCheckError(replay.stdout.strip())
    expected = ([queries[0]] if exported else []) + queries
    lines = replay.stdout.splitlines()
    if len(lines) != len(expected):
        raise ValueError(f"expected {len(expected)} named reports, got\n{replay.stdout}")
    for name, line in zip(expected, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        deps = re.fullmatch(rf"'{re.escape(name)}' depends on axioms: \[([^\]\n]+)\]", line)
        if deps:
            raise DependencyError(deps[1], lines)
        raise ValueError(f"unexpected Lean response for {name}: {line}")
    return lines


def test_tampers(source, oracle, namespace, names):
    # Keep all original theorem proofs under other names. Every independently
    # authored signature now sees a replacement at its original public name.
    originals = {name: f"originalForMutation{i}" for i, name in enumerate(names)}
    patterns = "|".join(map(re.escape, names))
    source = re.sub(rf"(?<!\w)({patterns})(?!\w)", lambda m: originals[m[0]], source)
    base = source + f"\nnamespace {namespace}\n"
    end = f"\nend {namespace}\n"
    weakened = base + "\n".join(f"theorem {n} : True := True.intro" for n in names) + end
    replay = compile_lean(weakened + oracle)
    failures = re.findall(r"(?m)^.*?error: [Tt]ype mismatch", replay.stdout)
    if replay.returncode == 0 or len(failures) != len(names):
        raise RuntimeError(f"expected {len(names)} distinct type mismatches\n{replay.stdout}")
    print(f"PASS {namespace}: rejected {len(names)} weakened theorem types")

    base += "private theorem keepEvidence {P Q : Prop} (p : P) (_q : Q) : P := p\n"
    for label, evidence, expected in [
        ("propext", "(propext (Iff.rfl : True ↔ True))", "propext"),
        ("funext", "(_root_.funext (fun (x : _root_.Nat) => _root_.Eq.refl x))", "Quot.sound"),
        ("Classical.choice", "(@Classical.choice True ⟨True.intro⟩)", "Classical.choice"),
    ]:
        contaminated = base + "\n".join(
            f"def {name} := @keepEvidence _ _ (@{original}) {evidence}"
            for name, original in originals.items()
        ) + end
        # Exercise the positive gate, and independently ensure *every* wrapper
        # still has the right type and actually drew in the planned dependency.
        try:
            lean_reports(contaminated, oracle)
        except DependencyError as exc:
            expected_lines = [f"'{namespace}.{n}' depends on axioms: [{expected}]" for n in names]
            if str(exc) != expected or exc.reports != expected_lines:
                raise
        else:
            raise RuntimeError(f"axiom oracle accepted {label}")
        print(f"PASS {namespace}: rejected {len(names)} {label} wrappers (Lean exit 0, [{expected}])")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--standalone-only", action="store_true",
                        help="run all standalone oracles and tamper tests")
    args = parser.parse_args()
    version = subprocess.check_output([LEAN, "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.30.0-rc2,"):
        raise ValueError(version)
    print(version, flush=True)
    for stem, (namespace, names) in PUBLIC.items():
        source = (ROOT / "proofs" / f"{stem}.lean").read_text()
        oracle = (ORACLES / f"{stem}.lean").read_text()
        queries = re.findall(r"^#print axioms (\S+)$", oracle, re.MULTILINE)
        if queries != [f"{namespace}.{name}" for name in names]:
            raise ValueError(f"incomplete or reordered public theorem inventory for {stem}")
        for line in lean_reports(source, oracle):
            print(line)
        test_tampers(source, oracle, namespace, names)
    rich = (ROOT / "proofs/TaintPreservation.lean").read_text()
    indexed = (HERE / "cert_sources/Taint.lean").read_text().removeprefix("import Init")
    for line in lean_reports(rich + "\n" + indexed, (ORACLES / "TaintCorrespondence.lean").read_text()):
        print(line)
    for line in lean_reports(*verification_sources()):
        print(line)
    if args.standalone_only:
        return
    with tempfile.TemporaryDirectory(prefix="phase4b-kernel-export-") as out:
        replay = subprocess.run([NODE, ROOT / "tests/test_phase4b_proofs.mjs", "--dump-lean", out])
        missing = []
        for stem in MAIN:
            export = Path(out) / f"{stem}.lean"
            if not export.is_file():
                missing.append(stem)
                continue
            source = export.read_text()
            oracle = (ORACLES / f"export_{stem}.lean").read_text()
            for line in lean_reports(source, oracle, exported=True):
                print(line)
            public, = re.findall(r"^#print axioms (\S+)$", oracle, re.MULTILINE)
            if public.rsplit(".", 1)[-1] != MAIN[stem]:
                raise ValueError(f"wrong exported public name for {stem}: {public}")
            # The normal gate has already checked the op-2 query. The mutation
            # is exercised once against the separate, fully qualified oracle.
            tested = re.sub(r"^#print axioms \S+$", "", source, flags=re.MULTILINE)
            namespace, name = public.rsplit(".", 1)
            test_tampers(tested, oracle, namespace, [name])
        if missing or replay.returncode:
            raise SystemExit(f"WASM gate exit {replay.returncode}; missing checked exports: {', '.join(missing)}")


if __name__ == "__main__":
    main()
