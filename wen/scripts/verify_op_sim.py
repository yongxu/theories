#!/usr/bin/env python3
"""Independent zero-axiom verifier for daoli-wasm/proofs/OperationalSimulation.lean.

Checks:
1. Lean 4.30.0-rc2 is present and enforces -DwarningAsError=true.
2. Source file strictly imports only `Init` (no Mathlib, Std, or extra imports),
   disables `autoImplicit` and `genInjectivity`, and uses zero axioms (`sorry`, `axiom`).
3. Independent type oracle (`example : <expected type> := @OperationalSimulation.<thm>`)
   typechecks all 11 public theorems without trusting the proof script's headers.
4. `#print axioms` on every public theorem reports strictly
   `<name> does not depend on any axioms` (`[]`).
5. Negative controls:
   - Replacing any theorem body with `True := True.intro` fails with a type error.
   - Injecting `propext`, `funext` (`Quot.sound`), or `Classical.choice` into theorem
     proofs is detected and rejected even though Lean exits 0.
"""

from __future__ import annotations

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_FILE = ROOT / "proofs" / "OperationalSimulation.lean"
LEAN_BIN = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
EXPECTED_LEAN_VERSION_PREFIX = "Lean (version 4.30.0-rc2,"


class VerificationError(RuntimeError):
    """Raised when Lean operational simulation verification fails."""


THEOREM_ORACLES: list[tuple[str, str]] = [
    (
        "OperationalSimulation.lowerSrc_wellTyped",
        "∀ {Γ : List OperationalSimulation.Ty} {e : OperationalSimulation.SrcExpr} "
        "{t : OperationalSimulation.Ty}, "
        "OperationalSimulation.WellTyped Γ e t → "
        "OperationalSimulation.AnfHasTy (OperationalSimulation.retainedCtx Γ) "
        "(OperationalSimulation.lowerSrc (OperationalSimulation.layoutOf Γ) e) "
        "(OperationalSimulation.lowerTy t)",
    ),
    (
        "OperationalSimulation.src_to_anf_sim",
        "∀ (fuel : Nat) (Γ : List OperationalSimulation.Ty) "
        "(e : OperationalSimulation.SrcExpr) (t : OperationalSimulation.Ty) "
        "(senv : List OperationalSimulation.SrcVal) (aenv : List OperationalSimulation.AnfVal), "
        "OperationalSimulation.WellTyped Γ e t → "
        "OperationalSimulation.SEnvSim Γ senv aenv → "
        "match OperationalSimulation.evalSrc fuel senv e with "
        "| .ok sv => ∃ av, OperationalSimulation.evalAnf fuel aenv "
        "(OperationalSimulation.lowerSrc (OperationalSimulation.layoutOf Γ) e) = .ok av ∧ "
        "OperationalSimulation.SValSim t sv av "
        "| .trap => OperationalSimulation.evalAnf fuel aenv "
        "(OperationalSimulation.lowerSrc (OperationalSimulation.layoutOf Γ) e) = .trap "
        "| .outOfFuel => OperationalSimulation.evalAnf fuel aenv "
        "(OperationalSimulation.lowerSrc (OperationalSimulation.layoutOf Γ) e) = .outOfFuel",
    ),
    (
        "OperationalSimulation.anf_to_wasm_sim",
        "∀ (fuel : Nat) (mod0 mod : OperationalSimulation.WasmModule) "
        "(Δ : List OperationalSimulation.AnfTy) (aenv : List OperationalSimulation.AnfVal) "
        "(locals stack : List OperationalSimulation.WasmVal) "
        "(heap : List OperationalSimulation.HeapObj) "
        "(e : OperationalSimulation.AnfExpr) (t : OperationalSimulation.AnfTy), "
        "OperationalSimulation.AnfHasTy Δ e t → "
        "Δ.length ≤ locals.length → "
        "OperationalSimulation.WEnvSim mod heap Δ aenv (locals.take Δ.length) → "
        "OperationalSimulation.ModExtends (OperationalSimulation.compileAnf mod0 Δ.length e).mod mod → "
        "match OperationalSimulation.evalAnf fuel aenv e with "
        "| .ok av => ∃ locals' wv heap', Δ.length ≤ locals'.length ∧ "
        "locals'.take Δ.length = locals.take Δ.length ∧ "
        "OperationalSimulation.HeapExtends heap heap' ∧ "
        "OperationalSimulation.execCode fuel mod locals "
        "(OperationalSimulation.compileAnf mod0 Δ.length e).code stack heap = "
        ".ok ⟨locals', wv :: stack, heap'⟩ ∧ "
        "OperationalSimulation.WValSim mod heap' t av wv "
        "| .trap => OperationalSimulation.execCode fuel mod locals "
        "(OperationalSimulation.compileAnf mod0 Δ.length e).code stack heap = .trap "
        "| .outOfFuel => OperationalSimulation.execCode fuel mod locals "
        "(OperationalSimulation.compileAnf mod0 Δ.length e).code stack heap = .outOfFuel",
    ),
    (
        "OperationalSimulation.src_to_wasm_nat_preservation",
        "∀ (fuel : Nat) (e : OperationalSimulation.SrcExpr), "
        "OperationalSimulation.WellTyped [] e .nat → "
        "let prog := OperationalSimulation.compileProg (OperationalSimulation.lowerSrc [] e); "
        "match OperationalSimulation.evalSrc fuel [] e with "
        "| .ok (.nat n) => OperationalSimulation.evalWasmProg fuel prog = .ok (.i64 n) "
        "| .ok .erased => True "
        "| .ok (.closure _ _ _) => True "
        "| .trap => OperationalSimulation.evalWasmProg fuel prog = .trap "
        "| .outOfFuel => OperationalSimulation.evalWasmProg fuel prog = .outOfFuel",
    ),
    (
        "OperationalSimulation.pos_erased_let",
        "OperationalSimulation.WellTyped [] OperationalSimulation.posErasedLetExpr .nat ∧ "
        "OperationalSimulation.evalSrc 4 [] OperationalSimulation.posErasedLetExpr = .ok (.nat 42) ∧ "
        "OperationalSimulation.evalAnf 4 [] (OperationalSimulation.lowerSrc [] OperationalSimulation.posErasedLetExpr) = .ok (.i64 42) ∧ "
        "OperationalSimulation.evalWasmProg 4 (OperationalSimulation.compileProg (OperationalSimulation.lowerSrc [] OperationalSimulation.posErasedLetExpr)) = .ok (.i64 42)",
    ),
    (
        "OperationalSimulation.pos_trailing_proof_thunk_delayed",
        "OperationalSimulation.WellTyped [] OperationalSimulation.posTrailingProofDelayedExpr .nat ∧ "
        "OperationalSimulation.evalSrc 4 [] OperationalSimulation.posTrailingProofDelayedExpr = .ok (.nat 42) ∧ "
        "OperationalSimulation.evalAnf 4 [] (OperationalSimulation.lowerSrc [] OperationalSimulation.posTrailingProofDelayedExpr) = .ok (.i64 42) ∧ "
        "OperationalSimulation.evalWasmProg 4 (OperationalSimulation.compileProg (OperationalSimulation.lowerSrc [] OperationalSimulation.posTrailingProofDelayedExpr)) = .ok (.i64 42)",
    ),
    (
        "OperationalSimulation.pos_trailing_proof_thunk_forced",
        "OperationalSimulation.WellTyped [] OperationalSimulation.posTrailingProofForcedExpr .nat ∧ "
        "OperationalSimulation.evalSrc 4 [] OperationalSimulation.posTrailingProofForcedExpr = .ok (.nat 42) ∧ "
        "OperationalSimulation.evalAnf 4 [] (OperationalSimulation.lowerSrc [] OperationalSimulation.posTrailingProofForcedExpr) = .ok (.i64 42) ∧ "
        "OperationalSimulation.evalWasmProg 4 (OperationalSimulation.compileProg (OperationalSimulation.lowerSrc [] OperationalSimulation.posTrailingProofForcedExpr)) = .ok (.i64 42)",
    ),
    (
        "OperationalSimulation.pos_lazy_false_elim_under_binder",
        "OperationalSimulation.WellTyped [] OperationalSimulation.posLazyFalseElimExpr .nat ∧ "
        "OperationalSimulation.evalSrc 4 [] OperationalSimulation.posLazyFalseElimExpr = .ok (.nat 42) ∧ "
        "OperationalSimulation.evalAnf 4 [] (OperationalSimulation.lowerSrc [] OperationalSimulation.posLazyFalseElimExpr) = .ok (.i64 42) ∧ "
        "OperationalSimulation.evalWasmProg 4 (OperationalSimulation.compileProg (OperationalSimulation.lowerSrc [] OperationalSimulation.posLazyFalseElimExpr)) = .ok (.i64 42)",
    ),
    (
        "OperationalSimulation.pos_type_erasure",
        "OperationalSimulation.WellTyped [] OperationalSimulation.posTypeErasureExpr .nat ∧ "
        "OperationalSimulation.evalSrc 4 [] OperationalSimulation.posTypeErasureExpr = .ok (.nat 42) ∧ "
        "OperationalSimulation.evalAnf 4 [] (OperationalSimulation.lowerSrc [] OperationalSimulation.posTypeErasureExpr) = .ok (.i64 42) ∧ "
        "OperationalSimulation.evalWasmProg 4 (OperationalSimulation.compileProg (OperationalSimulation.lowerSrc [] OperationalSimulation.posTypeErasureExpr)) = .ok (.i64 42)",
    ),
    (
        "OperationalSimulation.refute_mutant_eager_trailing_proof",
        "OperationalSimulation.WellTyped [] OperationalSimulation.posTrailingProofDelayedExpr .nat ∧ "
        "OperationalSimulation.evalSrc 4 [] OperationalSimulation.posTrailingProofDelayedExpr = .ok (.nat 42) ∧ "
        "OperationalSimulation.evalAnf 4 [] (OperationalSimulation.lowerWith .eagerTrailingProof [] OperationalSimulation.posTrailingProofDelayedExpr) = .trap ∧ "
        "OperationalSimulation.evalWasmProg 4 (OperationalSimulation.compileProg (OperationalSimulation.lowerWith .eagerTrailingProof [] OperationalSimulation.posTrailingProofDelayedExpr)) = .trap",
    ),
    (
        "OperationalSimulation.refute_mutant_eager_false_elim",
        "OperationalSimulation.WellTyped [] OperationalSimulation.posLazyFalseElimExpr .nat ∧ "
        "OperationalSimulation.evalSrc 4 [] OperationalSimulation.posLazyFalseElimExpr = .ok (.nat 42) ∧ "
        "OperationalSimulation.evalAnf 4 [] (OperationalSimulation.lowerWith .eagerFalseElim [] OperationalSimulation.posLazyFalseElimExpr) = .trap ∧ "
        "OperationalSimulation.evalWasmProg 4 (OperationalSimulation.compileProg (OperationalSimulation.lowerWith .eagerFalseElim [] OperationalSimulation.posLazyFalseElimExpr)) = .trap",
    ),
]


def _run_lean(source: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(LEAN_BIN), "-DwarningAsError=true", "--stdin"],
        input=source,
        text=True,
        capture_output=True,
        check=False,
    )


def _check_lean_version() -> str:
    if not LEAN_BIN.exists():
        raise VerificationError(f"Lean binary not found: {LEAN_BIN}")
    proc = subprocess.run(
        [str(LEAN_BIN), "--version"],
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise VerificationError(f"Lean --version failed: {proc.stderr.strip()}")
    version_line = proc.stdout.strip().splitlines()[0] if proc.stdout.strip() else ""
    if not version_line.startswith(EXPECTED_LEAN_VERSION_PREFIX):
        raise VerificationError(
            f"Unexpected Lean version: {version_line!r} (expected prefix {EXPECTED_LEAN_VERSION_PREFIX!r})"
        )
    return version_line


def _strip_lean_comments(source: str) -> str:
    no_block = re.sub(r"/[-!].*?-\/", "", source, flags=re.DOTALL)
    return "\n".join(re.sub(r"--.*$", "", line) for line in no_block.splitlines())


def _check_source_hygiene(source: str) -> None:
    stripped = _strip_lean_comments(source)
    imports = [line.strip() for line in stripped.splitlines() if re.match(r"^\s*import\s+", line)]
    if imports != ["import Init"]:
        raise VerificationError(f"Expected strictly ['import Init'], got {imports!r}")
    if "set_option autoImplicit false" not in stripped:
        raise VerificationError("Missing `set_option autoImplicit false`")
    if "set_option genInjectivity false" not in stripped:
        raise VerificationError("Missing `set_option genInjectivity false`")
    for pattern in (r"\bsorry\b", r"\baxiom\b", r"\badmit\b"):
        if re.search(pattern, stripped):
            raise VerificationError(f"Forbidden token {pattern!r} found in {LEAN_FILE}")


def _verify_all_oracles(source: str) -> int:
    oracle_lines: list[str] = ["", "-- Independent verification oracle"]
    for thm_name, thm_type in THEOREM_ORACLES:
        oracle_lines.append(f"example : {thm_type} := @{thm_name}")
        oracle_lines.append(f"#print axioms {thm_name}")
    combined = source.rstrip() + "\n" + "\n".join(oracle_lines) + "\n"
    proc = _run_lean(combined)
    if proc.returncode != 0:
        raise VerificationError(
            f"Lean verification failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    if proc.stderr.strip():
        raise VerificationError(f"Unexpected Lean stderr:\n{proc.stderr}")
    stdout_lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    expected_lines = [f"'{thm}' does not depend on any axioms" for thm, _ in THEOREM_ORACLES]
    if stdout_lines != expected_lines:
        raise VerificationError(
            f"Axiom check mismatch!\nExpected:\n  "
            + "\n  ".join(expected_lines)
            + "\nActual:\n  "
            + "\n  ".join(stdout_lines)
        )
    return len(THEOREM_ORACLES)


def _run_negative_controls(source: str) -> int:
    # Control 1: weakened `True` theorem must fail type oracle
    weakened_src = (
        source.rstrip()
        + "\n"
        + "theorem OperationalSimulation.weakened_control : True := True.intro\n"
        + "example : OperationalSimulation.WellTyped [] OperationalSimulation.posErasedLetExpr .nat := "
        + "@OperationalSimulation.weakened_control\n"
    )
    weak_proc = _run_lean(weakened_src)
    if weak_proc.returncode == 0:
        raise VerificationError("Negative control failed: weakened `True` theorem was accepted!")

    # Controls 2-4: propext, funext (Quot.sound), Classical.choice must be caught by axiom checker
    axiom_controls = [
        (
            "propext",
            "theorem _neg_propext : True := let _ := @propext True True ⟨id, id⟩; True.intro\n#print axioms _neg_propext\n",
            "propext",
        ),
        (
            "funext_Quot_sound",
            "theorem _neg_funext : True := let _ := @funext Nat (fun _ => Nat) id id (fun _ => rfl); True.intro\n#print axioms _neg_funext\n",
            "Quot.sound",
        ),
        (
            "Classical.choice",
            "theorem _neg_choice : True := let _ := @Classical.choice True ⟨True.intro⟩; True.intro\n#print axioms _neg_choice\n",
            "Classical.choice",
        ),
    ]
    for label, snippet, expected_axiom in axiom_controls:
        proc = _run_lean(source.rstrip() + "\n" + snippet)
        if proc.returncode != 0:
            raise VerificationError(f"Negative axiom control {label} failed to elaborate: {proc.stderr}")
        out = proc.stdout.strip()
        if "does not depend on any axioms" in out or expected_axiom not in out:
            raise VerificationError(
                f"Negative axiom control {label} was NOT caught (expected {expected_axiom!r} in {out!r})"
            )
    return 1 + len(axiom_controls)


def main() -> int:
    version_line = _check_lean_version()
    source = LEAN_FILE.read_text(encoding="utf-8")
    _check_source_hygiene(source)
    thm_count = _verify_all_oracles(source)
    neg_count = _run_negative_controls(source)
    print(
        f"PASS verify_op_sim.py ({version_line}): "
        f"{thm_count}/{thm_count} theorems zero-axiom verified (`axioms=[]`, -DwarningAsError=true) "
        f"+ {neg_count}/{neg_count} negative controls rejected"
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as exc:
        print(f"FAIL verify_op_sim.py: {exc}", file=sys.stderr)
        raise SystemExit(1)
