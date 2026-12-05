#!/usr/bin/env python3
"""Independent zero-axiom verifier for daoli-wasm/proofs/KernelSoundness.lean.

Checks:
1. Lean 4.30.0-rc2 is present and enforces -DwarningAsError=true.
2. Source file strictly imports only `Init` (no Mathlib, Std, or extra imports),
   disables `autoImplicit` and `genInjectivity`, and uses zero `sorry`,
   `axiom`, `admit`, or `unsafe`.
3. Independent type oracles (`example : <expected type> := @KernelSoundness.<thm>`)
   typecheck all primary and companion theorems without trusting source headers.
4. `#print axioms` on every verified theorem reports strictly
   `<name> does not depend on any axioms` (`[]`).
5. Negative controls:
   - Weakened `True := True.intro` theorem fails the type oracle.
   - `propext`, `Quot.sound` (`funext`), and `Classical.choice` injections are
     detected and rejected even when Lean exits 0.
"""

from __future__ import annotations

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_FILE = ROOT / "proofs" / "KernelSoundness.lean"
LEAN_BIN = (
    pathlib.Path.home()
    / ".elan"
    / "toolchains"
    / "leanprover--lean4---v4.30.0-rc2"
    / "bin"
    / "lean"
)
EXPECTED_LEAN_VERSION_PREFIX = "Lean (version 4.30.0-rc2,"


class VerificationError(RuntimeError):
    """Raised when Lean kernel soundness verification fails."""


THEOREM_ORACLES: list[tuple[str, str]] = [
    (
        "KernelSoundness.subject_reduction",
        "∀ {env : KernelSoundness.Env}, KernelSoundness.WFEnv env → "
        "∀ {Γ : KernelSoundness.Ctx}, KernelSoundness.WFCtx env Γ → "
        "∀ {e e' T : KernelSoundness.Term} {eff : KernelSoundness.TaintEffect}, "
        "KernelSoundness.HasType env Γ e T eff → "
        "KernelSoundness.Step e e' → "
        "∃ eff' : KernelSoundness.TaintEffect, "
        "KernelSoundness.HasType env Γ e' T eff' ∧ KernelSoundness.leTaint eff' eff",
    ),
    (
        "KernelSoundness.fw2_taint_noninterference",
        "(KernelSoundness.Stratum.S1.rank ≤ KernelSoundness.Stratum.S2.rank ∧ "
        "KernelSoundness.Stratum.S2.rank ≤ KernelSoundness.Stratum.S3.rank) ∧ "
        "(∀ offs evs : List Nat, ¬ KernelSoundness.leTaint ⟨.S3, offs, evs⟩ KernelSoundness.cleanS1) ∧ "
        "(∀ offs evs : List Nat, ¬ KernelSoundness.leTaint ⟨.U, offs, evs⟩ KernelSoundness.cleanS1) ∧ "
        "(∀ {env : KernelSoundness.Env} {Γ : KernelSoundness.Ctx} "
        "{e T : KernelSoundness.Term} {eff : KernelSoundness.TaintEffect}, "
        "KernelSoundness.HasType env Γ e T eff → "
        "eff.stratum ≠ .U ∧ "
        "(KernelSoundness.leTaint eff KernelSoundness.cleanS1 → "
        "eff = KernelSoundness.cleanS1 ∧ "
        "KernelSoundness.AllEffectsBounded KernelSoundness.cleanS1 e ∧ "
        "(∀ i : Nat, KernelSoundness.FreeVar i e → "
        "∃ ty : KernelSoundness.Term, "
        "KernelSoundness.lookupTy Γ i = some (ty, KernelSoundness.cleanS1))))",
    ),
    (
        "KernelSoundness.dcert_encode_decode_roundtrip",
        "∀ (b : KernelSoundness.WireBundle), KernelSoundness.WFBundle b → "
        "KernelSoundness.decodeDcert (KernelSoundness.encodeDcert b) = some b",
    ),
    (
        "KernelSoundness.dcert_encode_injective",
        "∀ {b₁ b₂ : KernelSoundness.WireBundle}, "
        "KernelSoundness.WFBundle b₁ → KernelSoundness.WFBundle b₂ → "
        "KernelSoundness.encodeDcert b₁ = KernelSoundness.encodeDcert b₂ → b₁ = b₂",
    ),
    (
        "KernelSoundness.dcert_term_encode_injective",
        "∀ {t₁ t₂ : KernelSoundness.WireTerm}, "
        "KernelSoundness.WFWireTerm t₁ → KernelSoundness.WFWireTerm t₂ → "
        "KernelSoundness.encodeTerm t₁ = KernelSoundness.encodeTerm t₂ → t₁ = t₂",
    ),
    (
        "KernelSoundness.dcert_trailing_bytes_rejected",
        "∀ (b : KernelSoundness.WireBundle), KernelSoundness.WFBundle b → "
        "∀ (extra : KernelSoundness.Bytes), extra ≠ [] → "
        "KernelSoundness.decodePayload (KernelSoundness.encodePayload b ++ extra) ≠ some (b, [])",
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
    for pattern in (r"\bsorry\b", r"\baxiom\b", r"\badmit\b", r"\bunsafe\b"):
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
            "Axiom check mismatch!\nExpected:\n  "
            + "\n  ".join(expected_lines)
            + "\nActual:\n  "
            + "\n  ".join(stdout_lines)
        )
    return len(THEOREM_ORACLES)


def _run_negative_controls(source: str) -> int:
    weakened_src = (
        source.rstrip()
        + "\n"
        + "theorem KernelSoundness.weakened_control : True := True.intro\n"
        + "example : ∀ (b : KernelSoundness.WireBundle), KernelSoundness.WFBundle b → "
        + "KernelSoundness.decodeDcert (KernelSoundness.encodeDcert b) = some b := "
        + "@KernelSoundness.weakened_control\n"
    )
    weak_proc = _run_lean(weakened_src)
    if weak_proc.returncode == 0:
        raise VerificationError("Negative control failed: weakened `True` theorem was accepted!")

    axiom_controls = [
        (
            "propext",
            "theorem _neg_propext : True := let _ := @propext True True ⟨id, id⟩; True.intro\n"
            "#print axioms _neg_propext\n",
            "propext",
        ),
        (
            "Quot.sound",
            "theorem _neg_funext : True := let _ := @funext Nat (fun _ => Nat) id id (fun _ => rfl); True.intro\n"
            "#print axioms _neg_funext\n",
            "Quot.sound",
        ),
        (
            "Classical.choice",
            "theorem _neg_choice : True := let _ := @Classical.choice True ⟨True.intro⟩; True.intro\n"
            "#print axioms _neg_choice\n",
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
    if not LEAN_FILE.exists():
        raise VerificationError(f"Missing proof file: {LEAN_FILE}")
    version_line = _check_lean_version()
    source = LEAN_FILE.read_text(encoding="utf-8")
    _check_source_hygiene(source)
    thm_count = _verify_all_oracles(source)
    neg_count = _run_negative_controls(source)
    print(
        f"PASS verify_kernel_soundness.py ({version_line}): "
        f"{thm_count}/{thm_count} theorems zero-axiom verified (`axioms=[]`, -DwarningAsError=true) "
        f"+ {neg_count}/{neg_count} negative controls rejected"
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as exc:
        print(f"FAIL verify_kernel_soundness.py: {exc}", file=sys.stderr)
        raise SystemExit(1)
