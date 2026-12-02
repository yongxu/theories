#!/usr/bin/env python3
"""Real Lean 4 elaboration, `#print axioms` output audit, elaborated type-pinning,
and SHA-256 receipt generator for the Native `字 × 数学` Spine (`daoli-l2/`).

Pure stdlib Python (`-O`-safe). Runs `lake +leanprover/lean4:v4.30.0-rc2 env lean -DwarningAsError=true`
against all three native modules (`DaoliNativeKernel.lean`, `DaoliNativePeriphery.lean`,
`DaoliNativeSynthesis.lean`), verifies actual Lean-emitted axiom dependency lists,
pins the exact elaborated types of the critical Firewall 1, Firewall 2, and flagship
theorems (so replacing a theorem with `True` or weakening its type fails Lean elaboration),
and seals `daoli-native-verification.json` with source SHA-256 hashes checked by
`tools/research/daoli_glyph_dag.py` Check 17.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE.parent
REPO_ROOT = LEAN_DIR.parents[4]
DATA_PATH = REPO_ROOT / "theories" / "becoming" / "results" / "data" / "daoli-glyph-dag.json"
RECEIPT_PATH = HERE / "daoli-native-verification.json"

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

ZERO_AX_RE = re.compile(r"^'([^']+)' does not depend on any axioms$", re.MULTILINE)
DEPS_AX_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", re.MULTILINE)

# Elaborated type-pinning checks appended to Lean stdin so weakening a firewall/flagship
# theorem (e.g., replacing `«窗验无常证»` with `True`) fails real Lean elaboration.
CORE_TYPE_PINS = r"""
section DaoliTypePins
open Daoli.Native

example : ∀ {U : Type u} {R : «际» U} {C P : U → Prop},
    闭[R] C → ∀ {u₁ u₂ : U}, 同[R] u₁ u₂ → C u₁ → ¬ P u₂ → ¬ (∀ u, C u → P u) :=
  @Daoli.Native.«闭不推»

example : ∀ {U : Type u} {R : «际» U} {P C : U → Prop} {u₁ u₂ : U},
    同[R] u₁ u₂ → P u₁ → ¬ P u₂ → 闭[R] C → ¬ (∀ u, C u ↔ P u) :=
  @Daoli.Native.«同盲不可两全»

example : ∀ {S : Type u} (T : Nat) (M : (Nat → S) → Prop),
    闭[«窗同» T] M → ∀ (P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
    窗同[T] tr₁ tr₂ → P tr₁ → ¬ P tr₂ →
    ((∀ tr, P tr → M tr) → M tr₂) ∧ ¬ (∀ tr, M tr ↔ P tr) :=
  @Daoli.Native.«窗验不证全»

example : ∀ (_ : Nat → Nat) (drainMax T : Nat),
    ∃ trGood trBad : Nat → Becoming.PremiseRecognition.ConePlantState,
      窗同[T] trGood trBad ∧
      Becoming.PremiseRecognition.conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
        (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : Becoming.PremiseRecognition.PremiseMonitor Nat,
        Becoming.PremiseRecognition.MonitorSound
          (Becoming.PremiseRecognition.conePlantPremise drainMax)
          Becoming.PremiseRecognition.conePlantUpObs m →
        ∀ t, t ≤ T →
          m.refutes (Becoming.PremiseRecognition.tracePrefix
            (Becoming.PremiseRecognition.upStreamOf
              Becoming.PremiseRecognition.conePlantUpObs trBad) t) = false) :=
  @Daoli.Native.«窗验无常证»

example : ∀ {D : Type u} {V : Type v} {«律» «义» : D → V → Prop},
    独[«律»] → ∀ {d : D} {v v₀ : V}, «律» d v → ¬ «义» d v₀ →
    ¬ (∀ d' v', «律» d' v' → «义» d' v') :=
  @Daoli.Native.«独不推义»

example : ∀ {A : Type u} {B : Type v} (f : A → B) (g : B → A),
    互逆[f, g] → ∀ (R : «际» A) (P G : A → Prop),
    let R' : «际» B := fun y₁ y₂ => R (g y₁) (g y₂)
    let P' : B → Prop := fun y => P (g y)
    let G' : B → Prop := fun y => G (g y)
    (闭[R] P ↔ 闭[R'] P') ∧
    (∀ x₁ x₂, 及[R] x₁ x₂ ↔ 及[R'] (f x₁) (f x₂)) ∧
    (∀ x, 核[守步[R, G]] x ↔ 核[守步[R', G']] (f x)) ∧
    (∀ u₁ u₂, 同[R] u₁ u₂ ↔ 同[R'] (f u₁) (f u₂)) :=
  @Daoli.Native.«码易律不异»

example : ∀ {U : Type u} (H : U → Prop),
    ((∀ x, ¬ H x) → ∀ (P : U → Prop) (x : U), H x → P x) ∧
    ((∃ x₀, H x₀) → ¬ ∀ x, H x → False) :=
  @Daoli.Native.«无实皆可推»

example : ∀ {K C G A B : Type} {M : Becoming.Amounts A}
    {S : Becoming.LinearSystem K C G M}
    {N : Becoming.Amounts B} {ws : List (K × Becoming.Amounts.Additive M N)},
    S.Contradicts ws → «无全合» S.support :=
  @Daoli.Native.«谬证无全合»

example : @Daoli.EN.Core.quotient_blindness_no_exact_cert = @Daoli.Native.«同盲不可两全» := rfl
example : @Daoli.EN.Core.paramIndep_cannot_entail_target = @Daoli.Native.«独不推义» := rfl
example : @Daoli.EN.Core.four_blindnesses_unified = @Daoli.Native.«四盲合一» := rfl
example : @Daoli.EN.Core.symbol_relabeling_preserves_invariants = @Daoli.Native.«码易律不异» := rfl
example : @Daoli.EN.Core.four_gates_against_fake_symbol_systems = @Daoli.Native.«四盾判真伪» := rfl

end DaoliTypePins
"""

PERIPH_TYPE_PINS = r"""
section DaoliPeriphTypePins
open Daoli.NativePeriphery

example : ∀ {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : OperationalSpace.BaseNormSpace V₁} {B₂ : OperationalSpace.BaseNormSpace V₂}
    (Φ : OperationalSpace.OperationalChannel B₁ B₂) (ρ σ : OperationalSpace.State B₁),
    距[B₂](渠[Φ](ρ), 渠[Φ](σ)) ≤ 距[B₁](ρ.val, σ.val) :=
  @Daoli.NativePeriphery.«正渠不增距»

example : @Daoli.EN.Periphery.baseDist_dpi = @Daoli.NativePeriphery.«正渠不增距» := rfl
example : @Daoli.EN.Periphery.dv_gap_eq_kl = @Daoli.NativePeriphery.«险差即熵» := rfl
example : @Daoli.EN.Periphery.quadratic_small_gain_certifies_kernel = @Daoli.NativePeriphery.«小耦环守核» := rfl

end DaoliPeriphTypePins
"""

SYNTH_TYPE_PINS = r"""
section DaoliSynthTypePins
open Daoli.NativeSynthesis

example : ∀ {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ConstructiveSynthesis.APS.PublicGame n A Y) (v₀ : ConstructiveSynthesis.APS.BoxVec n G.bound),
    v₀ ∈ 自复[G, 1] ↔
      ∃ (σ : ConstructiveSynthesis.APS.PublicStrategy G) (V : List Y → ConstructiveSynthesis.APS.BoxVec n G.bound),
        V [] = v₀ ∧ 共衡[G](σ, V) :=
  @Daoli.NativeSynthesis.«自复即共衡»

example : ∀ {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) {α : ℝ}, 0 < α →
    ConstructiveSynthesis.Ville.IsNonnegSupermartingale K M → M [] ≤ 1 →
    ∀ (T : ℕ), 阶率[K, T](穿障[M, 1 / α], []) ≤ α :=
  @Daoli.NativeSynthesis.«正鞅随限误»

example : @Daoli.EN.Synthesis.mem_selfGenSet_iff_ppe = @Daoli.NativeSynthesis.«自复即共衡» := rfl
example : @Daoli.EN.Synthesis.anytime_ville_inequality = @Daoli.NativeSynthesis.«正鞅随限误» := rfl
example : @Daoli.EN.Synthesis.wald_chernoff_lower_bound = @Daoli.NativeSynthesis.«止时下界熵» := rfl

end DaoliSynthTypePins
"""

FILE_SPECS = [
    ("daoli-l2/DaoliNativeKernel.lean", "Daoli.Native", "zero", CORE_TYPE_PINS),
    ("daoli-l2/DaoliNativePeriphery.lean", "Daoli.NativePeriphery", "standard", PERIPH_TYPE_PINS),
    ("daoli-l2/DaoliNativeSynthesis.lean", "Daoli.NativeSynthesis", "standard", SYNTH_TYPE_PINS),
]


def find_lake_cwd() -> Path:
    if (LEAN_DIR / ".lake").is_dir():
        return LEAN_DIR
    # Worktree fallback: locate main repo's shared .lake build cache
    git_dir = REPO_ROOT / ".git"
    if git_dir.is_file():
        txt = git_dir.read_text(encoding="utf-8").strip()
        if txt.startswith("gitdir:"):
            gd = Path(txt.split(":", 1)[1].strip())
            if not gd.is_absolute():
                gd = (REPO_ROOT / gd).resolve()
            common = gd.parent.parent
            cand = common.parent / "experiments/integrated-correction/general-framework/generative-basis/lean"
            if (cand / ".lake").is_dir():
                return cand
    raise RuntimeError(f"Could not locate .lake cache from {LEAN_DIR}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_axioms(stdout: str) -> dict[str, list[str]]:
    res: dict[str, list[str]] = {}
    for m in ZERO_AX_RE.finditer(stdout):
        res[m.group(1)] = []
    for m in DEPS_AX_RE.finditer(stdout):
        raw = m.group(2).strip()
        axs = [x.strip() for x in raw.split(",") if x.strip()]
        res[m.group(1)] = axs
    return res


def run_check(write_receipt: bool) -> int:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    bindings = data.get("native_kernel_bindings", [])
    by_file: dict[str, list[dict]] = {}
    for b in bindings:
        by_file.setdefault(b["split_file"], []).append(b)

    lake_cwd = find_lake_cwd()
    files_report: dict[str, dict] = {}
    errors: list[str] = []

    for rel_path, ns_prefix, expected_profile, pin_snippet in FILE_SPECS:
        fp = LEAN_DIR / rel_path
        if not fp.is_file():
            errors.append(f"Missing Lean source: {rel_path}")
            continue
        src = fp.read_text(encoding="utf-8")
        combined = src + "\n" + pin_snippet
        proc = subprocess.run(
            ["lake", "+leanprover/lean4:v4.30.0-rc2", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=str(lake_cwd),
            input=combined,
            text=True,
            capture_output=True,
        )
        if proc.returncode != 0:
            errors.append(
                f"Lean elaboration/type-pinning failed for {rel_path} (exit {proc.returncode}):\n"
                f"{proc.stdout}\n{proc.stderr}"
            )
            continue
        ax_map = parse_axioms(proc.stdout)
        expected_thms = [b["theorem"] for b in by_file.get(rel_path, [])]
        thm_axioms: dict[str, list[str]] = {}
        for thm in expected_thms:
            fqn = f"{ns_prefix}.«{thm}»"
            if fqn not in ax_map:
                errors.append(f"{rel_path}: Lean emitted no #print axioms receipt for {fqn}")
                continue
            axs = ax_map[fqn]
            thm_axioms[thm] = axs
            if "sorryAx" in axs:
                errors.append(f"{rel_path}: {fqn} depends on sorryAx!")
            if expected_profile == "zero" and axs != []:
                errors.append(f"{rel_path}: {fqn} expected 0 axioms [], got {axs}")
            elif expected_profile == "standard" and not set(axs).issubset(STANDARD_AXIOMS):
                errors.append(f"{rel_path}: {fqn} uses non-standard axioms {axs}")

        files_report[rel_path] = {
            "sha256": sha256_file(fp),
            "namespace": ns_prefix,
            "expected_axiom_profile": expected_profile,
            "theorem_count": len(expected_thms),
            "type_pins_verified": True,
            "warning_as_error": True,
            "axioms": thm_axioms,
        }
        print(f"OK {rel_path}: {len(expected_thms)} theorems elaborated (-DwarningAsError=true), profile={expected_profile}")

    if errors:
        print("FAILED:")
        for e in errors:
            print(" -", e)
        return 1

    receipt = {
        "schema_version": "1.0.0",
        "lean_toolchain": "leanprover/lean4:v4.30.0-rc2",
        "status": "passed",
        "verified_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "total_theorems": sum(v["theorem_count"] for v in files_report.values()),
        "files": files_report,
    }
    if write_receipt:
        RECEIPT_PATH.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote SHA-256 verification receipt: {RECEIPT_PATH}")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Daoli Native Glyph×Math Lean 4 modules")
    parser.add_argument("--write-receipt", action="store_true", help="Write daoli-native-verification.json")
    args = parser.parse_args(argv)
    return run_check(write_receipt=args.write_receipt)


if __name__ == "__main__":
    raise SystemExit(main())
