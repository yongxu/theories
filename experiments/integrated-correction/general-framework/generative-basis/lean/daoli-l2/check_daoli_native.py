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
STRATUM3_GLYPHS = frozenset({"生", "计", "愿"})
ALLOWED_ZERO_AXIOM_CORE_IMPORTS = (
    "Becoming.",
    "Becoming",
    "GenerativeCore",
    "Depletion",
    "RelationalRenewal",
    "InquirySufficiency",
    "ScaleIrreducibility.Core",
    "GenerativeViability.Core",
    "OpenOntology.Core",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "Init",
    "Std",
    "Lean",
)

ZERO_AX_RE = re.compile(r"^'([^']+)' does not depend on any axioms$", re.MULTILINE)
DEPS_AX_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", re.MULTILINE)
ENV_MOD_RE = re.compile(r"^ENV_MODULE:(.+)$", re.MULTILINE)
ENV_DECL_RE = re.compile(r"^ENV_DECL:(.+)$", re.MULTILINE)
ENV_AXIOM_RE = re.compile(r"^ENV_AXIOM:(.+)$", re.MULTILINE)

LEAN_ENV_INSPECTOR = r"""
section DaoliEnvAudit
open Lean in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  for m in env.header.moduleNames do
    IO.println s!"ENV_MODULE:{m}"
  for (n, ci) in env.constants.map₂.toList do
    IO.println s!"ENV_DECL:{n}"
    if let .axiomInfo _ := ci then
      IO.println s!"ENV_AXIOM:{n}"
end DaoliEnvAudit
"""

# Elaborated type-pinning checks appended to Lean stdin so weakening ANY firewall/flagship
# theorem (e.g., replacing `«窗验无常证»`, `«验独并锁»`, or `«四盾判真伪»` with `True`) fails real Lean elaboration.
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

example :
    (∀ {U : Type u} {R : «际» U} {P C : U → Prop} {u₁ u₂ : U},
      同[R] u₁ u₂ → P u₁ → ¬ P u₂ → 闭[R] C → ¬ (∀ u, C u ↔ P u)) ∧
    (∀ {S : Type u} {Q : Type v} {W : Type w}
      (q : S → Q) (f : S → W) {s t : S},
      q s = q t → f s ≠ f t → ¬ ∃ d : Q → W, ∀ x, d (q x) = f x) ∧
    (∀ {S : Type u} (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
      闭[«窗同» T] M → 窗同[T] tr₁ tr₂ → P tr₁ → ¬ P tr₂ → ¬ (∀ tr, M tr ↔ P tr)) ∧
    (∀ {D : Type u} {V : Type v} {«律» «义» : D → V → Prop} {d : D} {v v₀ : V},
      独[«律»] → «律» d v → ¬ «义» d v₀ → ¬ (∀ d' v', «律» d' v' → «义» d' v')) :=
  @Daoli.Native.«四盲合一»

example : ∀ {S : Type u} {D : Type v} {V : Type w}
    (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
    闭[«窗同» T] M → 窗同[T] tr₁ tr₂ → P tr₁ → ¬ P tr₂ →
    ∀ {«律» «义» : D → V → Prop} {d : D} {v v₀ : V},
    独[«律»] → «律» d v → ¬ «义» d v₀ →
    ¬ (∀ tr, M tr ↔ P tr) ∧ ¬ (∀ d' v', «律» d' v' → «义» d' v') :=
  @Daoli.Native.«验独并锁»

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

example :
    (∀ {U : Type u} (H : U → Prop),
      ((∀ x, ¬ H x) → ∀ (P : U → Prop) (x : U), H x → P x) ∧
      ((∃ x₀, H x₀) → ¬ ∀ x, H x → False)) ∧
    (∀ {A : Type u} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, 言[Iff, ψ] g) ∧
    (∀ {S : Type u} (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
      闭[«窗同» T] M → 窗同[T] tr₁ tr₂ → P tr₁ → ¬ P tr₂ → ¬ (∀ tr, M tr ↔ P tr)) ∧
    (∀ {D : Type u} {V : Type v} {«律» «义» : D → V → Prop} {d : D} {v v₀ : V},
      独[«律»] → «律» d v → ¬ «义» d v₀ → ¬ (∀ d' v', «律» d' v' → «义» d' v')) :=
  @Daoli.Native.«四盾判真伪»

example : ∀ {K C G A B : Type} {M : Becoming.Amounts A}
    {S : Becoming.LinearSystem K C G M}
    {N : Becoming.Amounts B} {ws : List (K × Becoming.Amounts.Additive M N)},
    S.Contradicts ws → «无全合» S.support :=
  @Daoli.Native.«谬证无全合»

example : ∀ {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y)
    (Allowed : X → U → Prop) (R : Nat),
    (∀ x u, Allowed x u → 耗[D](u, D.out x u) ≤ 补[D](u, D.out x u)) →
    let stepRel := D.allowedStepRel Allowed
    let guard := fun x => 储[D](x) ≤ R
    闭[stepRel] guard ∧
    (∀ x y, guard x → 及[stepRel] x y → guard y) ∧
    (∀ x, guard x → 核[守步[stepRel, guard]] x) ∧
    (∀ x x' us, guard x → Generative.Trace (D.toProcess Allowed) x us x' → guard x') :=
  @Daoli.Native.«闭核合一»

example :
    (∀ {A : Type u} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, 言[Iff, ψ] g) ∧
    (∀ {U : Type u} {R R' : «际» U} {P : U → Prop} {u₁ u₂ : U},
      细[R', R] → 同[R] u₁ u₂ → P u₁ → ¬ P u₂ →
      (∃ C : U → Prop, 闭[R'] C ∧ ∀ u, C u ↔ P u) →
      (∀ C : U → Prop, 闭[R] C → 闭[R'] C) ∧
      (¬ ∃ C : U → Prop, 闭[R] C ∧ ∀ u, C u ↔ P u) ∧
      (¬ 同[R'] u₁ u₂) ∧
      (∃ x y, 同[R] x y ∧ ¬ 同[R'] x y)) ∧
    (∀ (O : OpenOntology.OntologyStage.{u}) (s₀ : O.State),
      Becoming.Viability.Kernel O.proc O.fullGuard s₀ →
      (∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀) →
      let O' := OpenOntology.nonSealingExtensionStage O s₀
      let ext := OpenOntology.nonSealingExtensionRefining O s₀
      ∃ h : OpenOntology.AdmissibleHandoff O O' s₀ (.inl s₀) 0,
        h.pullback = ext.pullback ∧ 不封[ext] ∧
        Becoming.Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
        Becoming.Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
        Becoming.Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit) ∧
        O.anchorGuard (h.pullback.projState (.inl s₀)) ∧
        O.anchorGuard (h.pullback.projState (.inr PUnit.unit))) :=
  @Daoli.Native.«通而不封»

example : @Daoli.EN.Core.quotient_blindness_no_exact_cert = @Daoli.Native.«同盲不可两全» := rfl
example : @Daoli.EN.Core.paramIndep_cannot_entail_target = @Daoli.Native.«独不推义» := rfl
example : @Daoli.EN.Core.four_blindnesses_unified = @Daoli.Native.«四盲合一» := rfl
example : @Daoli.EN.Core.dual_firewall_joint_lock = @Daoli.Native.«验独并锁» := rfl
example : @Daoli.EN.Core.symbol_relabeling_preserves_invariants = @Daoli.Native.«码易律不异» := rfl
example : @Daoli.EN.Core.coherent_yet_unsealed = @Daoli.Native.«通而不封» := rfl
example : @Daoli.EN.Core.four_gates_against_fake_symbol_systems = @Daoli.Native.«四盾判真伪» := rfl
example : @Daoli.EN.Core.closed_gfp_dissipative_unification = @Daoli.Native.«闭核合一» := rfl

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


def _is_allowed_core_mod(mod: str) -> bool:
    for pref in ALLOWED_ZERO_AXIOM_CORE_IMPORTS:
        if pref.endswith("."):
            if mod.startswith(pref):
                return True
        elif mod == pref or mod.startswith(pref + "."):
            return True
    return False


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
        # Pass 1: Strict unmodified-imports elaboration (-DwarningAsError=true) + type-pinning + #print axioms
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

        # Pass 2: Lean-resolved environment audit (module import graph, all declarations, zero custom axioms)
        env_input = "import Lean.Elab.Command\n" + src + "\n" + LEAN_ENV_INSPECTOR
        env_proc = subprocess.run(
            ["lake", "+leanprover/lean4:v4.30.0-rc2", "env", "lean", "--stdin"],
            cwd=str(lake_cwd),
            input=env_input,
            text=True,
            capture_output=True,
        )
        if env_proc.returncode != 0:
            errors.append(
                f"Lean environment audit failed for {rel_path} (exit {env_proc.returncode}):\n"
                f"{env_proc.stdout}\n{env_proc.stderr}"
            )
            continue
        env_mods = sorted(set(ENV_MOD_RE.findall(env_proc.stdout)))
        env_decls = sorted(set(ENV_DECL_RE.findall(env_proc.stdout)))
        env_axioms = sorted(set(ENV_AXIOM_RE.findall(env_proc.stdout)))

        if env_axioms:
            errors.append(f"{rel_path}: Lean env authored custom axiom(s): {env_axioms}")

        # Lean-resolved transitive import boundary check for 0-axiom Core
        if expected_profile == "zero":
            bad_mods = [m for m in env_mods if not _is_allowed_core_mod(m)]
            if bad_mods:
                errors.append(f"{rel_path}: Lean env resolved forbidden core modules: {bad_mods}")

        # Lean-resolved declaration audit: zero Stratum-3 glyphs in ANY authored declaration (even qualified/private)
        # and exact mirror parity in Daoli.EN.*
        en_ns = {
            "Daoli.Native": "Daoli.EN.Core.",
            "Daoli.NativePeriphery": "Daoli.EN.Periphery.",
            "Daoli.NativeSynthesis": "Daoli.EN.Synthesis.",
        }[ns_prefix]
        authored_en_mirrors = {
            d[len(en_ns):] for d in env_decls if d.startswith(en_ns) and "." not in d[len(en_ns):]
        }
        expected_mirrors = {b["ascii_mirror"] for b in by_file.get(rel_path, [])}
        if authored_en_mirrors != expected_mirrors:
            errors.append(
                f"{rel_path}: Lean env {en_ns}* mirrors != bindings: "
                f"extra={sorted(authored_en_mirrors - expected_mirrors)}, "
                f"missing={sorted(expected_mirrors - authored_en_mirrors)}"
            )
        for decl_fqn in env_decls:
            if decl_fqn.startswith(("DaoliTypePins", "DaoliPeriphTypePins", "DaoliSynthTypePins", "DaoliEnvAudit")):
                continue
            s3 = sorted(set(decl_fqn) & STRATUM3_GLYPHS)
            if s3:
                errors.append(f"{rel_path}: Lean env declaration '{decl_fqn}' contains Stratum-3 {s3}")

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
            "env_modules_count": len(env_mods),
            "env_decls_audited": len(env_decls),
            "env_audit_passed": True,
            "type_pins_verified": True,
            "warning_as_error": True,
            "axioms": thm_axioms,
        }
        print(
            f"OK {rel_path}: {len(expected_thms)} theorems elaborated (-DwarningAsError=true), "
            f"profile={expected_profile}, env_mods={len(env_mods)}, env_decls={len(env_decls)}"
        )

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
