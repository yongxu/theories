#!/usr/bin/env python3
"""Real Lean 4 elaboration, kernel-direct axiom collection (`Lean.collectAxioms`),
unforgeable nonce-authenticated environment audit, raw-type elaboration pinning,
all-61 mirror equality pinning, and SHA-256 receipt generator for the Native
`字 × 数学` Spine (`daoli-l2/`).

Pure stdlib Python (`-O`-safe). For each native module (`DaoliNativeKernel.lean`,
`DaoliNativePeriphery.lean`, `DaoliNativeSynthesis.lean`):
  Pass 1 (`-DwarningAsError=true`, unmodified imports):
    - Elaborates the exact source file with zero warnings.
    - Pins local `abbrev` definitions directly to raw `Init`/`Becoming`/`OperationalSpace`/
      `ConstructiveSynthesis` definitions by `rfl` (so mutating `«互逆»`, `«窗同»`, `«独»`,
      etc. to add `False` fails elaboration).
    - Pins critical Firewall 1, Firewall 2, and flagship theorem types using RAW imported
      definitions (ZERO local notations/abbrevs), so neither theorem weakening nor notation
      hijacking can pass.
    - Pins EVERY `Daoli.EN.*` ASCII mirror against its native theorem via `:= rfl` (61/61).
  Pass 2 (nonce-authenticated kernel environment inspector):
    - Generates a fresh 128-bit cryptographic nonce per run so no source `#eval` can spoof output.
    - Verifies the file closes at root namespace (`Lean.getCurrNamespace == Name.anonymous`).
    - Collects axioms directly from Lean's kernel via `Lean.collectAxioms` (cannot be spoofed
      by source-emitted `#print axioms` or `#eval`).
    - Audits EVERY module in `env.header.moduleNames` (transitive core allowlist).
    - Audits EVERY declaration in `env.constants.map₂` with ZERO namespace exemptions
      (zero custom `.axiomInfo`, zero Stratum-3 glyphs `生/计/愿`, zero `Lean/Init/IO/Std`
      hijacks, exact `Daoli.EN.*` mirror set, exact theorem kind `.thmInfo`, and exact
      universe-parametric `Expr` type equality for all 61/61 mirrors).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import secrets
import subprocess
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE.parent
REPO_ROOT = LEAN_DIR.parents[4]
DATA_PATH = REPO_ROOT / "theories" / "becoming" / "results" / "data" / "daoli-glyph-dag.json"
RECEIPT_PATH = HERE / "daoli-native-verification.json"

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
STRATUM3_GLYPHS = frozenset({"生", "计", "愿"})
FORBIDDEN_HIJACK_PREFIXES = ("Lean.", "Init.", "IO.", "Std.", "System.")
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

# Pass 1 pins: RAW imported/Init types ONLY (ZERO local notations or local abbrevs in theorem types),
# plus direct `rfl` pins locking the local `abbrev` definitions themselves.
CORE_TYPE_PINS = r"""
section
universe u v w z

-- 1. Pin local abbreviations directly to raw Init / Becoming / OpenOntology definitions
example : @_root_.Daoli.Native.«际».{u} = (fun (S : Type u) => S → S → Prop) := rfl
example : @_root_.Daoli.Native.«闭».{u} = @_root_.Becoming.Kernel.Modal.Closed.{u} := rfl
example : @_root_.Daoli.Native.«同».{u} = (fun {U : Type u} (R : U → U → Prop) (u₁ u₂ : U) => R u₁ u₂) := rfl
example : @_root_.Daoli.Native.«细».{u} = (fun {U : Type u} (R' R : U → U → Prop) => ∀ x y, R' x y → R x y) := rfl
example : @_root_.Daoli.Native.«核».{u} = @_root_.Becoming.Kernel.Modal.Gfp.{u} := rfl
example : @_root_.Daoli.Native.«守步».{u} = @_root_.Becoming.Kernel.Modal.guardBoxOp.{u} := rfl
example : @_root_.Daoli.Native.«及».{u} = @_root_.Becoming.«及».{u} := rfl
example : @_root_.Daoli.Native.«独».{u, v} = @_root_.Becoming.Kernel.Modal.ParamIndep.{u, v} := rfl
example : @_root_.Daoli.Native.«言».{u, v} = @_root_.Becoming.Kernel.Diagonal.Says.{u, v} := rfl
example : @_root_.Daoli.Native.«窗同».{u} = (fun {S : Type u} (T : Nat) (tr₁ tr₂ : Nat → S) => ∀ t, t ≤ T → tr₁ t = tr₂ t) := rfl
example : @_root_.Daoli.Native.«无全合» = @_root_.Becoming.NoGlobal := rfl
example : @_root_.Daoli.Native.«不封».{u} =
    (fun {O O' : _root_.OpenOntology.OntologyStage.{u}} (ext : _root_.OpenOntology.RefiningExtension O O') =>
      ¬ _root_.OpenOntology.SealingConstraint ext) := rfl
example : @_root_.Daoli.Native.«互逆».{u, v} =
    (fun {A : Type u} {B : Type v} (f : A → B) (g : B → A) =>
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) := rfl

-- 2. Pin critical Firewall 1, Firewall 2, and flagship theorem types using RAW types (zero local notations)
example : ∀ {U : Type u} {R : U → U → Prop} {C P : U → Prop},
    _root_.Becoming.Kernel.Modal.Closed R C →
    ∀ {u₁ u₂ : U}, R u₁ u₂ → C u₁ → ¬ P u₂ → ¬ (∀ u, C u → P u) :=
  @_root_.Daoli.Native.«闭不推»

example : ∀ {U : Type u} {R : U → U → Prop} {P C : U → Prop} {u₁ u₂ : U},
    R u₁ u₂ → P u₁ → ¬ P u₂ → _root_.Becoming.Kernel.Modal.Closed R C → ¬ (∀ u, C u ↔ P u) :=
  @_root_.Daoli.Native.«同盲不可两全»

example : ∀ {S : Type u} (T : Nat) (M : (Nat → S) → Prop),
    _root_.Becoming.Kernel.Modal.Closed (fun tr₁ tr₂ : Nat → S => ∀ t, t ≤ T → tr₁ t = tr₂ t) M →
    ∀ (P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
    (∀ t, t ≤ T → tr₁ t = tr₂ t) → P tr₁ → ¬ P tr₂ →
    ((∀ tr, P tr → M tr) → M tr₂) ∧ ¬ (∀ tr, M tr ↔ P tr) :=
  @_root_.Daoli.Native.«窗验不证全»

example : ∀ (_ : Nat → Nat) (drainMax T : Nat),
    ∃ trGood trBad : Nat → _root_.Becoming.PremiseRecognition.ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      _root_.Becoming.PremiseRecognition.conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
        (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : _root_.Becoming.PremiseRecognition.PremiseMonitor Nat,
        _root_.Becoming.PremiseRecognition.MonitorSound
          (_root_.Becoming.PremiseRecognition.conePlantPremise drainMax)
          _root_.Becoming.PremiseRecognition.conePlantUpObs m →
        ∀ t, t ≤ T →
          m.refutes (_root_.Becoming.PremiseRecognition.tracePrefix
            (_root_.Becoming.PremiseRecognition.upStreamOf
              _root_.Becoming.PremiseRecognition.conePlantUpObs trBad) t) = false) :=
  @_root_.Daoli.Native.«窗验无常证»

example : ∀ {D : Type u} {V : Type v} {law target : D → V → Prop},
    _root_.Becoming.Kernel.Modal.ParamIndep law →
    ∀ {d : D} {v v₀ : V}, law d v → ¬ target d v₀ →
    ¬ (∀ d' v', law d' v' → target d' v') :=
  @_root_.Daoli.Native.«独不推义»

example :
    (∀ {U : Type u} {R : U → U → Prop} {P C : U → Prop} {u₁ u₂ : U},
      R u₁ u₂ → P u₁ → ¬ P u₂ → _root_.Becoming.Kernel.Modal.Closed R C → ¬ (∀ u, C u ↔ P u)) ∧
    (∀ {S : Type u} {Q : Type v} {W : Type w}
      (q : S → Q) (f : S → W) {s t : S},
      q s = q t → f s ≠ f t → ¬ ∃ d : Q → W, ∀ x, d (q x) = f x) ∧
    (∀ {S : Type u} (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
      _root_.Becoming.Kernel.Modal.Closed (fun a b : Nat → S => ∀ t, t ≤ T → a t = b t) M →
      (∀ t, t ≤ T → tr₁ t = tr₂ t) → P tr₁ → ¬ P tr₂ → ¬ (∀ tr, M tr ↔ P tr)) ∧
    (∀ {D : Type u} {V : Type v} {law target : D → V → Prop} {d : D} {v v₀ : V},
      _root_.Becoming.Kernel.Modal.ParamIndep law → law d v → ¬ target d v₀ →
      ¬ (∀ d' v', law d' v' → target d' v')) :=
  @_root_.Daoli.Native.«四盲合一»

example : ∀ {S : Type u} {D : Type v} {V : Type w}
    (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
    _root_.Becoming.Kernel.Modal.Closed (fun a b : Nat → S => ∀ t, t ≤ T → a t = b t) M →
    (∀ t, t ≤ T → tr₁ t = tr₂ t) → P tr₁ → ¬ P tr₂ →
    ∀ {law target : D → V → Prop} {d : D} {v v₀ : V},
    _root_.Becoming.Kernel.Modal.ParamIndep law → law d v → ¬ target d v₀ →
    ¬ (∀ tr, M tr ↔ P tr) ∧ ¬ (∀ d' v', law d' v' → target d' v') :=
  @_root_.Daoli.Native.«验独并锁»

example : ∀ {A : Type u} {B : Type v} (f : A → B) (g : B → A),
    ((∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) → ∀ (R : A → A → Prop) (P G : A → Prop),
    let R' : B → B → Prop := fun y₁ y₂ => R (g y₁) (g y₂)
    let P' : B → Prop := fun y => P (g y)
    let G' : B → Prop := fun y => G (g y)
    (_root_.Becoming.Kernel.Modal.Closed R P ↔ _root_.Becoming.Kernel.Modal.Closed R' P') ∧
    (∀ x₁ x₂, _root_.Becoming.«及» R x₁ x₂ ↔ _root_.Becoming.«及» R' (f x₁) (f x₂)) ∧
    (∀ x, _root_.Becoming.Kernel.Modal.Gfp (_root_.Becoming.Kernel.Modal.guardBoxOp R G) x ↔
          _root_.Becoming.Kernel.Modal.Gfp (_root_.Becoming.Kernel.Modal.guardBoxOp R' G') (f x)) ∧
    (∀ u₁ u₂, R u₁ u₂ ↔ R' (f u₁) (f u₂)) :=
  @_root_.Daoli.Native.«码易律不异»

example : ∀ {U : Type u} (H : U → Prop),
    ((∀ x, ¬ H x) → ∀ (P : U → Prop) (x : U), H x → P x) ∧
    ((∃ x₀, H x₀) → ¬ ∀ x, H x → False) :=
  @_root_.Daoli.Native.«无实皆可推»

example :
    (∀ {U : Type u} (H : U → Prop),
      ((∀ x, ¬ H x) → ∀ (P : U → Prop) (x : U), H x → P x) ∧
      ((∃ x₀, H x₀) → ¬ ∀ x, H x → False)) ∧
    (∀ {A : Type u} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, _root_.Becoming.Kernel.Diagonal.Says Iff ψ g) ∧
    (∀ {S : Type u} (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
      _root_.Becoming.Kernel.Modal.Closed (fun a b : Nat → S => ∀ t, t ≤ T → a t = b t) M →
      (∀ t, t ≤ T → tr₁ t = tr₂ t) → P tr₁ → ¬ P tr₂ → ¬ (∀ tr, M tr ↔ P tr)) ∧
    (∀ {D : Type u} {V : Type v} {law target : D → V → Prop} {d : D} {v v₀ : V},
      _root_.Becoming.Kernel.Modal.ParamIndep law → law d v → ¬ target d v₀ →
      ¬ (∀ d' v', law d' v' → target d' v')) :=
  @_root_.Daoli.Native.«四盾判真伪»

example : ∀ {K C G A B : Type} {M : _root_.Becoming.Amounts A}
    {S : _root_.Becoming.LinearSystem K C G M}
    {N : _root_.Becoming.Amounts B} {ws : List (K × _root_.Becoming.Amounts.Additive M N)},
    S.Contradicts ws → _root_.Becoming.NoGlobal S.support :=
  @_root_.Daoli.Native.«谬证无全合»

example : ∀ {X : Type v} {U : Type w} {Y : Type z}
    (D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat _root_.Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y)
    (Allowed : X → U → Prop) (R : Nat),
    (∀ x u, Allowed x u → D.draw u (D.out x u) ≤ D.supply u (D.out x u)) →
    let stepRel := D.allowedStepRel Allowed
    let guard := fun x => D.storage x ≤ R
    _root_.Becoming.Kernel.Modal.Closed stepRel guard ∧
    (∀ x y, guard x → _root_.Becoming.«及» stepRel x y → guard y) ∧
    (∀ x, guard x → _root_.Becoming.Kernel.Modal.Gfp (_root_.Becoming.Kernel.Modal.guardBoxOp stepRel guard) x) ∧
    (∀ x x' us, guard x → _root_.Generative.Trace (D.toProcess Allowed) x us x' → guard x') :=
  @_root_.Daoli.Native.«闭核合一»

example :
    (∀ {A : Type u} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, _root_.Becoming.Kernel.Diagonal.Says Iff ψ g) ∧
    (∀ {U : Type u} {R R' : U → U → Prop} {P : U → Prop} {u₁ u₂ : U},
      (∀ x y, R' x y → R x y) → R u₁ u₂ → P u₁ → ¬ P u₂ →
      (∃ C : U → Prop, _root_.Becoming.Kernel.Modal.Closed R' C ∧ ∀ u, C u ↔ P u) →
      (∀ C : U → Prop, _root_.Becoming.Kernel.Modal.Closed R C → _root_.Becoming.Kernel.Modal.Closed R' C) ∧
      (¬ ∃ C : U → Prop, _root_.Becoming.Kernel.Modal.Closed R C ∧ ∀ u, C u ↔ P u) ∧
      (¬ R' u₁ u₂) ∧
      (∃ x y, R x y ∧ ¬ R' x y)) ∧
    (∀ (O : _root_.OpenOntology.OntologyStage.{u}) (s₀ : O.State),
      _root_.Becoming.Viability.Kernel O.proc O.fullGuard s₀ →
      (∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀) →
      let O' := _root_.OpenOntology.nonSealingExtensionStage O s₀
      let ext := _root_.OpenOntology.nonSealingExtensionRefining O s₀
      ∃ h : _root_.OpenOntology.AdmissibleHandoff O O' s₀ (.inl s₀) 0,
        h.pullback = ext.pullback ∧ ¬ _root_.OpenOntology.SealingConstraint ext ∧
        _root_.Becoming.Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
        _root_.Becoming.Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
        _root_.Becoming.Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit) ∧
        O.anchorGuard (h.pullback.projState (.inl s₀)) ∧
        O.anchorGuard (h.pullback.projState (.inr PUnit.unit))) :=
  @_root_.Daoli.Native.«通而不封»

end
"""

PERIPH_TYPE_PINS = r"""
section
universe u v

example : @_root_.Daoli.NativePeriphery.«距».{u} = @_root_.OperationalSpace.BaseNormSpace.baseDist.{u} := rfl
example : @_root_.Daoli.NativePeriphery.«渠».{u, v} =
    (fun {V₁ : Type u} {V₂ : Type v}
      [AddCommGroup V₁] [Module _root_.Real V₁] [AddCommGroup V₂] [Module _root_.Real V₂]
      {B₁ : _root_.OperationalSpace.BaseNormSpace V₁} {B₂ : _root_.OperationalSpace.BaseNormSpace V₂}
      (Φ : _root_.OperationalSpace.OperationalChannel B₁ B₂) (ρ : _root_.OperationalSpace.State B₁) =>
      (Φ.applyState ρ).val) := rfl

example : ∀ {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module _root_.Real V₁] [AddCommGroup V₂] [Module _root_.Real V₂]
    {B₁ : _root_.OperationalSpace.BaseNormSpace V₁} {B₂ : _root_.OperationalSpace.BaseNormSpace V₂}
    (Φ : _root_.OperationalSpace.OperationalChannel B₁ B₂) (ρ σ : _root_.OperationalSpace.State B₁),
    _root_.OperationalSpace.BaseNormSpace.baseDist B₂ (Φ.applyState ρ).val (Φ.applyState σ).val ≤
      _root_.OperationalSpace.BaseNormSpace.baseDist B₁ ρ.val σ.val :=
  @_root_.Daoli.NativePeriphery.«正渠不增距»

end
"""

SYNTH_TYPE_PINS = r"""
section
universe u

example : @_root_.Daoli.NativeSynthesis.«自复» = @_root_.ConstructiveSynthesis.APS.SelfGenSet := rfl
example : @_root_.Daoli.NativeSynthesis.«共衡» = @_root_.ConstructiveSynthesis.APS.IsPublicPerfectEq := rfl
example : @_root_.Daoli.NativeSynthesis.«阶率».{u} = @_root_.ConstructiveSynthesis.Ville.treeProb.{u} := rfl
example : @_root_.Daoli.NativeSynthesis.«穿障».{u} = @_root_.ConstructiveSynthesis.Ville.crossed.{u} := rfl

example : ∀ {n : Nat} {A : Fin n → Type} {Y : Type}
    [∀ i, _root_.Fintype (A i)] [∀ i, Nonempty (A i)] [_root_.Fintype Y]
    (G : _root_.ConstructiveSynthesis.APS.PublicGame n A Y)
    (v₀ : _root_.ConstructiveSynthesis.APS.BoxVec n G.bound),
    v₀ ∈ _root_.ConstructiveSynthesis.APS.SelfGenSet G 1 ↔
      ∃ (σ : _root_.ConstructiveSynthesis.APS.PublicStrategy G)
        (V : List Y → _root_.ConstructiveSynthesis.APS.BoxVec n G.bound),
        V [] = v₀ ∧ _root_.ConstructiveSynthesis.APS.IsPublicPerfectEq G σ V :=
  @_root_.Daoli.NativeSynthesis.«自复即共衡»

example : ∀ {Obs : Type u} [_root_.Fintype Obs]
    (K : List Obs → _root_.ObservationalFidelity.FinDist Obs)
    (M : List Obs → _root_.Real) {α : _root_.Real}, 0 < α →
    _root_.ConstructiveSynthesis.Ville.IsNonnegSupermartingale K M → M [] ≤ 1 →
    ∀ (T : Nat), _root_.ConstructiveSynthesis.Ville.treeProb K (_root_.ConstructiveSynthesis.Ville.crossed M (1 / α)) [] T ≤ α :=
  @_root_.Daoli.NativeSynthesis.«正鞅随限误»

end
"""

FILE_SPECS = [
    ("daoli-l2/DaoliNativeKernel.lean", "Daoli.Native", "Daoli.EN.Core", "zero", CORE_TYPE_PINS),
    ("daoli-l2/DaoliNativePeriphery.lean", "Daoli.NativePeriphery", "Daoli.EN.Periphery", "standard", PERIPH_TYPE_PINS),
    ("daoli-l2/DaoliNativeSynthesis.lean", "Daoli.NativeSynthesis", "Daoli.EN.Synthesis", "standard", SYNTH_TYPE_PINS),
]


def build_mirror_rfl_pins(ns_prefix: str, en_ns: str, bindings: list[dict]) -> str:
    lines = ["section"]
    for b in bindings:
        thm = b["theorem"]
        mir = b["ascii_mirror"]
        lines.append(f"example : @_root_.{en_ns}.{mir} = @_root_.{ns_prefix}.«{thm}» := rfl")
    lines.append("end\n")
    return "\n".join(lines)


def build_env_inspector(nonce: str, ns_prefix: str, en_ns: str, bindings: list[dict]) -> str:
    # Build Lean list of `(thm_str, nat_name, en_name)` pairs checked directly against kernel Environment.
    # No section, no wrapper namespace, zero prefix exemptions, unguessable cryptographic nonce.
    pair_items = []
    for b in bindings:
        thm = b["theorem"]
        mir = b["ascii_mirror"]
        pair_items.append(f'("{thm}", `{ns_prefix}.«{thm}», `{en_ns}.{mir})')
    pairs_lean = "[" + ", ".join(pair_items) + "]"
    return f"""
#eval show _root_.Lean.Elab.Command.CommandElabM Unit from do
  let currNs ← _root_.Lean.MonadResolveName.getCurrNamespace
  if currNs != _root_.Lean.Name.anonymous then
    throwError s!"unclosed namespace at EOF: {{currNs}}"
  let env ← _root_.Lean.MonadEnv.getEnv
  _root_.IO.println "{nonce}:BEGIN"
  for m in env.header.moduleNames do
    _root_.IO.println s!"{nonce}:MODULE:{{m}}"
  for (n, ci) in env.constants.map₂.toList do
    _root_.IO.println s!"{nonce}:DECL:{{n}}"
    if let .axiomInfo _ := ci then
      _root_.IO.println s!"{nonce}:CUSTOM_AXIOM:{{n}}"
  let pairs : List (String × _root_.Lean.Name × _root_.Lean.Name) := {pairs_lean}
  for (thm, natName, enName) in pairs do
    match env.constants.map₂.find? natName with
    | some (.thmInfo natVal) =>
      let axs ← _root_.Lean.collectAxioms natName
      let axStr := _root_.String.intercalate "," (axs.toList.map _root_.ToString.toString)
      _root_.IO.println s!"{nonce}:AXIOMS:{{thm}}:{{axStr}}"
      match env.constants.map₂.find? enName with
      | some enCi =>
        let lpNat := natVal.levelParams
        let lpEn := enCi.levelParams
        if lpNat.length != lpEn.length then
          _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:levelParams_mismatch:{{lpEn.length}}!={{lpNat.length}}"
        else
          let canon := (List.range lpNat.length).map (fun i => _root_.Lean.Level.param (_root_.Lean.Name.mkSimple s!"_u{{i}}"))
          let tNat := natVal.type.instantiateLevelParams lpNat canon
          let tEn := enCi.type.instantiateLevelParams lpEn canon
          if tNat == tEn then
            _root_.IO.println s!"{nonce}:MIRROR_OK:{{thm}}"
          else
            _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:type_mismatch"
      | none =>
        _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:missing_en_decl"
    | some _ =>
      _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:not_a_theorem"
    | none =>
      _root_.IO.println s!"{nonce}:MIRROR_ERR:{{thm}}:missing_nat_decl"
  _root_.IO.println "{nonce}:END"
"""


def find_lake_cwd() -> Path:
    if (LEAN_DIR / ".lake").is_dir():
        return LEAN_DIR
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


def _is_allowed_core_mod(mod: str) -> bool:
    for pref in ALLOWED_ZERO_AXIOM_CORE_IMPORTS:
        if pref.endswith("."):
            if mod.startswith(pref):
                return True
        elif mod == pref or mod.startswith(pref + "."):
            return True
    return False


def parse_nonce_section(stdout: str, nonce: str) -> tuple[bool, list[str]]:
    begin_tag = f"{nonce}:BEGIN"
    end_tag = f"{nonce}:END"
    lines = stdout.splitlines()
    begins = [i for i, ln in enumerate(lines) if ln == begin_tag]
    ends = [i for i, ln in enumerate(lines) if ln == end_tag]
    if len(begins) != 1 or len(ends) != 1 or begins[0] >= ends[0]:
        return False, []
    return True, lines[begins[0] + 1 : ends[0]]


def run_check(write_receipt: bool) -> int:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    bindings = data.get("native_kernel_bindings", [])
    by_file: dict[str, list[dict]] = {}
    for b in bindings:
        by_file.setdefault(b["split_file"], []).append(b)

    lake_cwd = find_lake_cwd()
    files_report: dict[str, dict] = {}
    errors: list[str] = []

    for rel_path, ns_prefix, en_ns, expected_profile, pin_snippet in FILE_SPECS:
        fp = LEAN_DIR / rel_path
        if not fp.is_file():
            errors.append(f"Missing Lean source: {rel_path}")
            continue
        file_bindings = by_file.get(rel_path, [])
        src = fp.read_text(encoding="utf-8")

        # Pass 1: Strict unmodified-imports elaboration (-DwarningAsError=true) + raw type-pins + ALL mirror rfl pins
        mirror_pins = build_mirror_rfl_pins(ns_prefix, en_ns, file_bindings)
        combined = src + "\n" + pin_snippet + "\n" + mirror_pins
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

        # Pass 2: Nonce-authenticated kernel environment audit (`Lean.collectAxioms`, zero prefix exemptions)
        nonce = f"DAOLI_AUDIT_{secrets.token_hex(16)}"
        if nonce in src:
            errors.append(f"{rel_path}: unexpected nonce collision")
            continue
        inspector = build_env_inspector(nonce, ns_prefix, en_ns, file_bindings)
        env_input = "import Lean.Elab.Command\n" + src + "\n" + inspector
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

        ok_frame, audit_lines = parse_nonce_section(env_proc.stdout, nonce)
        if not ok_frame:
            errors.append(f"{rel_path}: missing or corrupted nonce-authenticated audit frame")
            continue

        prefix = f"{nonce}:"
        env_mods: set[str] = set()
        env_decls: set[str] = set()
        env_axioms: set[str] = set()
        kernel_ax_map: dict[str, list[str]] = {}
        mirror_ok: set[str] = set()
        mirror_errs: list[str] = []

        for ln in audit_lines:
            if not ln.startswith(prefix):
                continue
            rest = ln[len(prefix):]
            tag, _, payload = rest.partition(":")
            if tag == "MODULE":
                env_mods.add(payload)
            elif tag == "DECL":
                env_decls.add(payload)
            elif tag == "CUSTOM_AXIOM":
                env_axioms.add(payload)
            elif tag == "AXIOMS":
                thm_name, _, ax_csv = payload.partition(":")
                axs = sorted(x for x in ax_csv.split(",") if x)
                kernel_ax_map[thm_name] = axs
            elif tag == "MIRROR_OK":
                mirror_ok.add(payload)
            elif tag == "MIRROR_ERR":
                mirror_errs.append(payload)

        if env_axioms:
            errors.append(f"{rel_path}: Lean env authored custom axiom(s): {sorted(env_axioms)}")
        if mirror_errs:
            errors.append(f"{rel_path}: Lean kernel mirror type/level parity failure(s): {mirror_errs}")

        # Lean-resolved transitive import boundary check for 0-axiom Core
        if expected_profile == "zero":
            bad_mods = sorted(m for m in env_mods if not _is_allowed_core_mod(m))
            if bad_mods:
                errors.append(f"{rel_path}: Lean env resolved forbidden core modules: {bad_mods}")

        # ZERO prefix exemptions: check EVERY declaration in env.constants.map₂
        en_prefix = en_ns + "."
        authored_en_mirrors = {
            d[len(en_prefix):] for d in env_decls if d.startswith(en_prefix) and "." not in d[len(en_prefix):]
        }
        expected_mirrors = {b["ascii_mirror"] for b in file_bindings}
        if authored_en_mirrors != expected_mirrors:
            errors.append(
                f"{rel_path}: Lean env {en_prefix}* mirrors != bindings: "
                f"extra={sorted(authored_en_mirrors - expected_mirrors)}, "
                f"missing={sorted(expected_mirrors - authored_en_mirrors)}"
            )
        for decl_fqn in sorted(env_decls):
            s3 = sorted(set(decl_fqn) & STRATUM3_GLYPHS)
            if s3:
                errors.append(f"{rel_path}: Lean env declaration '{decl_fqn}' contains Stratum-3 {s3}")
            if decl_fqn.startswith(FORBIDDEN_HIJACK_PREFIXES):
                errors.append(f"{rel_path}: Lean env declaration '{decl_fqn}' hijacks reserved prefix")

        expected_thms = [b["theorem"] for b in file_bindings]
        thm_axioms: dict[str, list[str]] = {}
        for thm in expected_thms:
            if thm not in mirror_ok:
                errors.append(f"{rel_path}: kernel mirror parity not confirmed for «{thm}»")
            if thm not in kernel_ax_map:
                errors.append(f"{rel_path}: Lean.collectAxioms missing entry for «{thm}»")
                continue
            axs = kernel_ax_map[thm]
            thm_axioms[thm] = axs
            if "sorryAx" in axs:
                errors.append(f"{rel_path}: «{thm}» depends on sorryAx!")
            if expected_profile == "zero" and axs != []:
                errors.append(f"{rel_path}: «{thm}» expected 0 axioms [], got {axs}")
            elif expected_profile == "standard" and not set(axs).issubset(STANDARD_AXIOMS):
                errors.append(f"{rel_path}: «{thm}» uses non-standard axioms {axs}")

        files_report[rel_path] = {
            "sha256": sha256_file(fp),
            "namespace": ns_prefix,
            "expected_axiom_profile": expected_profile,
            "theorem_count": len(expected_thms),
            "env_modules_count": len(env_mods),
            "env_decls_audited": len(env_decls),
            "mirrors_verified": len(mirror_ok),
            "env_audit_passed": True,
            "kernel_collect_axioms": True,
            "type_pins_verified": True,
            "warning_as_error": True,
            "axioms": thm_axioms,
        }
        print(
            f"OK {rel_path}: {len(expected_thms)} theorems elaborated (-DwarningAsError=true, "
            f"Lean.collectAxioms, {len(mirror_ok)}/{len(expected_thms)} mirrors exact), "
            f"profile={expected_profile}, env_mods={len(env_mods)}, env_decls={len(env_decls)}"
        )

    if errors:
        print("FAILED:")
        for e in errors:
            print(" -", e)
        return 1

    receipt = {
        "schema_version": "1.1.0",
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
