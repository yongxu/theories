import Mathlib.Data.Real.Basic
import Becoming.Frame
import Becoming.Viability
import Becoming.Significance

/-!
# Universal Process Kernel — Base Interfaces (`UniversalKernel.Base`)

AI-written (Phase C2 + ECW1 Downward Inversion, 27 November 2026). Defines Tier 0b
substrate-independent operational interfaces sitting directly on `0`-axiom `L0`
(`Becoming.Frame`, `Becoming.Viability`) plus `Becoming.Significance` and `Mathlib.Data.Real.Basic`
(with zero upward imports into `SeamLoop`, `MasterSpine`, `ObservationalFidelity`, `AlignmentReals`,
or `QuantumOperatorLayer`):

* `detProcess` & `AdmissibleMap S T`: direct aliases to `0`-axiom `L0` (`Becoming.detProcess`,
  `Becoming.AdmissibleMap`).
* `Distinguishability S` & `realOrderedScale` / `Distinguishability.toQuasiDist`: real-valued
  pseudometrics embedded directly into `0`-axiom `Becoming.Viability.QuasiDist`.
* `IsNonExpansiveDPI` / `IsContractiveMap`: typed data-processing monotonicity (`coeff ≤ 1`)
  kept strictly distinct from strict contraction (`0 ≤ α < 1`).
* `ContractiveTube S` & `ContractiveTube.toScaleTube`: embeds real `(α, ε)` contractive tubes
  directly into `0`-axiom `Becoming.Viability.ScaleTube` (`gain := fun r => T.α * r`).
* `MetaethicalFirewallWitness`: inhabited descriptive state + explicit adverse evaluation
  falsifying `Becoming.Unrestricted`, grounded in `Becoming.dynamicsLaw_cannot_entail_unrestricted`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, or `native_decide`, and depend only on Lean's three standard axioms via Mathlib.
-/

namespace UniversalKernel

universe u v w

/-- Deterministic discrete transition process induced by a state endomap `step : S → S` (`L0` `Becoming.detProcess`). -/
abbrev detProcess {S : Type u} (step : S → S) : Generative.Process S Unit :=
  Becoming.detProcess step

/-- Typed operational map `S → T` whose carrier types encode state admissibility (`L0` `Becoming.AdmissibleMap`). -/
abbrev AdmissibleMap (S : Type u) (T : Type v) :=
  Becoming.AdmissibleMap S T

/-- Identity admissible map on any carrier `S` (`L0` `Becoming.AdmissibleMap.id`). -/
abbrev AdmissibleMap.id (S : Type u) : AdmissibleMap S S :=
  Becoming.AdmissibleMap.id S

/-- Sequential composition of typed admissible maps `S → T → W` (`L0` `Becoming.AdmissibleMap.comp`). -/
abbrev AdmissibleMap.comp {S : Type u} {T : Type v} {W : Type w}
    (g : AdmissibleMap T W) (f : AdmissibleMap S T) : AdmissibleMap S W :=
  Becoming.AdmissibleMap.comp g f

/-- Real-valued distinguishability pseudometric on carrier states `S`. -/
structure Distinguishability (S : Type u) where
  dist : S → S → ℝ
  dist_nonneg : ∀ x y, 0 ≤ dist x y
  dist_self : ∀ x, dist x x = 0
  dist_symm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- Canonical `OrderedScale ℝ` embedding real-valued metrics into `0`-axiom `L0` (`Becoming.Viability`). -/
noncomputable def realOrderedScale : Becoming.Viability.OrderedScale ℝ where
  zero := 0
  add := (· + ·)
  le := (· ≤ ·)
  le_refl := fun _ => le_rfl
  le_trans := fun h1 h2 => le_trans h1 h2
  zero_add := zero_add
  add_zero := add_zero
  add_le_add := fun h1 h2 => add_le_add h1 h2

/-- Every real `Distinguishability` pseudometric embeds as an `L0` `QuasiDist` over `realOrderedScale`. -/
noncomputable def Distinguishability.toQuasiDist {S : Type u} (dS : Distinguishability S) :
    Becoming.Viability.QuasiDist realOrderedScale S where
  d := dS.dist
  refl := dS.dist_self
  tri := dS.dist_triangle

/-- Non-expansive Data Processing Inequality (`coeff ≤ 1`) across typed carriers `S → T`. -/
def IsNonExpansiveDPI {S : Type u} {T : Type v}
    (dS : Distinguishability S) (dT : Distinguishability T)
    (f : AdmissibleMap S T) : Prop :=
  ∀ x y, dT.dist (f.apply x) (f.apply y) ≤ dS.dist x y

/-- Contractive distinguishability bound with explicit rate `α : ℝ`. -/
def IsContractiveMap {S : Type u} {T : Type v}
    (dS : Distinguishability S) (dT : Distinguishability T)
    (α : ℝ) (f : AdmissibleMap S T) : Prop :=
  ∀ x y, dT.dist (f.apply x) (f.apply y) ≤ α * dS.dist x y

/-- Real-valued contractive tube around reference map `ref : S → S` with guard `viable : S → Prop`.
Requires `0 ≤ α < 1`, excursion `ε ≥ 0`, closedness `α * radius + ε ≤ radius`, step
contraction relative to `ref`, and tube soundness inside `viable`. -/
structure ContractiveTube (S : Type u) where
  metric : Distinguishability S
  step : S → S
  ref : S → S
  viable : S → Prop
  α : ℝ
  ε : ℝ
  radius : ℝ
  hAlphaNonneg : 0 ≤ α
  hAlphaLtOne : α < 1
  hEpsNonneg : 0 ≤ ε
  hRadiusClosed : α * radius + ε ≤ radius
  hStepContract : ∀ s,
    metric.dist (step s) (ref (step s)) ≤ α * metric.dist s (ref s) + ε
  hTubeSound : ∀ s, metric.dist s (ref s) ≤ radius → viable s

/-- Every real `ContractiveTube` instantiates `0`-axiom `Becoming.Viability.ScaleTube` with linear gain `α * r`. -/
noncomputable def ContractiveTube.toScaleTube {S : Type u} (T : ContractiveTube S) :
    Becoming.Viability.ScaleTube realOrderedScale S where
  metric := T.metric.toQuasiDist
  step := T.step
  ref := T.ref
  viable := T.viable
  gain := fun r => T.α * r
  ε := T.ε
  radius := T.radius
  gain_mono := fun h => mul_le_mul_of_nonneg_left h T.hAlphaNonneg
  radius_closed := T.hRadiusClosed
  step_contract := T.hStepContract
  tube_sound := T.hTubeSound

/-- Standalone witness pairing an inhabited descriptive law (`Law d`) with an explicit
admissible evaluation `adverseEval` falsifying `Becoming.Unrestricted`. -/
structure MetaethicalFirewallWitness (Pos F D : Type) where
  Law : D → Prop
  d : D
  holds : Law d
  p : Pos
  f : F
  adverseEval : Pos → Nat → F → Prop
  notUnrestricted : ¬ Becoming.Unrestricted adverseEval

end UniversalKernel
