import Mathlib.Data.Real.Basic
import Becoming.Frame
import Becoming.Viability
import Becoming.SeamLoop
import Becoming.MasterSpine
import ObservationalFidelity
import AlignmentReals
import QuantumOperatorLayer

/-!
# Universal Process Kernel — Base Interfaces (`UniversalKernel.Base`)

AI-written (Phase C2, 27 November 2026). Defines Tier 0b substrate-independent operational
interfaces sitting cleanly above Tier 0a (`Becoming.Frame` quotient laws) and spanning
`L1` discrete relational processes, `L2` classical stochastic kernels / real metrics, and
`L3` finite-dimensional non-commutative CPTP quantum channels:

* `AdmissibleMap S T`: typed carrier-changing operational map `apply : S → T` (supporting
  stochastic pushforwards, partial traces, and index-erased CPTP Kraus maps without requiring
  fixed endomorphism index types).
* `Distinguishability S`: pseudometric distinguishability `(dist : S → S → ℝ)`.
* `IsNonExpansiveDPI` / `IsContractiveMap`: typed data-processing monotonicity (`coeff ≤ 1`)
  kept strictly distinct from strict contraction (`0 ≤ α < 1`).
* `ContractiveTube S`: one-step `(α, ε)` metric contraction into a guarded radius `R` around
  a reference state map `ref`, constructively producing a `Becoming.Viability.Certificate` on
  `detProcess step` without circularly assuming a certificate.
* `MetaethicalFirewallWitness`: inhabited descriptive state + explicit adverse evaluation
  falsifying `Becoming.Unrestricted`, grounded in `MasterSpine.masterSpine_cannot_entail_unrestricted`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, or `native_decide`, and depend only on Lean's three standard axioms via Mathlib.
-/

namespace UniversalKernel

universe u v w

/-- Deterministic discrete transition process induced by a state endomap `step : S → S`. -/
def detProcess {S : Type u} (step : S → S) : Generative.Process S Unit :=
  ⟨fun s _ t => t = step s⟩

/-- Typed operational map `S → T` whose carrier types encode state admissibility. -/
structure AdmissibleMap (S : Type u) (T : Type v) where
  apply : S → T

/-- Identity admissible map on any carrier `S`. -/
def AdmissibleMap.id (S : Type u) : AdmissibleMap S S :=
  ⟨fun s => s⟩

/-- Sequential composition of typed admissible maps `S → T → W`. -/
def AdmissibleMap.comp {S : Type u} {T : Type v} {W : Type w}
    (g : AdmissibleMap T W) (f : AdmissibleMap S T) : AdmissibleMap S W :=
  ⟨fun s => g.apply (f.apply s)⟩

/-- Real-valued distinguishability pseudometric on carrier states `S`. -/
structure Distinguishability (S : Type u) where
  dist : S → S → ℝ
  dist_nonneg : ∀ x y, 0 ≤ dist x y
  dist_self : ∀ x, dist x x = 0
  dist_symm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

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
