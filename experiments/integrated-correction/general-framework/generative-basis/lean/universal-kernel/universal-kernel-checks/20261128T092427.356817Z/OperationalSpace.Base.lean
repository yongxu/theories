import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Becoming.Frame
import Becoming.Viability
import Becoming.Significance

/-!
# Core Kernel II — Operational State-Effect Space & Base-Norm Foundations (`OperationalSpace.Base`)

AI-written (Wave 1, Core Kernel II, 28 November 2026). Defines the substrate-universal
operational base-norm geometry sitting directly above `0`-axiom `L0` (`Becoming.Frame`,
`Becoming.Viability`) and `Becoming.Significance` (with zero upward imports into
`UniversalKernel.*`, `ObservationalFidelity`, or `QuantumOperatorLayer`), unifying classical
probability (`L2`) and finite-dimensional quantum operator algebra (`L3`) as sister models:

1. **Tier 0b Real Process, Distinguishability, Contractive Tubes & Firewall:**
   `detProcess`, `AdmissibleMap`, `Distinguishability`, `realOrderedScale`,
   `Distinguishability.toQuasiDist`, `IsNonExpansiveDPI`, `IsContractiveMap`, `dpi_id`,
   `dpi_comp`, `dpi_iter`, `contractive_iter`, `ContractiveTube` (with `toScaleTube`,
   `toViabilityInvariant`, `toViabilityCertificate`, `certifies_kernel`), and
   `MetaethicalFirewallWitness` / `metaethical_firewall_universal`.
2. **Base-Norm Spaces (`BaseNormSpace`):**
   Ordered real vector space `(V, Pos, unit)` with a generating positive cone and a
   positive-nonnegative linear unit functional (`unit : V →ₗ[ℝ] ℝ`), defining the intrinsic
   split base-norm `baseNorm x := sInf { unit p + unit q | p, q ∈ Pos, x = p - q }` and
   normalized operational distance `baseDist x y := (1 / 2) * baseNorm (x - y)` (embedding
   directly into `0`-axiom `Becoming.Viability.QuasiDist` via `baseDist_toQuasiDist`).
3. **States & Convex Contraction (`State`, `mixState`, `baseDist_mixState_le`):**
   Normalized positive states (`unit val = 1`) closed under convex mixing
   `mixState lam h0 h1 ρ σ` (`(1 - lam) • ρ + lam • σ`), contracting `baseDist` by `(1 - lam)`.
4. **Separation vs. Strict Cone Positivity (`IsSeparated`, `strict_pos_not_implies_separated`):**
   Explicit `ℝ × ℝ` counterexample showing that strict positivity of `unit` on nonzero cone
   elements does NOT imply base-norm separation (`baseNorm x = 0 → x = 0`).
5. **Operational Channels & Universal Base-Norm DPI (`OperationalChannel`, `baseNorm_dpi`, `baseDist_dpi`):**
   Positive unit-preserving linear maps obey `baseNorm (Φ.map x) ≤ baseNorm x` and
   `baseDist (Φ.applyState ρ).val (Φ.applyState σ).val ≤ baseDist ρ.val σ.val` in 5 lines,
   eliminating spectral/Cholesky detours across all models.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, and depend only on Lean's three
standard axioms via Mathlib.
-/

namespace OperationalSpace

universe u v w

/-! ## Section 1: Tier 0b Real Process, Distinguishability, Contractive Tubes & Firewall -/

/-- Deterministic discrete transition process induced by a state endomap `step : S → S`
(`L0` `Becoming.detProcess`). -/
abbrev detProcess {S : Type u} (step : S → S) : Generative.Process S Unit :=
  Becoming.detProcess step

/-- Typed operational map `S → T` whose carrier types encode state admissibility
(`L0` `Becoming.AdmissibleMap`). -/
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

/-- Identity maps obey non-expansive DPI on every `Distinguishability` (`L0` `dpi_scale_id`). -/
theorem dpi_id {S : Type u} (dS : Distinguishability S) :
    IsNonExpansiveDPI dS dS (AdmissibleMap.id S) :=
  Becoming.Viability.dpi_scale_id dS.toQuasiDist

/-- Composition of two non-expansive DPI maps preserves non-expansive DPI (`L0` `dpi_scale_comp`). -/
theorem dpi_comp {S : Type u} {T : Type v} {W : Type w}
    {dS : Distinguishability S} {dT : Distinguishability T} {dW : Distinguishability W}
    {g : AdmissibleMap T W} {f : AdmissibleMap S T}
    (hg : IsNonExpansiveDPI dT dW g) (hf : IsNonExpansiveDPI dS dT f) :
    IsNonExpansiveDPI dS dW (g.comp f) :=
  Becoming.Viability.dpi_scale_comp
    (dS := dS.toQuasiDist) (dT := dT.toQuasiDist) (dW := dW.toQuasiDist) hg hf

/-- `Becoming.Viability.iterMap` coincides pointwise with `Nat.iterate`. -/
theorem iterMap_eq_iterate {S : Type u} (g : S → S) :
    ∀ (n : ℕ) (x : S), Becoming.Viability.iterMap g n x = Nat.iterate g n x
  | 0, _ => rfl
  | n + 1, x => iterMap_eq_iterate g n (g x)

/-- `n`-step iteration of a non-expansive self-map preserves non-expansiveness (`L0` `dpi_scale_iter`). -/
theorem dpi_iter {S : Type u} {dS : Distinguishability S}
    {f : AdmissibleMap S S} (hf : IsNonExpansiveDPI dS dS f) :
    ∀ (n : ℕ) (x y : S),
      dS.dist (Nat.iterate f.apply n x) (Nat.iterate f.apply n y) ≤ dS.dist x y := by
  intro n x y
  rw [← iterMap_eq_iterate f.apply n x, ← iterMap_eq_iterate f.apply n y]
  exact Becoming.Viability.dpi_scale_iter (dS := dS.toQuasiDist) hf n x y

/-- `n`-step iteration of an `α`-contractive self-map scales distinguishability by `α ^ n`. -/
theorem contractive_iter {S : Type u} {dS : Distinguishability S}
    {f : AdmissibleMap S S} {α : ℝ} (hα : 0 ≤ α)
    (hf : IsContractiveMap dS dS α f) :
    ∀ (n : ℕ) (x y : S),
      dS.dist (Nat.iterate f.apply n x) (Nat.iterate f.apply n y) ≤ α ^ n * dS.dist x y
  | 0, x, y => by simp
  | n + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc
      dS.dist (f.apply (Nat.iterate f.apply n x)) (f.apply (Nat.iterate f.apply n y))
          ≤ α * dS.dist (Nat.iterate f.apply n x) (Nat.iterate f.apply n y) := hf _ _
      _ ≤ α * (α ^ n * dS.dist x y) := mul_le_mul_of_nonneg_left (contractive_iter hα hf n x y) hα
      _ = (α * α ^ n) * dS.dist x y := (mul_assoc _ _ _).symm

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

/-- Every real `ContractiveTube` instantiates `0`-axiom `Becoming.Viability.ScaleTube`
with linear gain `α * r`. -/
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

/-- Closed metric band `{s | dist s (ref s) ≤ radius}` of a `ContractiveTube`. -/
def ContractiveTube.tubeSet {S : Type u} (T : ContractiveTube S) (s : S) : Prop :=
  T.metric.dist s (T.ref s) ≤ T.radius

/-- The contractive tube band is an inductive invariant of `detProcess T.step`
(`L0` `ScaleTube.toViabilityInvariant`). -/
theorem ContractiveTube.toViabilityInvariant {S : Type u} (T : ContractiveTube S) :
    Becoming.Invariant (detProcess T.step) T.tubeSet :=
  T.toScaleTube.toViabilityInvariant

/-- Constructive `Becoming.Viability.Certificate` built directly via `L0`
`ScaleTube.toViabilityCertificate`. -/
theorem ContractiveTube.toViabilityCertificate {S : Type u} (T : ContractiveTube S) :
    Becoming.Viability.Certificate (detProcess T.step) T.viable T.tubeSet :=
  T.toScaleTube.toViabilityCertificate

/-- Every state in `T.tubeSet` belongs to the eternal `Becoming.Viability.Kernel`
(`L0` `ScaleTube.certifies_kernel`). -/
theorem ContractiveTube.certifies_kernel {S : Type u} (T : ContractiveTube S)
    {s : S} (hs : T.tubeSet s) :
    Becoming.Viability.Kernel (detProcess T.step) T.viable s :=
  T.toScaleTube.certifies_kernel hs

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

/-- **Standalone Metaethical Firewall (`metaethical_firewall_universal`):**
Any inhabited descriptive/viability law `w.Law w.d` fails to entail `Becoming.Unrestricted sig`
universally across evaluations (`Becoming.dynamicsLaw_cannot_entail_unrestricted`), together with
the witness's explicit adverse evaluation falsifying `Becoming.Unrestricted`. -/
theorem metaethical_firewall_universal {Pos F D : Type}
    (w : MetaethicalFirewallWitness Pos F D) :
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  ⟨fun entails =>
     Becoming.dynamicsLaw_cannot_entail_unrestricted w.holds w.p w.f
       (fun d' h sig => entails d' sig h),
   w.notUnrestricted⟩

/-! ## Section 2: Base-Norm Spaces & Intrinsic Split Base-Norm -/

/-- Operational base-norm space on a real vector space `V`: a convex generating positive cone
`Pos` paired with a linear unit functional `unit : V →ₗ[ℝ] ℝ` nonnegative on `Pos`. -/
structure BaseNormSpace (V : Type u) [AddCommGroup V] [Module ℝ V] where
  Pos : V → Prop
  pos_zero : Pos 0
  pos_add : ∀ {x y : V}, Pos x → Pos y → Pos (x + y)
  pos_smul : ∀ {c : ℝ} {x : V}, 0 ≤ c → Pos x → Pos (c • x)
  generating : ∀ x : V, ∃ p q : V, Pos p ∧ Pos q ∧ x = p - q
  unit : V →ₗ[ℝ] ℝ
  unit_nonneg : ∀ {x : V}, Pos x → 0 ≤ unit x

/-- Set of total unit weights `unit p + unit q` over all positive decompositions `x = p - q`. -/
def BaseNormSpace.splitSet {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : Set ℝ :=
  { r : ℝ | ∃ p q : V, B.Pos p ∧ B.Pos q ∧ x = p - q ∧ r = B.unit p + B.unit q }

/-- Intrinsic operational base-norm `baseNorm x := sInf { unit p + unit q | p, q ∈ Pos, x = p - q }`.
Unifies classical `L¹` norm (`2 * tvDist`) and Hermitian split trace norm (`2 * traceDist`). -/
noncomputable def BaseNormSpace.baseNorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : ℝ :=
  sInf (B.splitSet x)

theorem BaseNormSpace.splitSet_nonempty {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : (B.splitSet x).Nonempty := by
  obtain ⟨p, q, hp, hq, hEq⟩ := B.generating x
  exact ⟨B.unit p + B.unit q, p, q, hp, hq, hEq, rfl⟩

theorem BaseNormSpace.splitSet_bddBelow {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : BddBelow (B.splitSet x) := by
  refine ⟨0, ?_⟩
  rintro r ⟨p, q, hp, hq, _, rfl⟩
  exact add_nonneg (B.unit_nonneg hp) (B.unit_nonneg hq)

theorem BaseNormSpace.baseNorm_nonneg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : 0 ≤ B.baseNorm x :=
  le_csInf (B.splitSet_nonempty x) fun _ ⟨_, _, hp, hq, _, hr⟩ =>
    hr ▸ add_nonneg (B.unit_nonneg hp) (B.unit_nonneg hq)

theorem BaseNormSpace.baseNorm_le_of_split {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {x p q : V} (hp : B.Pos p) (hq : B.Pos q) (hEq : x = p - q) :
    B.baseNorm x ≤ B.unit p + B.unit q :=
  csInf_le (B.splitSet_bddBelow x) ⟨p, q, hp, hq, hEq, rfl⟩

theorem BaseNormSpace.le_baseNorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {x : V} {a : ℝ}
    (h : ∀ p q : V, B.Pos p → B.Pos q → x = p - q → a ≤ B.unit p + B.unit q) :
    a ≤ B.baseNorm x :=
  le_csInf (B.splitSet_nonempty x) fun _ ⟨p, q, hp, hq, hEq, hr⟩ =>
    hr ▸ h p q hp hq hEq

theorem BaseNormSpace.baseNorm_zero {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : B.baseNorm 0 = 0 := by
  apply le_antisymm _ (B.baseNorm_nonneg 0)
  have h := B.baseNorm_le_of_split B.pos_zero B.pos_zero (sub_zero (0 : V)).symm
  simpa using h

theorem BaseNormSpace.abs_unit_le_baseNorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : |B.unit x| ≤ B.baseNorm x := by
  refine B.le_baseNorm fun p q hp hq hEq => ?_
  rw [hEq, map_sub]
  have hp0 : 0 ≤ B.unit p := B.unit_nonneg hp
  have hq0 : 0 ≤ B.unit q := B.unit_nonneg hq
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp0, abs_of_nonneg hq0])

theorem BaseNormSpace.baseNorm_of_pos {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {x : V} (hx : B.Pos x) : B.baseNorm x = B.unit x := by
  apply le_antisymm
  · have h := B.baseNorm_le_of_split hx B.pos_zero (sub_zero x).symm
    simpa using h
  · have h := B.abs_unit_le_baseNorm x
    rwa [abs_of_nonneg (B.unit_nonneg hx)] at h

theorem BaseNormSpace.baseNorm_neg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : B.baseNorm (-x) = B.baseNorm x := by
  unfold BaseNormSpace.baseNorm
  congr 1
  ext r
  constructor <;> rintro ⟨p, q, hp, hq, hEq, hr⟩
  · refine ⟨q, p, hq, hp, ?_, ?_⟩
    · rw [← neg_neg x, hEq, neg_sub]
    · linarith
  · refine ⟨q, p, hq, hp, ?_, ?_⟩
    · rw [hEq, neg_sub]
    · linarith

theorem BaseNormSpace.baseNorm_add_le {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) : B.baseNorm (x + y) ≤ B.baseNorm x + B.baseNorm y := by
  have h1 : ∀ r₁ ∈ B.splitSet x, B.baseNorm (x + y) - B.baseNorm y ≤ r₁ := by
    rintro r₁ ⟨p₁, q₁, hp₁, hq₁, hEq₁, rfl⟩
    have h2 : ∀ r₂ ∈ B.splitSet y, B.baseNorm (x + y) - (B.unit p₁ + B.unit q₁) ≤ r₂ := by
      rintro r₂ ⟨p₂, q₂, hp₂, hq₂, hEq₂, rfl⟩
      have hle := B.baseNorm_le_of_split (x := x + y) (B.pos_add hp₁ hp₂) (B.pos_add hq₁ hq₂)
        (by rw [hEq₁, hEq₂, sub_add_sub_comm])
      rw [map_add, map_add] at hle
      linarith
    have hleY : B.baseNorm (x + y) - (B.unit p₁ + B.unit q₁) ≤ B.baseNorm y :=
      le_csInf (B.splitSet_nonempty y) h2
    linarith
  have hleX : B.baseNorm (x + y) - B.baseNorm y ≤ B.baseNorm x :=
    le_csInf (B.splitSet_nonempty x) h1
  linarith

theorem BaseNormSpace.baseNorm_sub_le {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) : B.baseNorm (x - y) ≤ B.baseNorm x + B.baseNorm y := by
  rw [sub_eq_add_neg, ← B.baseNorm_neg y]
  exact B.baseNorm_add_le x (-y)

theorem BaseNormSpace.baseNorm_smul_nonneg_le {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {c : ℝ} (hc : 0 ≤ c) (x : V) :
    B.baseNorm (c • x) ≤ c * B.baseNorm x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [B.baseNorm_zero]
  · have hinv : c⁻¹ * B.baseNorm (c • x) ≤ B.baseNorm x := by
      refine B.le_baseNorm fun p q hp hq hEq => ?_
      have hsplit : c • x = c • p - c • q := by rw [hEq, smul_sub]
      have hle := B.baseNorm_le_of_split (B.pos_smul hc hp) (B.pos_smul hc hq) hsplit
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_add] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc)
      rwa [inv_mul_cancel_left₀ (ne_of_gt hcpos)] at hmul
    have hmul := mul_le_mul_of_nonneg_left hinv hc
    rwa [mul_inv_cancel_left₀ (ne_of_gt hcpos)] at hmul

theorem BaseNormSpace.baseNorm_smul_nonneg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {c : ℝ} (hc : 0 ≤ c) (x : V) :
    B.baseNorm (c • x) = c * B.baseNorm x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [B.baseNorm_zero]
  · apply le_antisymm (B.baseNorm_smul_nonneg_le hc x)
    have hback := B.baseNorm_smul_nonneg_le (inv_nonneg.mpr hc) (c • x)
    rw [inv_smul_smul₀ (ne_of_gt hcpos)] at hback
    have hmul := mul_le_mul_of_nonneg_left hback hc
    rwa [mul_inv_cancel_left₀ (ne_of_gt hcpos)] at hmul

theorem BaseNormSpace.baseNorm_smul {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (c : ℝ) (x : V) :
    B.baseNorm (c • x) = |c| * B.baseNorm x := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, B.baseNorm_smul_nonneg hc]
  · rw [abs_of_nonpos hc]
    have hneg : c • x = -((-c) • x) := by rw [neg_smul, neg_neg]
    rw [hneg, B.baseNorm_neg, B.baseNorm_smul_nonneg (neg_nonneg.mpr hc)]

/-! ## Section 3: Normalized States, Base Distance & Convex Contraction -/

/-- Normalized operational state: an element of `Pos` with `unit val = 1`. -/
structure State {V : Type u} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) where
  val : V
  pos : B.Pos val
  unit_one : B.unit val = 1

theorem State.ext {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    {ρ σ : State B} (h : ρ.val = σ.val) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

/-- Convex mixture `(1 - lam) • ρ + lam • σ` of two operational states for `lam ∈ [0, 1]`.
Mixing with anchor `σ₀` (`ρ ↦ mixState lam h0 h1 ρ σ₀`) contracts `baseDist` by `(1 - lam)`. -/
def mixState {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ σ : State B) : State B where
  val := (1 - lam) • ρ.val + lam • σ.val
  pos := B.pos_add (B.pos_smul (sub_nonneg.mpr h1) ρ.pos) (B.pos_smul h0 σ.pos)
  unit_one := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ρ.unit_one, σ.unit_one]
    ring

theorem mixState_val {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ σ : State B) :
    (mixState lam h0 h1 ρ σ).val = (1 - lam) • ρ.val + lam • σ.val :=
  rfl

/-- Normalized operational base-norm pseudometric `baseDist x y := (1 / 2) * baseNorm (x - y)`. -/
noncomputable def BaseNormSpace.baseDist {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) : ℝ :=
  (1 / 2 : ℝ) * B.baseNorm (x - y)

theorem BaseNormSpace.baseDist_nonneg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) : 0 ≤ B.baseDist x y :=
  mul_nonneg (by norm_num) (B.baseNorm_nonneg (x - y))

theorem BaseNormSpace.baseDist_self {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : B.baseDist x x = 0 := by
  simp [BaseNormSpace.baseDist, B.baseNorm_zero]

theorem BaseNormSpace.baseDist_symm {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) : B.baseDist x y = B.baseDist y x := by
  unfold BaseNormSpace.baseDist
  rw [← neg_sub y x, B.baseNorm_neg]

theorem BaseNormSpace.baseDist_triangle {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y z : V) :
    B.baseDist x z ≤ B.baseDist x y + B.baseDist y z := by
  unfold BaseNormSpace.baseDist
  have hsub : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
  rw [hsub]
  have hadd := B.baseNorm_add_le (x - y) (y - z)
  linarith

/-- Vector-level `Distinguishability` induced by `B.baseDist`. -/
noncomputable def BaseNormSpace.toDistinguishability {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : Distinguishability V where
  dist := B.baseDist
  dist_nonneg := B.baseDist_nonneg
  dist_self := B.baseDist_self
  dist_symm := B.baseDist_symm
  dist_triangle := B.baseDist_triangle

/-- Embedding `B.baseDist` directly into `0`-axiom `Becoming.Viability.QuasiDist` over `realOrderedScale`. -/
noncomputable def BaseNormSpace.baseDist_toQuasiDist {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : Becoming.Viability.QuasiDist realOrderedScale V :=
  B.toDistinguishability.toQuasiDist

/-- State-level `Distinguishability` on `State B` induced by `B.baseDist`. -/
noncomputable def BaseNormSpace.stateDistinguishability {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : Distinguishability (State B) where
  dist := fun ρ σ => B.baseDist ρ.val σ.val
  dist_nonneg := fun ρ σ => B.baseDist_nonneg ρ.val σ.val
  dist_self := fun ρ => B.baseDist_self ρ.val
  dist_symm := fun ρ σ => B.baseDist_symm ρ.val σ.val
  dist_triangle := fun ρ τ σ => B.baseDist_triangle ρ.val τ.val σ.val

/-- Exact scaling of `baseDist` under convex mixing with a shared anchor `σ₀`. -/
theorem baseDist_mixState_eq {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ σ σ₀ : State B) :
    B.baseDist (mixState lam h0 h1 ρ σ₀).val (mixState lam h0 h1 σ σ₀).val =
      (1 - lam) * B.baseDist ρ.val σ.val := by
  unfold BaseNormSpace.baseDist
  have hdiff : (mixState lam h0 h1 ρ σ₀).val - (mixState lam h0 h1 σ σ₀).val =
      (1 - lam) • (ρ.val - σ.val) := by
    rw [mixState_val, mixState_val, add_sub_add_right_eq_sub, smul_sub]
  rw [hdiff, B.baseNorm_smul_nonneg (sub_nonneg.mpr h1)]
  ring

/-- **Universal Contraction of Convex Mixing (`baseDist_mixState_le`):**
Mixing any two states with a common anchor `σ₀` at weight `lam ∈ [0, 1]` contracts operational
base distance by `(1 - lam)`. -/
theorem baseDist_mixState_le {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ σ σ₀ : State B) :
    B.baseDist (mixState lam h0 h1 ρ σ₀).val (mixState lam h0 h1 σ σ₀).val ≤
      (1 - lam) * B.baseDist ρ.val σ.val :=
  le_of_eq (baseDist_mixState_eq lam h0 h1 ρ σ σ₀)

/-- Joint convexity of `baseDist` under convex mixing of pairs of states. -/
theorem baseDist_mixState_pair_le {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ₁ ρ₂ σ₁ σ₂ : State B) :
    B.baseDist (mixState lam h0 h1 ρ₁ σ₁).val (mixState lam h0 h1 ρ₂ σ₂).val ≤
      (1 - lam) * B.baseDist ρ₁.val ρ₂.val + lam * B.baseDist σ₁.val σ₂.val := by
  unfold BaseNormSpace.baseDist
  have hdiff : (mixState lam h0 h1 ρ₁ σ₁).val - (mixState lam h0 h1 ρ₂ σ₂).val =
      (1 - lam) • (ρ₁.val - ρ₂.val) + lam • (σ₁.val - σ₂.val) := by
    rw [mixState_val, mixState_val, add_sub_add_comm, smul_sub, smul_sub]
  rw [hdiff]
  have hle := B.baseNorm_add_le ((1 - lam) • (ρ₁.val - ρ₂.val)) (lam • (σ₁.val - σ₂.val))
  rw [B.baseNorm_smul_nonneg (sub_nonneg.mpr h1), B.baseNorm_smul_nonneg h0] at hle
  linarith

/-- Doeblin / anchor mixing `ρ ↦ mixState lam h0 h1 ρ σ₀` is `(1 - lam)`-contractive in `stateDistinguishability`. -/
theorem mixState_isContractiveMap {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (σ₀ : State B) :
    IsContractiveMap B.stateDistinguishability B.stateDistinguishability (1 - lam)
      ⟨fun ρ => mixState lam h0 h1 ρ σ₀⟩ :=
  fun ρ σ => baseDist_mixState_le lam h0 h1 ρ σ σ₀

/-! ## Section 4: Separation Predicate & Strict-Positivity Non-Degeneracy Counterexample -/

/-- A `BaseNormSpace` is separated when `baseNorm` is a true norm (not merely a seminorm). -/
def BaseNormSpace.IsSeparated {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : Prop :=
  ∀ x : V, B.baseNorm x = 0 → x = 0

/-- Explicit counterexample on `ℝ × ℝ` with open upper half-plane cone plus origin
`Pos (x, y) := (x = 0 ∧ y = 0) ∨ 0 < y` and `unit (x, y) := y`. -/
def nonSeparatedCounterexample : BaseNormSpace (ℝ × ℝ) where
  Pos := fun v => (v.1 = 0 ∧ v.2 = 0) ∨ 0 < v.2
  pos_zero := Or.inl ⟨rfl, rfl⟩
  pos_add := by
    intro x y hx hy
    rcases hx with ⟨hx1, hx2⟩ | hx2
    · rcases hy with ⟨hy1, hy2⟩ | hy2
      · exact Or.inl ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
      · exact Or.inr (by simp [hx2, hy2])
    · rcases hy with ⟨_, hy2⟩ | hy2
      · exact Or.inr (by simp [hx2, hy2])
      · exact Or.inr (add_pos hx2 hy2)
  pos_smul := by
    intro c x hc hx
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · exact Or.inl ⟨by simp, by simp⟩
    · rcases hx with ⟨hx1, hx2⟩ | hx2
      · exact Or.inl ⟨by simp [hx1], by simp [hx2]⟩
      · exact Or.inr (mul_pos hcpos hx2)
  generating := by
    intro v
    refine ⟨(v.1, v.2 + (|v.2| + 1)), (0, |v.2| + 1), ?_, ?_, ?_⟩
    · exact Or.inr (by linarith [neg_abs_le v.2])
    · exact Or.inr (by linarith [abs_nonneg v.2])
    · ext <;> simp
  unit := LinearMap.snd ℝ ℝ ℝ
  unit_nonneg := by
    intro v hv
    rcases hv with ⟨_, hv2⟩ | hv2
    · simp [hv2]
    · exact le_of_lt hv2

/-- **Non-Degeneracy Separation Counterexample (`strict_pos_not_implies_separated`):**
Strict positivity of `unit` on every nonzero cone element (`∀ v, Pos v → v ≠ 0 → 0 < unit v`)
does NOT entail base-norm separation: on `nonSeparatedCounterexample`, `(1, 0) ≠ 0` yet
`(1, 0) = (1, ε) - (0, ε)` for all `ε > 0`, forcing `baseNorm (1, 0) = 0`. -/
theorem strict_pos_not_implies_separated :
    ∃ B : BaseNormSpace (ℝ × ℝ),
      (∀ v : ℝ × ℝ, B.Pos v → v ≠ 0 → 0 < B.unit v) ∧ ¬ B.IsSeparated := by
  refine ⟨nonSeparatedCounterexample, ?_, ?_⟩
  · intro v hv hne
    rcases hv with ⟨h1, h2⟩ | h2
    · exfalso
      apply hne
      exact Prod.ext h1 h2
    · exact h2
  · intro hSep
    have hnorm0 : nonSeparatedCounterexample.baseNorm (1, 0) = 0 := by
      have hnonneg : 0 ≤ nonSeparatedCounterexample.baseNorm (1, 0) :=
        nonSeparatedCounterexample.baseNorm_nonneg (1, 0)
      by_contra hne0
      have hpos : 0 < nonSeparatedCounterexample.baseNorm (1, 0) :=
        lt_of_le_of_ne hnonneg (Ne.symm hne0)
      let ε : ℝ := nonSeparatedCounterexample.baseNorm (1, 0) / 4
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hp : nonSeparatedCounterexample.Pos (1, ε) := Or.inr hε
      have hq : nonSeparatedCounterexample.Pos (0, ε) := Or.inr hε
      have hEq : ((1 : ℝ), (0 : ℝ)) = (1, ε) - (0, ε) := by ext <;> simp
      have hle := nonSeparatedCounterexample.baseNorm_le_of_split hp hq hEq
      have hunit : nonSeparatedCounterexample.unit (1, ε) +
          nonSeparatedCounterexample.unit (0, ε) = 2 * ε := by
        change ε + ε = 2 * ε
        ring
      rw [hunit] at hle
      dsimp [ε] at hle
      linarith
    have heq0 : ((1 : ℝ), (0 : ℝ)) = (0, 0) := hSep (1, 0) hnorm0
    have h10 : (1 : ℝ) = 0 := congrArg Prod.fst heq0
    norm_num at h10

/-! ## Section 5: Operational Channels & Universal 5-Line Base-Norm DPI -/

/-- Operational channel between base-norm spaces: a linear map preserving the positive cone and unit. -/
structure OperationalChannel {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (B₁ : BaseNormSpace V₁) (B₂ : BaseNormSpace V₂) where
  map : V₁ →ₗ[ℝ] V₂
  maps_pos : ∀ {x : V₁}, B₁.Pos x → B₂.Pos (map x)
  preserves_unit : ∀ x : V₁, B₂.unit (map x) = B₁.unit x

/-- Identity operational channel on `B`. -/
def OperationalChannel.id {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : OperationalChannel B B where
  map := LinearMap.id
  maps_pos := fun h => h
  preserves_unit := fun _ => rfl

/-- Sequential composition of operational channels. -/
def OperationalChannel.comp {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₃] [Module ℝ V₃]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₃ : BaseNormSpace V₃}
    (Ψ : OperationalChannel B₂ B₃) (Φ : OperationalChannel B₁ B₂) :
    OperationalChannel B₁ B₃ where
  map := Ψ.map.comp Φ.map
  maps_pos := fun h => Ψ.maps_pos (Φ.maps_pos h)
  preserves_unit := fun x => (Ψ.preserves_unit (Φ.map x)).trans (Φ.preserves_unit x)

/-- Action of an operational channel on normalized states. -/
def OperationalChannel.applyState {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : OperationalChannel B₁ B₂) (ρ : State B₁) : State B₂ where
  val := Φ.map ρ.val
  pos := Φ.maps_pos ρ.pos
  unit_one := (Φ.preserves_unit ρ.val).trans ρ.unit_one

/-- View an `OperationalChannel` as a typed `AdmissibleMap` on normalized states. -/
def OperationalChannel.toAdmissibleMap {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : OperationalChannel B₁ B₂) : AdmissibleMap (State B₁) (State B₂) :=
  ⟨Φ.applyState⟩

/-- **Universal Base-Norm Data Processing Inequality (`OperationalChannel.baseNorm_dpi`):**
Every positive unit-preserving linear map is non-expansive in the intrinsic split base-norm
across all classical, quantum, and general operational models. -/
theorem OperationalChannel.baseNorm_dpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : OperationalChannel B₁ B₂) (x : V₁) :
    B₂.baseNorm (Φ.map x) ≤ B₁.baseNorm x := by
  refine B₁.le_baseNorm fun p q hp hq hEq => ?_
  have hmap : Φ.map x = Φ.map p - Φ.map q := by rw [hEq, map_sub]
  have hle := B₂.baseNorm_le_of_split (Φ.maps_pos hp) (Φ.maps_pos hq) hmap
  simpa [Φ.preserves_unit p, Φ.preserves_unit q] using hle

/-- Vector-level operational distance DPI for every `OperationalChannel`. -/
theorem OperationalChannel.baseDist_vec_dpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : OperationalChannel B₁ B₂) (x y : V₁) :
    B₂.baseDist (Φ.map x) (Φ.map y) ≤ B₁.baseDist x y := by
  unfold BaseNormSpace.baseDist
  rw [← map_sub]
  exact mul_le_mul_of_nonneg_left (Φ.baseNorm_dpi (x - y)) (by norm_num)

/-- **Universal State-Distance DPI (`OperationalChannel.baseDist_dpi`):**
Every operational channel contracts `baseDist` between normalized states. -/
theorem OperationalChannel.baseDist_dpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : OperationalChannel B₁ B₂) (ρ σ : State B₁) :
    B₂.baseDist (Φ.applyState ρ).val (Φ.applyState σ).val ≤ B₁.baseDist ρ.val σ.val :=
  Φ.baseDist_vec_dpi ρ.val σ.val

/-- Every operational channel satisfies Tier 0b `IsNonExpansiveDPI` on `stateDistinguishability`. -/
theorem OperationalChannel.isNonExpansiveDPI {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : OperationalChannel B₁ B₂) :
    IsNonExpansiveDPI B₁.stateDistinguishability B₂.stateDistinguishability Φ.toAdmissibleMap :=
  fun ρ σ => Φ.baseDist_dpi ρ σ

end OperationalSpace
