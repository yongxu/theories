import Dao.Analysis.Probability.Divergences
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Finite comparison of experiments

**Main theorem.** `dominatesIff`: experiment `P` dominates `Q` for every decision rule and utility iff `Q` factors as `compKernel P K` for some garbling kernel `K`.

The comparison theorem through `dominatesIff` is ported from
`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/ObservationalChannels/BlackwellEquivalence.lean`
(through `blackwell_equivalence_iff`). It now uses the same
`FinKernel` as `Dao.Analysis.Decision.ActionValue`. Outcomes may be randomized.
The comparison is simultaneous in every state for each rule and utility.
No prior or particular utility is fixed.
-/

namespace Dao.Analysis.Decision.Blackwell

open Dao.Analysis.Probability.Divergences

/-- Expected utility of decision rule `δ : FinKernel Y A` under experiment `P : FinKernel Θ Y`
and utility `u : Θ → A → ℝ` at state `θ : Θ`. -/
noncomputable def expected {Θ Y A : Type} [Fintype Y] [Fintype A]
    (P : FinKernel Θ Y) (δ : FinKernel Y A) (u : Θ → A → ℝ) (θ : Θ) : ℝ :=
  ∑ a : A, (compKernel P δ θ).w a * u θ a

/-- Identity Markov kernel sending each observation `z` to the Dirac law at `z`. -/
noncomputable def identity (Z : Type) [Fintype Z] : FinKernel Z Z :=
  fun z => diracDist z

/-- Blackwell informativeness dominance: for every finite action space `A`, utility `u`, and
`Z`-indexed decision rule `σ`, some `Y`-indexed rule `δ` achieves at least `σ`'s expected
utility in every parameter state `θ : Θ`. -/
def Dominates {Θ Y Z : Type} [Fintype Θ] [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (Q : FinKernel Θ Z) : Prop :=
  ∀ (A : Type) [Fintype A] (u : Θ → A → ℝ) (σ : FinKernel Z A),
    ∃ δ : FinKernel Y A, ∀ θ : Θ,
      expected Q σ u θ ≤ expected P δ u θ

/-- Associativity of finite Markov kernel composition `compKernel`. -/
theorem compAssoc {W X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (K₁ : FinKernel W X) (K₂ : FinKernel X Y) (K₃ : FinKernel Y Z) :
    compKernel (compKernel K₁ K₂) K₃ = compKernel K₁ (compKernel K₂ K₃) := by
  funext w
  refine FinDist.ext fun z => ?_
  simp only [compKernel, pushKernel]
  calc ∑ y : Y, (∑ x : X, (K₁ w).w x * (K₂ x).w y) * (K₃ y).w z
      = ∑ y : Y, ∑ x : X, ((K₁ w).w x * (K₂ x).w y) * (K₃ y).w z :=
        Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
    _ = ∑ x : X, ∑ y : Y, (K₁ w).w x * ((K₂ x).w y * (K₃ y).w z) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
    _ = ∑ x : X, (K₁ w).w x * ∑ y : Y, (K₂ x).w y * (K₃ y).w z :=
        Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm

/-- Right-identity law for `compKernel` with `identity`. -/
theorem compIdentity {Θ Z : Type} [Fintype Z]
    (Q : FinKernel Θ Z) :
    compKernel Q (identity Z) = Q := by
  classical
  funext θ
  refine FinDist.ext fun z => ?_
  simp only [compKernel, pushKernel, identity, diracDist]
  calc ∑ z' : Z, (Q θ).w z' * (if z = z' then (1 : ℝ) else 0)
      = ∑ z' : Z, (if z' = z then (Q θ).w z' else 0) := by
        refine Finset.sum_congr rfl fun z' _ => ?_
        by_cases h : z' = z
        · subst h
          simp
        · simp [h, Ne.symm h]
    _ = (Q θ).w z := by simp

/-- **Blackwell Sufficiency (`Garbling ⇒ Dominates`):**
If `Q = compKernel P K` for a Markov garbling kernel `K : FinKernel Y Z`, then `P`
Blackwell-dominates `Q` for every finite action space `A` and utility `u : Θ → A → ℝ`. -/
theorem ofGarbling {Θ Y Z : Type}
    [Fintype Θ] [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (Q : FinKernel Θ Z) (K : FinKernel Y Z)
    (hQ : compKernel P K = Q) :
    Dominates P Q := by
  intro A _ u σ
  refine ⟨compKernel K σ, fun θ => ?_⟩
  have hcomp : compKernel P (compKernel K σ) = compKernel Q σ := by
    rw [← compAssoc P K σ, hQ]
  simp only [expected, hcomp, le_refl]

/-- Embedding of a finite Markov experiment `Q : FinKernel Θ Z` into `(Θ × Z) → ℝ`. -/
def embedKernel {Θ Z : Type} [Fintype Z] (Q : FinKernel Θ Z) : (Θ × Z) → ℝ :=
  fun p => (Q p.1).w p.2

/-- Injectivity of `embedKernel`. -/
theorem embedInj {Θ Z : Type} [Fintype Z]
    {P Q : FinKernel Θ Z} (h : embedKernel P = embedKernel Q) : P = Q := by
  funext θ
  refine FinDist.ext fun z => ?_
  exact congr_fun h (θ, z)

/-- Linear pre-composition operator sending `K : Y → Z → ℝ` to `P * K` in `(Θ × Z) → ℝ`. -/
noncomputable def garbleLinear {Θ Y : Type} (Z : Type) [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) : (Y → Z → ℝ) →ₗ[ℝ] ((Θ × Z) → ℝ) where
  toFun K p := ∑ y : Y, (P p.1).w y * K y p.2
  map_add' K₁ K₂ := by
    ext ⟨θ, z⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c K := by
    ext ⟨θ, z⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring

/-- Product of standard simplices representing all Markov kernels `Y → Δ(Z)` inside `Y → Z → ℝ`. -/
def kernelSimplex (Y Z : Type) [Fintype Z] : Set (Y → Z → ℝ) :=
  Set.pi Set.univ fun _ : Y => stdSimplex ℝ Z

/-- Image set `S = { P * K | K Markov }` inside `(Θ × Z) → ℝ`. -/
def garblingSet {Θ Y : Type} (Z : Type) [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) : Set ((Θ × Z) → ℝ) :=
  garbleLinear Z P '' kernelSimplex Y Z

/-- Membership in `garblingSet Z P` characterizes embedded garblings `P * K`. -/
theorem memGarblingSet {Θ Y Z : Type} [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (r : (Θ × Z) → ℝ) :
    r ∈ garblingSet Z P ↔
      ∃ K : FinKernel Y Z, embedKernel (compKernel P K) = r := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun y => ⟨k y, (hk y (Set.mem_univ y)).1, (hk y (Set.mem_univ y)).2⟩, ?_⟩
    ext ⟨θ, z⟩
    rfl
  · rintro ⟨K, rfl⟩
    refine ⟨fun y z => (K y).w z, fun y _ => ⟨(K y).nonneg, (K y).sumEqOne⟩, ?_⟩
    ext ⟨θ, z⟩
    rfl

/-- `garblingSet Z P` is convex in `(Θ × Z) → ℝ`. -/
theorem garblingConvex {Θ Y : Type} (Z : Type) [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) : Convex ℝ (garblingSet Z P) :=
  (convex_pi fun _ _ => convex_stdSimplex ℝ Z).linear_image (garbleLinear Z P)

/-- `garblingSet Z P` is compact in `(Θ × Z) → ℝ`. -/
theorem garblingCompact {Θ Y : Type} (Z : Type) [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) : IsCompact (garblingSet Z P) := by
  have hcont : Continuous (garbleLinear Z P) := by
    refine continuous_pi fun p => continuous_finsetSum Finset.univ fun y _ => ?_
    exact continuous_const.mul ((continuous_apply p.2).comp (continuous_apply y))
  exact (isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ Z).image hcont

/-- **Blackwell Necessity (`Dominates ⇒ Garbling`):**
If `P` Blackwell-dominates `Q`, then `Q = compKernel P K` for some Markov kernel `K : FinKernel Y Z`.
Proof uses `geometric_hahn_banach_compact_closed` on `garblingSet Z P` vs `{embedKernel Q}`
to construct a separating utility `u θ z := L (Pi.single (θ, z) 1)` on `A = Z`. -/
theorem toGarbling {Θ Y Z : Type}
    [Fintype Θ] [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (Q : FinKernel Θ Z)
    (hdom : Dominates P Q) :
    ∃ K : FinKernel Y Z, compKernel P K = Q := by
  classical
  by_contra hnot
  have hQnot : embedKernel Q ∉ garblingSet Z P := by
    intro hmem
    rw [memGarblingSet] at hmem
    obtain ⟨K, hK⟩ := hmem
    exact hnot ⟨K, embedInj hK⟩
  have hdisj : Disjoint (garblingSet Z P) {embedKernel Q} :=
    Set.disjoint_singleton_right.mpr hQnot
  obtain ⟨L, u₀, v₀, hS, huv, hQsep⟩ :=
    geometric_hahn_banach_compact_closed
      (garblingConvex Z P)
      (garblingCompact Z P)
      (convex_singleton (embedKernel Q))
      isClosed_singleton
      hdisj
  let u : Θ → Z → ℝ := fun θ z => L (Pi.single (θ, z) (1 : ℝ))
  have hL_eval : ∀ r : (Θ × Z) → ℝ, L r = ∑ θ : Θ, ∑ z : Z, r (θ, z) * u θ z := by
    intro r
    have hr : r = ∑ p : Θ × Z, r p • Pi.single (M := fun _ => ℝ) p (1 : ℝ) :=
      pi_eq_sum_univ' r
    conv_lhs => rw [hr, map_sum]
    calc ∑ p : Θ × Z, L (r p • Pi.single (M := fun _ => ℝ) p (1 : ℝ))
        = ∑ p : Θ × Z, r p * L (Pi.single p (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [map_smul, smul_eq_mul]
      _ = ∑ θ : Θ, ∑ z : Z, r (θ, z) * u θ z := Fintype.sum_prod_type _
  obtain ⟨δ, hδ⟩ := hdom Z u (identity Z)
  have hsum_le :
      (∑ θ : Θ, expected Q (identity Z) u θ) ≤
        ∑ θ : Θ, expected P δ u θ :=
    Finset.sum_le_sum fun θ _ => hδ θ
  have hLHS : ∑ θ : Θ, expected Q (identity Z) u θ = L (embedKernel Q) := by
    rw [hL_eval (embedKernel Q)]
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [expected, embedKernel, compIdentity]
  have hRHS : ∑ θ : Θ, expected P δ u θ = L (embedKernel (compKernel P δ)) := by
    rw [hL_eval (embedKernel (compKernel P δ))]
    rfl
  have hmemPδ : embedKernel (compKernel P δ) ∈ garblingSet Z P :=
    (memGarblingSet P _).mpr ⟨δ, rfl⟩
  have hlt1 : L (embedKernel (compKernel P δ)) < u₀ := hS _ hmemPδ
  have hlt2 : v₀ < L (embedKernel Q) := hQsep (embedKernel Q) (Set.mem_singleton _)
  linarith

/-- Finite Blackwell comparison.
For any finite parameter space `Θ` and finite observation spaces `Y, Z`, `P` Blackwell-dominates `Q`
if and only if `Q` is a Markov garbling of `P`. -/
theorem dominatesIff {Θ Y Z : Type}
    [Fintype Θ] [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (Q : FinKernel Θ Z) :
    Dominates P Q ↔ ∃ K : FinKernel Y Z, compKernel P K = Q :=
  ⟨toGarbling P Q, fun ⟨K, hK⟩ =>
    ofGarbling P Q K hK⟩

/-- A finite report can replace an exact reading in every decision problem
precisely when two inputs that can send the same message agree on the reading.
A default output in Z is used only for messages never sent. -/
theorem reportIff {Θ Y Z : Type} [Fintype Θ] [Fintype Y] [Fintype Z] [Nonempty Z]
    (P : FinKernel Θ Y) (f : Θ → Z) :
    Dominates P (fun θ => diracDist (f θ)) ↔
      ∀ y i j, 0 < (P i).w y → 0 < (P j).w y → f i = f j := by
  classical
  rw [dominatesIff]
  constructor
  · rintro ⟨R, hR⟩ y i j hi hj
    obtain ⟨z, hz⟩ : ∃ z, 0 < (R y).w z := by
      by_contra! hzero
      have hle : ∑ z, (R y).w z ≤ 0 := Finset.sum_nonpos fun z _ => hzero z
      rw [(R y).sumEqOne] at hle
      exact one_pos.not_ge hle
    have only (t : Θ) (ht : 0 < (P t).w y) : f t = z := by
      have pos : 0 < (compKernel P R t).w z :=
        lt_of_lt_of_le (mul_pos ht hz) (Finset.single_le_sum
          (f := fun w => (P t).w w * (R w).w z)
          (fun w _ => mul_nonneg ((P t).nonneg w) ((R w).nonneg z)) (Finset.mem_univ y))
      rw [hR] at pos
      by_contra ne
      simp [diracDist, Ne.symm ne] at pos
    exact (only i hi).trans (only j hj).symm
  · intro h
    have pick (y : Y) : ∃ z, ∀ i, 0 < (P i).w y → z = f i := by
      by_cases present : ∃ j, 0 < (P j).w y
      · obtain ⟨j, hj⟩ := present
        exact ⟨f j, fun i hi => h y j i hj hi⟩
      · exact ⟨Classical.arbitrary Z, fun i hi => (present ⟨i, hi⟩).elim⟩
    choose d hd using pick
    refine ⟨fun y => diracDist (d y), ?_⟩
    funext i
    refine FinDist.ext fun z => ?_
    calc
      _ = ∑ y, (P i).w y * (diracDist (f i)).w z := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases ((P i).nonneg y).eq_or_lt with hy | hy
        · simp only [← hy, zero_mul]
        · simp only [hd y i hy]
      _ = _ := by rw [← Finset.sum_mul, (P i).sumEqOne, one_mul]

end Dao.Analysis.Decision.Blackwell
