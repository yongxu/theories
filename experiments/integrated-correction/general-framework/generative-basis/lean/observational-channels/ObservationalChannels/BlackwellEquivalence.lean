import ObservationalChannels.ObservationalFidelity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic

/-!
# Blackwell Experiment Equivalence & Incomparability (`ObservationalChannels.BlackwellEquivalence`)

Formalizes Blackwell's comparison-of-experiments theorem for finite Markov channels
(`FinKernel Θ Y` and `FinKernel Θ Z` over a finite parameter space `Θ`):

1. **Garbling implies Blackwell dominance (`blackwell_garbling_implies_dominates`):**
   If `Q = compKernel P K` for some Markov kernel `K : FinKernel Y Z`, then for every finite
   action space `A`, every utility `u : Θ → A → ℝ`, and every decision rule `σ : FinKernel Z A`,
   the composed rule `δ := compKernel K σ` achieves at least the same expected utility for every
   `θ : Θ`.
2. **Blackwell dominance implies garbling (`blackwell_dominates_implies_garbling`):**
   The set `blackwellGarblingSet P` of all garblings `{ compKernel P K | K : FinKernel Y Z }`
   embedded in `(Θ × Z) → ℝ` is convex and compact (`blackwell_garblingSet_convex`,
   `blackwell_garblingSet_compact`). If `Q` is not a garbling of `P`,
   `geometric_hahn_banach_compact_closed` yields a separating functional `L`, and the utility
   `u θ z := L (Pi.single (θ, z) 1)` on action space `A = Z` with identity rule `blackwellIdKernel Z`
   refutes `BlackwellDominates P Q`.
3. **Incomparable-experiments wall (`blackwell_incomparable_experiments_wall`):**
   Explicit finite asymmetric binary channels `blackwellWitnessP` and `blackwellWitnessQ` on
   `Bool` neither garble nor Blackwell-dominate one another.

What is not proved (`Rule 2`): infinite or continuous observation spaces, empirical estimation of
experiment transition kernels from finite samples, or normative selection of utilities.
-/

namespace ObservationalChannels.BlackwellEquivalence

open scoped BigOperators
open ObservationalFidelity

/-- Expected utility of decision rule `δ : FinKernel Y A` under experiment `P : FinKernel Θ Y`
and utility `u : Θ → A → ℝ` at state `θ : Θ`. -/
noncomputable def blackwellExpUtility {Θ Y A : Type} [Fintype Y] [Fintype A]
    (P : FinKernel Θ Y) (δ : FinKernel Y A) (u : Θ → A → ℝ) (θ : Θ) : ℝ :=
  ∑ a : A, (compKernel P δ θ).w a * u θ a

/-- Identity Markov kernel sending each observation `z` to the Dirac law at `z`. -/
noncomputable def blackwellIdKernel (Z : Type) [Fintype Z] [DecidableEq Z] : FinKernel Z Z :=
  fun z => diracDist z

/-- Blackwell informativeness dominance: for every finite action space `A`, utility `u`, and
`Z`-indexed decision rule `σ`, some `Y`-indexed rule `δ` achieves at least `σ`'s expected
utility in every parameter state `θ : Θ`. -/
def BlackwellDominates {Θ Y Z : Type} [Fintype Θ] [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (Q : FinKernel Θ Z) : Prop :=
  ∀ (A : Type) [Fintype A] (u : Θ → A → ℝ) (σ : FinKernel Z A),
    ∃ δ : FinKernel Y A, ∀ θ : Θ,
      blackwellExpUtility Q σ u θ ≤ blackwellExpUtility P δ u θ

/-- Associativity of finite Markov kernel composition `compKernel`. -/
theorem blackwell_compKernel_assoc {W X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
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

/-- Right-identity law for `compKernel` with `blackwellIdKernel`. -/
theorem blackwell_compKernel_id_right {Θ Z : Type} [Fintype Z] [DecidableEq Z]
    (Q : FinKernel Θ Z) :
    compKernel Q (blackwellIdKernel Z) = Q := by
  funext θ
  refine FinDist.ext fun z => ?_
  simp only [compKernel, pushKernel, blackwellIdKernel, diracDist, FiniteProb.diracDist]
  calc ∑ z' : Z, (Q θ).w z' * (if z = z' then (1 : ℝ) else 0)
      = ∑ z' : Z, (if z' = z then (Q θ).w z' else 0) := by
        refine Finset.sum_congr rfl fun z' _ => ?_
        by_cases h : z' = z
        · subst h; simp
        · simp [h, Ne.symm h]
    _ = (Q θ).w z := by simp

/-- **Blackwell Sufficiency (`Garbling ⇒ Dominates`):**
If `Q = compKernel P K` for a Markov garbling kernel `K : FinKernel Y Z`, then `P`
Blackwell-dominates `Q` for every finite action space `A` and utility `u : Θ → A → ℝ`. -/
theorem blackwell_garbling_implies_dominates {Θ Y Z : Type}
    [Fintype Θ] [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (Q : FinKernel Θ Z) (K : FinKernel Y Z)
    (hQ : compKernel P K = Q) :
    BlackwellDominates P Q := by
  intro A _ u σ
  refine ⟨compKernel K σ, fun θ => ?_⟩
  have hcomp : compKernel P (compKernel K σ) = compKernel Q σ := by
    rw [← blackwell_compKernel_assoc P K σ, hQ]
  simp only [blackwellExpUtility, hcomp, le_refl]

/-- Embedding of a finite Markov experiment `Q : FinKernel Θ Z` into `(Θ × Z) → ℝ`. -/
def blackwellEmbed {Θ Z : Type} [Fintype Z] (Q : FinKernel Θ Z) : (Θ × Z) → ℝ :=
  fun p => (Q p.1).w p.2

/-- Injectivity of `blackwellEmbed`. -/
theorem blackwell_embed_inj {Θ Z : Type} [Fintype Z]
    {P Q : FinKernel Θ Z} (h : blackwellEmbed P = blackwellEmbed Q) : P = Q := by
  funext θ
  refine FinDist.ext fun z => ?_
  exact congr_fun h (θ, z)

/-- Linear pre-composition operator sending `K : Y → Z → ℝ` to `P * K` in `(Θ × Z) → ℝ`. -/
noncomputable def blackwellGarbleLinear {Θ Y : Type} (Z : Type) [Fintype Y] [Fintype Z]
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
def blackwellKernelSimplex (Y Z : Type) [Fintype Z] : Set (Y → Z → ℝ) :=
  Set.pi Set.univ fun _ : Y => stdSimplex ℝ Z

/-- Image set `S = { P * K | K Markov }` inside `(Θ × Z) → ℝ`. -/
def blackwellGarblingSet {Θ Y : Type} (Z : Type) [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) : Set ((Θ × Z) → ℝ) :=
  blackwellGarbleLinear Z P '' blackwellKernelSimplex Y Z

/-- Membership in `blackwellGarblingSet Z P` characterizes embedded garblings `P * K`. -/
theorem blackwell_mem_garblingSet_iff {Θ Y Z : Type} [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (r : (Θ × Z) → ℝ) :
    r ∈ blackwellGarblingSet Z P ↔
      ∃ K : FinKernel Y Z, blackwellEmbed (compKernel P K) = r := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun y => ⟨k y, (hk y (Set.mem_univ y)).1, (hk y (Set.mem_univ y)).2⟩, ?_⟩
    ext ⟨θ, z⟩
    rfl
  · rintro ⟨K, rfl⟩
    refine ⟨fun y z => (K y).w z, fun y _ => ⟨(K y).nonneg, (K y).sum_eq_one⟩, ?_⟩
    ext ⟨θ, z⟩
    rfl

/-- `blackwellGarblingSet Z P` is convex in `(Θ × Z) → ℝ`. -/
theorem blackwell_garblingSet_convex {Θ Y : Type} (Z : Type) [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) : Convex ℝ (blackwellGarblingSet Z P) :=
  (convex_pi fun _ _ => convex_stdSimplex ℝ Z).linear_image (blackwellGarbleLinear Z P)

/-- `blackwellGarblingSet Z P` is compact in `(Θ × Z) → ℝ`. -/
theorem blackwell_garblingSet_compact {Θ Y : Type} (Z : Type) [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) : IsCompact (blackwellGarblingSet Z P) := by
  have hcont : Continuous (blackwellGarbleLinear Z P) := by
    refine continuous_pi fun p => continuous_finsetSum Finset.univ fun y _ => ?_
    exact continuous_const.mul ((continuous_apply p.2).comp (continuous_apply y))
  exact (isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ Z).image hcont

/-- **Blackwell Necessity (`Dominates ⇒ Garbling`):**
If `P` Blackwell-dominates `Q`, then `Q = compKernel P K` for some Markov kernel `K : FinKernel Y Z`.
Proof uses `geometric_hahn_banach_compact_closed` on `blackwellGarblingSet Z P` vs `{blackwellEmbed Q}`
to construct a separating utility `u θ z := L (Pi.single (θ, z) 1)` on `A = Z`. -/
theorem blackwell_dominates_implies_garbling {Θ Y Z : Type}
    [Fintype Θ] [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (Q : FinKernel Θ Z)
    (hdom : BlackwellDominates P Q) :
    ∃ K : FinKernel Y Z, compKernel P K = Q := by
  classical
  by_contra hnot
  have hQnot : blackwellEmbed Q ∉ blackwellGarblingSet Z P := by
    intro hmem
    rw [blackwell_mem_garblingSet_iff] at hmem
    obtain ⟨K, hK⟩ := hmem
    exact hnot ⟨K, blackwell_embed_inj hK⟩
  have hdisj : Disjoint (blackwellGarblingSet Z P) {blackwellEmbed Q} :=
    Set.disjoint_singleton_right.mpr hQnot
  obtain ⟨L, u₀, v₀, hS, huv, hQsep⟩ :=
    geometric_hahn_banach_compact_closed
      (blackwell_garblingSet_convex Z P)
      (blackwell_garblingSet_compact Z P)
      (convex_singleton (blackwellEmbed Q))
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
  obtain ⟨δ, hδ⟩ := hdom Z u (blackwellIdKernel Z)
  have hsum_le :
      (∑ θ : Θ, blackwellExpUtility Q (blackwellIdKernel Z) u θ) ≤
        ∑ θ : Θ, blackwellExpUtility P δ u θ :=
    Finset.sum_le_sum fun θ _ => hδ θ
  have hLHS : ∑ θ : Θ, blackwellExpUtility Q (blackwellIdKernel Z) u θ = L (blackwellEmbed Q) := by
    rw [hL_eval (blackwellEmbed Q)]
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [blackwellExpUtility, blackwellEmbed, blackwell_compKernel_id_right]
  have hRHS : ∑ θ : Θ, blackwellExpUtility P δ u θ = L (blackwellEmbed (compKernel P δ)) := by
    rw [hL_eval (blackwellEmbed (compKernel P δ))]
    rfl
  have hmemPδ : blackwellEmbed (compKernel P δ) ∈ blackwellGarblingSet Z P :=
    (blackwell_mem_garblingSet_iff P _).mpr ⟨δ, rfl⟩
  have hlt1 : L (blackwellEmbed (compKernel P δ)) < u₀ := hS _ hmemPδ
  have hlt2 : v₀ < L (blackwellEmbed Q) := hQsep (blackwellEmbed Q) (Set.mem_singleton _)
  linarith

/-- **Full Blackwell Equivalence Theorem:**
For any finite parameter space `Θ` and finite observation spaces `Y, Z`, `P` Blackwell-dominates `Q`
if and only if `Q` is a Markov garbling of `P`. -/
theorem blackwell_equivalence_iff {Θ Y Z : Type}
    [Fintype Θ] [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (Q : FinKernel Θ Z) :
    BlackwellDominates P Q ↔ ∃ K : FinKernel Y Z, compKernel P K = Q :=
  ⟨blackwell_dominates_implies_garbling P Q, fun ⟨K, hK⟩ =>
    blackwell_garbling_implies_dominates P Q K hK⟩

/-- Named proposition bundling mutual non-garbling and mutual non-dominance of two experiments. -/
structure BlackwellIncomparable {Θ Y Z : Type} [Fintype Θ] [Fintype Y] [Fintype Z]
    (P : FinKernel Θ Y) (Q : FinKernel Θ Z) : Prop where
  no_garble_PQ : ¬ ∃ K : FinKernel Y Z, compKernel P K = Q
  no_garble_QP : ¬ ∃ K : FinKernel Z Y, compKernel Q K = P
  not_dominates_PQ : ¬ BlackwellDominates P Q
  not_dominates_QP : ¬ BlackwellDominates Q P

/-- Asymmetric Z-channel `P` on `Bool`: deterministic on `false`, fair coin on `true`. -/
noncomputable def blackwellWitnessP : FinKernel Bool Bool
  | false => diracDist false
  | true =>
    { w := fun _ => (1 / 2 : ℝ)
      nonneg := fun _ => by norm_num
      sum_eq_one := by simp }

/-- Dual asymmetric Z-channel `Q` on `Bool`: fair coin on `false`, deterministic on `true`. -/
noncomputable def blackwellWitnessQ : FinKernel Bool Bool
  | false =>
    { w := fun _ => (1 / 2 : ℝ)
      nonneg := fun _ => by norm_num
      sum_eq_one := by simp }
  | true => diracDist true

/-- **Blackwell Incomparable-Experiments Wall (`blackwell_incomparable_experiments_wall`):**
Exhibits explicit finite binary Markov experiments `blackwellWitnessP` and `blackwellWitnessQ`
such that neither is a garbling of, nor Blackwell-dominates, the other. -/
theorem blackwell_incomparable_experiments_wall :
    BlackwellIncomparable blackwellWitnessP blackwellWitnessQ := by
  have hPQ : ¬ ∃ K : FinKernel Bool Bool, compKernel blackwellWitnessP K = blackwellWitnessQ := by
    rintro ⟨K, hK⟩
    have h1 := congrArg (fun R : FinKernel Bool Bool => (R true).w false) hK
    simp only [compKernel, pushKernel, blackwellWitnessP, blackwellWitnessQ,
      diracDist, FiniteProb.diracDist, Fintype.sum_bool] at h1
    norm_num at h1
    have hK0 : (K false).w false = 0 := by
      linarith [(K false).nonneg false, (K true).nonneg false]
    have h2 := congrArg (fun R : FinKernel Bool Bool => (R false).w false) hK
    simp only [compKernel, pushKernel, blackwellWitnessP, blackwellWitnessQ,
      diracDist, FiniteProb.diracDist, Fintype.sum_bool] at h2
    norm_num at h2
    linarith
  have hQP : ¬ ∃ K : FinKernel Bool Bool, compKernel blackwellWitnessQ K = blackwellWitnessP := by
    rintro ⟨K, hK⟩
    have h1 := congrArg (fun R : FinKernel Bool Bool => (R false).w true) hK
    simp only [compKernel, pushKernel, blackwellWitnessP, blackwellWitnessQ,
      diracDist, FiniteProb.diracDist, Fintype.sum_bool] at h1
    norm_num at h1
    have hK1 : (K true).w true = 0 := by
      linarith [(K false).nonneg true, (K true).nonneg true]
    have h2 := congrArg (fun R : FinKernel Bool Bool => (R true).w true) hK
    simp only [compKernel, pushKernel, blackwellWitnessP, blackwellWitnessQ,
      diracDist, FiniteProb.diracDist, Fintype.sum_bool] at h2
    norm_num at h2
    linarith
  exact
    { no_garble_PQ := hPQ
      no_garble_QP := hQP
      not_dominates_PQ := fun h => hPQ (blackwell_dominates_implies_garbling _ _ h)
      not_dominates_QP := fun h => hQP (blackwell_dominates_implies_garbling _ _ h) }

end ObservationalChannels.BlackwellEquivalence
