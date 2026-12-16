import QuantumOperatorLayer.QuantumOperatorBase
import Becoming.OpenComposition
import ObservationalChannels.ObservationalFidelity
import Becoming.Frame
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Endogenous Subalgebra Boundaries (`SubalgebraBoundary` — Capability 2)

`Worker M2c`, 26 November 2026. Formalizes finite-dimensional Type I von Neumann
subalgebras `A ≅ ⊕_α (M_{I_α}(ℂ) ⊗ I_{J_α})` on `SectorIdx I J := (α : Λ) × (I α × J α)` and their
endogenously induced commutant `A'`, center / edge-mode algebra `Z(A) = A ⊓ A'`, trace-preserving
conditional expectations `E_A`, `E_{A'}`, classical edge-mode law `edgeLaw : FinDist Λ`, and
separated-port `Becoming.OpenComposition.OpenComponent` gluing along `Ext := Λ`.

Contents:
1. **Type I Sector Decomposition:** `SectorIdx`, `IsLocalMatrix`, `localSubalgebra`, `localOp`,
   `IsCommutantMatrix`, `commutantSubalgebra`, `commutantOp`, `centralProj`, `centerOp`,
   `centerAlgebra`.
2. **Proposition 2A (`typeI_commutant_eq`, `typeI_center_eq_span_centralProj`,
   `typeI_double_commutant`, `center_finrank_eq`):** Exact characterization of
   `StarSubalgebra.centralizer ℂ (localSubalgebra I J : Set _)`, double-commutant theorem,
   and `Z(A) ≅ (Λ → ℂ)` with `Module.finrank ℂ (centerAlgebra I J) = Fintype.card Λ`.
3. **Proposition 2B (`condExpChannel`, `condExp_is_cptp_projection`, `commutantCondExpChannel`,
   `edgeLaw`):** Canonical CPTP conditional expectations onto `A` and `A'`, idempotence,
   expectation preservation, and classical edge-mode distribution `edgeLaw`.
4. **Proposition 2C (`inducedLocalComponent`, `inducedCommutantComponent`,
   `composedSubalgebraComponent`, `commutant_drain_blind_to_local`,
   `widening_subalgebra_heals_blindness`):** Endogenous port separation glued via
   `Becoming.OpenComposition.OpenComponent.compose`, algebraic blindness of `A` to `A'`-drains,
   boundary-widening healing (structural analogue of `OpenComposition.widen_interface_heals_blindness`),
   explicit `8×8` two-sector non-trivial center/non-commutativity witness, and commutative
   `n_α = 1` specialization (`Z(A) = A`).
-/

namespace QuantumOperatorLayer

open scoped Matrix BigOperators

/-! ## Section 1: Finite-Dimensional Type I Sector Decomposition -/

/-- Global Hilbert basis index `(α : Λ) × (I α × J α)` for a finite-dimensional Type I
direct-sum decomposition `⊕_α (ℂ^{I α} ⊗ ℂ^{J α})`. -/
abbrev SectorIdx {Λ : Type*} (I J : Λ → Type*) : Type _ :=
  (α : Λ) × (I α × J α)

/-- Block-diagonal local matrix predicate: vanishes across distinct sectors `α ≠ β`, vanishes
for `j ≠ j'` within sector `α`, and is independent of `j ∈ J α` on the `I α`-block. -/
def IsLocalMatrix {Λ : Type*} (I J : Λ → Type*)
    (M : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) : Prop :=
  (∀ α β i j i' j', α ≠ β → M ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ = 0) ∧
  (∀ α i i' j j', j ≠ j' → M ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ = 0) ∧
  (∀ α i i' j j', M ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ = M ⟨α, (i, j')⟩ ⟨α, (i', j')⟩)

/-- Local observable star-subalgebra `A ≅ ⊕_α (M_{I α}(ℂ) ⊗ I_{J α})`. -/
def localSubalgebra {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] :
    StarSubalgebra ℂ (Matrix (SectorIdx I J) (SectorIdx I J) ℂ) where
  carrier := { M | IsLocalMatrix I J M }
  zero_mem' := ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  one_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      have hne' : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨β, (i', j')⟩ := by
        intro h; exact hne (congrArg Sigma.fst h)
      simp [Matrix.one_apply_ne hne']
    · intro α i i' j j' hne
      have hne' : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨α, (i', j')⟩ := by
        intro h
        have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
        exact hne (congrArg Prod.snd hp)
      simp [Matrix.one_apply_ne hne']
    · intro α i i' j j'
      by_cases hii : i = i'
      · subst hii; simp
      · have h1 : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨α, (i', j)⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hii (congrArg Prod.fst hp)
        have h2 : (⟨α, (i, j')⟩ : SectorIdx I J) ≠ ⟨α, (i', j')⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hii (congrArg Prod.fst hp)
        simp [Matrix.one_apply_ne h1, Matrix.one_apply_ne h2]
  add_mem' {M N} hM hN := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      simp [hM.1 α β i j i' j' hne, hN.1 α β i j i' j' hne]
    · intro α i i' j j' hne
      simp [hM.2.1 α i i' j j' hne, hN.2.1 α i i' j j' hne]
    · intro α i i' j j'
      simp [hM.2.2 α i i' j j', hN.2.2 α i i' j j']
  mul_mem' {M N} hM hN := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun l _ => ?_
      by_cases hαγ : α = γ
      · subst hαγ
        rw [hN.1 α β k l i' j' hne, mul_zero]
      · rw [hM.1 α γ i j k l hαγ, zero_mul]
    · intro α i i' j j' hne
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun l _ => ?_
      by_cases hαγ : α = γ
      · subst hαγ
        by_cases hjl : j = l
        · subst hjl
          rw [hN.2.1 α k i' j j' hne, mul_zero]
        · rw [hM.2.1 α i k j l hjl, zero_mul]
      · rw [hM.1 α γ i j k l hαγ, zero_mul]
    · intro α i i' j j'
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
      have hsec : ∀ (j₀ : J α),
          (∑ γ : Λ, ∑ k : I γ, ∑ l : J γ,
            M ⟨α, (i, j₀)⟩ ⟨γ, (k, l)⟩ * N ⟨γ, (k, l)⟩ ⟨α, (i', j₀)⟩) =
          ∑ k : I α, M ⟨α, (i, j₀)⟩ ⟨α, (k, j₀)⟩ * N ⟨α, (k, j₀)⟩ ⟨α, (i', j₀)⟩ := by
        intro j₀
        rw [Finset.sum_eq_single α]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single j₀]
          · intro l _ hl
            rw [hM.2.1 α i k j₀ l hl.symm, zero_mul]
          · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          rw [hM.1 α γ i j₀ k l hγα.symm, zero_mul]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      rw [hsec j, hsec j']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hM.2.2 α i k j j', hN.2.2 α k i' j j']
  algebraMap_mem' c := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      have hne' : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨β, (i', j')⟩ := by
        intro h; exact hne (congrArg Sigma.fst h)
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hne']
    · intro α i i' j j' hne
      have hne' : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨α, (i', j')⟩ := by
        intro h
        have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
        exact hne (congrArg Prod.snd hp)
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hne']
    · intro α i i' j j'
      by_cases hii : i = i'
      · subst hii; simp [Algebra.algebraMap_eq_smul_one]
      · have h1 : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨α, (i', j)⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hii (congrArg Prod.fst hp)
        have h2 : (⟨α, (i, j')⟩ : SectorIdx I J) ≠ ⟨α, (i', j')⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hii (congrArg Prod.fst hp)
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne h1, Matrix.one_apply_ne h2]
  star_mem' {M} hM := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      change star (M ⟨β, (i', j')⟩ ⟨α, (i, j)⟩) = 0
      rw [hM.1 β α i' j' i j hne.symm, star_zero]
    · intro α i i' j j' hne
      change star (M ⟨α, (i', j')⟩ ⟨α, (i, j)⟩) = 0
      rw [hM.2.1 α i' i j' j hne.symm, star_zero]
    · intro α i i' j j'
      change star (M ⟨α, (i', j)⟩ ⟨α, (i, j)⟩) = star (M ⟨α, (i', j')⟩ ⟨α, (i, j')⟩)
      rw [hM.2.2 α i' i j j']

/-- Entry helper for `localOp`. -/
def localOpEntry {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*) [∀ α, DecidableEq (J α)]
    (A : (α : Λ) → Matrix (I α) (I α) ℂ) : SectorIdx I J → SectorIdx I J → ℂ
  | ⟨α, (i, j)⟩, ⟨β, (i', j')⟩ =>
    if h : α = β then by subst h; exact if j = j' then A α i i' else 0 else 0

/-- Constructive embedding of sector-indexed matrices `(α : Λ) → M_{I α}(ℂ)` into
`Matrix (SectorIdx I J) (SectorIdx I J) ℂ`. -/
def localOp {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*) [∀ α, DecidableEq (J α)]
    (A : (α : Λ) → Matrix (I α) (I α) ℂ) : Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  Matrix.of (localOpEntry I J A)

theorem localOp_apply_same {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*) [∀ α, DecidableEq (J α)]
    (A : (α : Λ) → Matrix (I α) (I α) ℂ) (α : Λ) (i i' : I α) (j j' : J α) :
    localOp I J A ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ = if j = j' then A α i i' else 0 := by
  simp [localOp, localOpEntry]

theorem localOp_apply_ne {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*) [∀ α, DecidableEq (J α)]
    (A : (α : Λ) → Matrix (I α) (I α) ℂ) {α β : Λ} (h : α ≠ β)
    (i : I α) (j : J α) (i' : I β) (j' : J β) :
    localOp I J A ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ = 0 := by
  simp [localOp, localOpEntry, h]

theorem localOp_mem {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (A : (α : Λ) → Matrix (I α) (I α) ℂ) :
    localOp I J A ∈ localSubalgebra I J := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β i j i' j' hne; exact localOp_apply_ne I J A hne i j i' j'
  · intro α i i' j j' hne; simp [localOp_apply_same, hne]
  · intro α i i' j j'; simp [localOp_apply_same]

theorem mem_localSubalgebra_iff_exists_localOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Nonempty (J α)] [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    {M : Matrix (SectorIdx I J) (SectorIdx I J) ℂ} :
    M ∈ localSubalgebra I J ↔ ∃ A : (α : Λ) → Matrix (I α) (I α) ℂ, M = localOp I J A := by
  constructor
  · intro hM
    refine ⟨fun α => Matrix.of fun i i' =>
        M ⟨α, (i, Classical.arbitrary (J α))⟩ ⟨α, (i', Classical.arbitrary (J α))⟩, ?_⟩
    ext p q
    rcases p with ⟨α, i, j⟩
    rcases q with ⟨β, i', j'⟩
    by_cases hαβ : α = β
    · subst hαβ
      rw [localOp_apply_same]
      by_cases hjj : j = j'
      · subst hjj
        simp [hM.2.2 α i i' j (Classical.arbitrary (J α))]
      · simp [hjj, hM.2.1 α i i' j j' hjj]
    · rw [localOp_apply_ne I J _ hαβ, hM.1 α β i j i' j' hαβ]
  · rintro ⟨A, rfl⟩
    exact localOp_mem I J A

/-- Commutant matrix predicate: block-diagonal across `Λ`, vanishing for `i ≠ i'` within sector `α`,
and independent of `i ∈ I α` on the `J α`-block. -/
def IsCommutantMatrix {Λ : Type*} (I J : Λ → Type*)
    (M : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) : Prop :=
  (∀ α β i j i' j', α ≠ β → M ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ = 0) ∧
  (∀ α i i' j j', i ≠ i' → M ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ = 0) ∧
  (∀ α i i' j j', M ⟨α, (i, j)⟩ ⟨α, (i, j')⟩ = M ⟨α, (i', j)⟩ ⟨α, (i', j')⟩)

/-- Commutant star-subalgebra `A' ≅ ⊕_α (I_{I α} ⊗ M_{J α}(ℂ))`. -/
def commutantSubalgebra {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] :
    StarSubalgebra ℂ (Matrix (SectorIdx I J) (SectorIdx I J) ℂ) where
  carrier := { M | IsCommutantMatrix I J M }
  zero_mem' := ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  one_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      have hne' : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨β, (i', j')⟩ := by
        intro h; exact hne (congrArg Sigma.fst h)
      simp [Matrix.one_apply_ne hne']
    · intro α i i' j j' hne
      have hne' : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨α, (i', j')⟩ := by
        intro h
        have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
        exact hne (congrArg Prod.fst hp)
      simp [Matrix.one_apply_ne hne']
    · intro α i i' j j'
      by_cases hjj : j = j'
      · subst hjj; simp
      · have h1 : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨α, (i, j')⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hjj (congrArg Prod.snd hp)
        have h2 : (⟨α, (i', j)⟩ : SectorIdx I J) ≠ ⟨α, (i', j')⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hjj (congrArg Prod.snd hp)
        simp [Matrix.one_apply_ne h1, Matrix.one_apply_ne h2]
  add_mem' {M N} hM hN := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      simp [hM.1 α β i j i' j' hne, hN.1 α β i j i' j' hne]
    · intro α i i' j j' hne
      simp [hM.2.1 α i i' j j' hne, hN.2.1 α i i' j j' hne]
    · intro α i i' j j'
      simp [hM.2.2 α i i' j j', hN.2.2 α i i' j j']
  mul_mem' {M N} hM hN := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun l _ => ?_
      by_cases hαγ : α = γ
      · subst hαγ
        rw [hN.1 α β k l i' j' hne, mul_zero]
      · rw [hM.1 α γ i j k l hαγ, zero_mul]
    · intro α i i' j j' hne
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun l _ => ?_
      by_cases hαγ : α = γ
      · subst hαγ
        by_cases hik : i = k
        · subst hik
          rw [hN.2.1 α i i' l j' hne, mul_zero]
        · rw [hM.2.1 α i k j l hik, zero_mul]
      · rw [hM.1 α γ i j k l hαγ, zero_mul]
    · intro α i i' j j'
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
      have hsec : ∀ (i₀ : I α),
          (∑ γ : Λ, ∑ k : I γ, ∑ l : J γ,
            M ⟨α, (i₀, j)⟩ ⟨γ, (k, l)⟩ * N ⟨γ, (k, l)⟩ ⟨α, (i₀, j')⟩) =
          ∑ l : J α, M ⟨α, (i₀, j)⟩ ⟨α, (i₀, l)⟩ * N ⟨α, (i₀, l)⟩ ⟨α, (i₀, j')⟩ := by
        intro i₀
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single i₀]
          · intro k _ hk
            refine Finset.sum_eq_zero fun l _ => ?_
            rw [hM.2.1 α i₀ k j l hk.symm, zero_mul]
          · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          rw [hM.1 α γ i₀ j k l hγα.symm, zero_mul]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      rw [hsec i, hsec i']
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hM.2.2 α i i' j l, hN.2.2 α i i' l j']
  algebraMap_mem' c := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      have hne' : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨β, (i', j')⟩ := by
        intro h; exact hne (congrArg Sigma.fst h)
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hne']
    · intro α i i' j j' hne
      have hne' : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨α, (i', j')⟩ := by
        intro h
        have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
        exact hne (congrArg Prod.fst hp)
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hne']
    · intro α i i' j j'
      by_cases hjj : j = j'
      · subst hjj; simp [Algebra.algebraMap_eq_smul_one]
      · have h1 : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨α, (i, j')⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hjj (congrArg Prod.snd hp)
        have h2 : (⟨α, (i', j)⟩ : SectorIdx I J) ≠ ⟨α, (i', j')⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hjj (congrArg Prod.snd hp)
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne h1, Matrix.one_apply_ne h2]
  star_mem' {M} hM := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      change star (M ⟨β, (i', j')⟩ ⟨α, (i, j)⟩) = 0
      rw [hM.1 β α i' j' i j hne.symm, star_zero]
    · intro α i i' j j' hne
      change star (M ⟨α, (i', j')⟩ ⟨α, (i, j)⟩) = 0
      rw [hM.2.1 α i' i j' j hne.symm, star_zero]
    · intro α i i' j j'
      change star (M ⟨α, (i, j')⟩ ⟨α, (i, j)⟩) = star (M ⟨α, (i', j')⟩ ⟨α, (i', j)⟩)
      rw [hM.2.2 α i i' j' j]

/-- Entry helper for `commutantOp`. -/
def commutantOpEntry {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*) [∀ α, DecidableEq (I α)]
    (B : (α : Λ) → Matrix (J α) (J α) ℂ) : SectorIdx I J → SectorIdx I J → ℂ
  | ⟨α, (i, j)⟩, ⟨β, (i', j')⟩ =>
    if h : α = β then by subst h; exact if i = i' then B α j j' else 0 else 0

/-- Constructive embedding of commutant sector matrices `(α : Λ) → M_{J α}(ℂ)` into
`Matrix (SectorIdx I J) (SectorIdx I J) ℂ`. -/
def commutantOp {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*) [∀ α, DecidableEq (I α)]
    (B : (α : Λ) → Matrix (J α) (J α) ℂ) : Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  Matrix.of (commutantOpEntry I J B)

theorem commutantOp_apply_same {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*) [∀ α, DecidableEq (I α)]
    (B : (α : Λ) → Matrix (J α) (J α) ℂ) (α : Λ) (i i' : I α) (j j' : J α) :
    commutantOp I J B ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ = if i = i' then B α j j' else 0 := by
  simp [commutantOp, commutantOpEntry]

theorem commutantOp_apply_ne {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*) [∀ α, DecidableEq (I α)]
    (B : (α : Λ) → Matrix (J α) (J α) ℂ) {α β : Λ} (h : α ≠ β)
    (i : I α) (j : J α) (i' : I β) (j' : J β) :
    commutantOp I J B ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ = 0 := by
  simp [commutantOp, commutantOpEntry, h]

theorem commutantOp_mem {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (B : (α : Λ) → Matrix (J α) (J α) ℂ) :
    commutantOp I J B ∈ commutantSubalgebra I J := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β i j i' j' hne; exact commutantOp_apply_ne I J B hne i j i' j'
  · intro α i i' j j' hne; simp [commutantOp_apply_same, hne]
  · intro α i i' j j'; simp [commutantOp_apply_same]

theorem mem_commutantSubalgebra_iff_exists_commutantOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Nonempty (I α)] [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    {M : Matrix (SectorIdx I J) (SectorIdx I J) ℂ} :
    M ∈ commutantSubalgebra I J ↔ ∃ B : (α : Λ) → Matrix (J α) (J α) ℂ, M = commutantOp I J B := by
  constructor
  · intro hM
    refine ⟨fun α => Matrix.of fun j j' =>
        M ⟨α, (Classical.arbitrary (I α), j)⟩ ⟨α, (Classical.arbitrary (I α), j')⟩, ?_⟩
    ext p q
    rcases p with ⟨α, i, j⟩
    rcases q with ⟨β, i', j'⟩
    by_cases hαβ : α = β
    · subst hαβ
      rw [commutantOp_apply_same]
      by_cases hii : i = i'
      · subst hii
        simp [hM.2.2 α i (Classical.arbitrary (I α)) j j']
      · simp [hii, hM.2.1 α i i' j j' hii]
    · rw [commutantOp_apply_ne I J _ hαβ, hM.1 α β i j i' j' hαβ]
  · rintro ⟨B, rfl⟩
    exact commutantOp_mem I J B

/-- Elementary matrix unit `|i₀⟩⟨i₁| ⊗ I_{J α}` inside sector `α` of `localSubalgebra I J`. -/
def localElem {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    (α : Λ) (i₀ i₁ : I α) : Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  localOp I J fun β =>
    if h : β = α then by subst h; exact Matrix.of fun i i' => if i = i₀ ∧ i' = i₁ then 1 else 0
    else 0

theorem localElem_mem {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α : Λ) (i₀ i₁ : I α) : localElem I J α i₀ i₁ ∈ localSubalgebra I J :=
  localOp_mem I J _

theorem localElem_apply_same {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    (α : Λ) (i₀ i₁ i i' : I α) (j j' : J α) :
    localElem I J α i₀ i₁ ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ =
      if j = j' ∧ i = i₀ ∧ i' = i₁ then 1 else 0 := by
  simp only [localElem, localOp_apply_same]
  split_ifs <;> simp_all

theorem localElem_apply_ne_left {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    {α γ : Λ} (h : γ ≠ α) (i₀ i₁ : I α) (i : I γ) (j : J γ) (q : SectorIdx I J) :
    localElem I J α i₀ i₁ ⟨γ, (i, j)⟩ q = 0 := by
  rcases q with ⟨δ, k, l⟩
  by_cases hγδ : γ = δ
  · subst hγδ
    simp [localElem, localOp_apply_same, h]
  · exact localOp_apply_ne I J _ hγδ i j k l

theorem localElem_apply_ne_right {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    {α δ : Λ} (h : δ ≠ α) (i₀ i₁ : I α) (p : SectorIdx I J) (k : I δ) (l : J δ) :
    localElem I J α i₀ i₁ p ⟨δ, (k, l)⟩ = 0 := by
  rcases p with ⟨γ, i, j⟩
  by_cases hγδ : γ = δ
  · subst hγδ
    simp [localElem, localOp_apply_same, h]
  · exact localOp_apply_ne I J _ hγδ i j k l

/-- Elementary matrix unit `I_{I α} ⊗ |j₀⟩⟨j₁|` inside sector `α` of `commutantSubalgebra I J`. -/
def commutantElem {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    (α : Λ) (j₀ j₁ : J α) : Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  commutantOp I J fun β =>
    if h : β = α then by subst h; exact Matrix.of fun j j' => if j = j₀ ∧ j' = j₁ then 1 else 0
    else 0

theorem commutantElem_mem {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α : Λ) (j₀ j₁ : J α) : commutantElem I J α j₀ j₁ ∈ commutantSubalgebra I J :=
  commutantOp_mem I J _

theorem commutantElem_apply_same {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    (α : Λ) (j₀ j₁ : J α) (i i' : I α) (j j' : J α) :
    commutantElem I J α j₀ j₁ ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ =
      if i = i' ∧ j = j₀ ∧ j' = j₁ then 1 else 0 := by
  simp only [commutantElem, commutantOp_apply_same]
  split_ifs <;> simp_all

theorem commutantElem_apply_ne_left {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    {α γ : Λ} (h : γ ≠ α) (j₀ j₁ : J α) (i : I γ) (j : J γ) (q : SectorIdx I J) :
    commutantElem I J α j₀ j₁ ⟨γ, (i, j)⟩ q = 0 := by
  rcases q with ⟨δ, k, l⟩
  by_cases hγδ : γ = δ
  · subst hγδ
    simp [commutantElem, commutantOp_apply_same, h]
  · exact commutantOp_apply_ne I J _ hγδ i j k l

theorem commutantElem_apply_ne_right {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    {α δ : Λ} (h : δ ≠ α) (j₀ j₁ : J α) (p : SectorIdx I J) (k : I δ) (l : J δ) :
    commutantElem I J α j₀ j₁ p ⟨δ, (k, l)⟩ = 0 := by
  rcases p with ⟨γ, i, j⟩
  by_cases hγδ : γ = δ
  · subst hγδ
    simp [commutantElem, commutantOp_apply_same, h]
  · exact commutantOp_apply_ne I J _ hγδ i j k l

/-- Minimal central projection `P_α` onto sector `α : Λ`. -/
def centralProj {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)] (α : Λ) :
    Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  Matrix.diagonal fun p => if p.1 = α then 1 else 0

theorem centralProj_isStarProjection {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] (α : Λ) :
    IsStarProjection (centralProj I J α) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, centralProj, Matrix.diagonal_mul_diagonal]
    congr 1; ext p
    by_cases hp : p.1 = α <;> simp [hp]
  · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, centralProj, Matrix.diagonal_conjTranspose]
    congr 1; ext p
    by_cases hp : p.1 = α <;> simp [hp]

theorem centralProj_isOrthoProjFamily {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] :
    IsOrthoProjFamily (centralProj I J) := by
  refine ⟨centralProj_isStarProjection I J, ?_, ?_⟩
  · ext p q
    simp only [Matrix.sum_apply, centralProj]
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro α _ hα; simp [hα.symm]
      · intro hp; exact absurd (Finset.mem_univ p.1) hp
    · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]
  · intro α β hne
    rw [centralProj, centralProj, Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hne
      · simp
      · simp
      · simp
    · simp [Matrix.diagonal_apply_ne _ hpq]

theorem centralProj_mem_local {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] (α : Λ) :
    centralProj I J α ∈ localSubalgebra I J := by
  refine ⟨?_, ?_, ?_⟩
  · intro β γ i j i' j' hne
    have hne' : (⟨β, (i, j)⟩ : SectorIdx I J) ≠ ⟨γ, (i', j')⟩ := by
      intro h; exact hne (congrArg Sigma.fst h)
    simp [centralProj, Matrix.diagonal_apply_ne _ hne']
  · intro β i i' j j' hne
    have hne' : (⟨β, (i, j)⟩ : SectorIdx I J) ≠ ⟨β, (i', j')⟩ := by
      intro h
      have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
      exact hne (congrArg Prod.snd hp)
    simp [centralProj, Matrix.diagonal_apply_ne _ hne']
  · intro β i i' j j'
    by_cases hii : i = i'
    · subst hii; simp [centralProj]
    · have h1 : (⟨β, (i, j)⟩ : SectorIdx I J) ≠ ⟨β, (i', j)⟩ := by
        intro h
        have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
        exact hii (congrArg Prod.fst hp)
      have h2 : (⟨β, (i, j')⟩ : SectorIdx I J) ≠ ⟨β, (i', j')⟩ := by
        intro h
        have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
        exact hii (congrArg Prod.fst hp)
      simp [centralProj, Matrix.diagonal_apply_ne _ h1, Matrix.diagonal_apply_ne _ h2]

theorem centralProj_mem_commutant {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] (α : Λ) :
    centralProj I J α ∈ commutantSubalgebra I J := by
  refine ⟨?_, ?_, ?_⟩
  · intro β γ i j i' j' hne
    have hne' : (⟨β, (i, j)⟩ : SectorIdx I J) ≠ ⟨γ, (i', j')⟩ := by
      intro h; exact hne (congrArg Sigma.fst h)
    simp [centralProj, Matrix.diagonal_apply_ne _ hne']
  · intro β i i' j j' hne
    have hne' : (⟨β, (i, j)⟩ : SectorIdx I J) ≠ ⟨β, (i', j')⟩ := by
      intro h
      have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
      exact hne (congrArg Prod.fst hp)
    simp [centralProj, Matrix.diagonal_apply_ne _ hne']
  · intro β i i' j j'
    by_cases hjj : j = j'
    · subst hjj; simp [centralProj]
    · have h1 : (⟨β, (i, j)⟩ : SectorIdx I J) ≠ ⟨β, (i, j')⟩ := by
        intro h
        have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
        exact hjj (congrArg Prod.snd hp)
      have h2 : (⟨β, (i', j)⟩ : SectorIdx I J) ≠ ⟨β, (i', j')⟩ := by
        intro h
        have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
        exact hjj (congrArg Prod.snd hp)
      simp [centralProj, Matrix.diagonal_apply_ne _ h1, Matrix.diagonal_apply_ne _ h2]

/-- Central edge-mode operator `∑ α, c α • centralProj I J α`. -/
noncomputable def centerOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)] (c : Λ → ℂ) :
    Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  ∑ α : Λ, c α • centralProj I J α

theorem centerOp_eq_diagonal {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)] (c : Λ → ℂ) :
    centerOp I J c = Matrix.diagonal fun p => c p.1 := by
  ext p q
  simp only [centerOp, Matrix.sum_apply, Matrix.smul_apply, centralProj, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro α _ hα; simp [hα.symm]
    · intro hp; exact absurd (Finset.mem_univ p.1) hp
  · simp [Matrix.diagonal_apply_ne _ hpq]

theorem centerOp_injective {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Nonempty (I α)] [∀ α, Nonempty (J α)] :
    Function.Injective (centerOp I J) := by
  intro c₁ c₂ h
  ext α
  let p : SectorIdx I J := ⟨α, (Classical.arbitrary (I α), Classical.arbitrary (J α))⟩
  have hp := congrFun (congrFun h p) p
  rw [centerOp_eq_diagonal, centerOp_eq_diagonal] at hp
  simpa [p] using hp

/-- Endogenous center / edge-mode algebra `Z(A) = span_ℂ {P_α}`. -/
noncomputable def centerAlgebra {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] :
    StarSubalgebra ℂ (Matrix (SectorIdx I J) (SectorIdx I J) ℂ) where
  carrier := { M | ∃ c : Λ → ℂ, M = centerOp I J c }
  zero_mem' := ⟨0, by simp [centerOp_eq_diagonal]⟩
  one_mem' := ⟨fun _ => 1, by
    rw [centerOp_eq_diagonal]; ext p q
    by_cases h : p = q
    · subst h; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]⟩
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [centerOp_eq_diagonal, centerOp_eq_diagonal, centerOp_eq_diagonal]
    ext p q; by_cases h : p = q <;> simp [h]
  mul_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨c₁ * c₂, ?_⟩
    rw [centerOp_eq_diagonal, centerOp_eq_diagonal, centerOp_eq_diagonal, Matrix.diagonal_mul_diagonal]
    simp
  algebraMap_mem' r := by
    refine ⟨fun _ => r, ?_⟩
    rw [centerOp_eq_diagonal]
    ext p q
    by_cases h : p = q
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
  star_mem' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun α => star (c α), ?_⟩
    rw [centerOp_eq_diagonal, centerOp_eq_diagonal, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose]
    rfl

/-! ## Section 2: Proposition 2A — Commutant, Double Commutant, and Center -/

/-- **Proposition 2A(1):** The endogenous commutant `StarSubalgebra.centralizer ℂ A` equals
`commutantSubalgebra I J`. -/
theorem typeI_commutant_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)] :
    StarSubalgebra.centralizer ℂ
        (localSubalgebra I J : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ)) =
      commutantSubalgebra I J := by
  ext M
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro hM
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      have hcomm := (hM (centralProj I J α) (centralProj_mem_local I J α)).1
      have hl : (centralProj I J α * M) ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ =
          M ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ := by
        rw [centralProj, Matrix.diagonal_mul]
        simp
      have hr : (M * centralProj I J α) ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ = 0 := by
        rw [centralProj, Matrix.mul_diagonal]
        simp [hne.symm]
      rw [← hl, hcomm, hr]
    · intro α i i' j j' hne
      have hcomm := (hM (localElem I J α i i) (localElem_mem I J α i i)).1
      have hl : (localElem I J α i i * M) ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ =
          M ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ := by
        simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [localElem_apply_same]
            · intro l _ hl
              simp [localElem_apply_same, hl.symm]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro k _ hk
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [localElem_apply_same, hk]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          rw [localElem_apply_ne_right I J hγα, zero_mul]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      have hr : (M * localElem I J α i i) ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ = 0 := by
        simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun l _ => ?_
        by_cases hγα : γ = α
        · subst hγα
          simp [localElem_apply_same, hne.symm]
        · rw [localElem_apply_ne_left I J hγα, mul_zero]
      rw [← hl, hcomm, hr]
    · intro α i i' j j'
      have hcomm := (hM (localElem I J α i i') (localElem_mem I J α i i')).1
      have hl : (localElem I J α i i' * M) ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ =
          M ⟨α, (i', j)⟩ ⟨α, (i', j')⟩ := by
        simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single i']
          · rw [Finset.sum_eq_single j]
            · simp [localElem_apply_same]
            · intro l _ hl
              simp [localElem_apply_same, hl.symm]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro k _ hk
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [localElem_apply_same, hk]
          · intro hi'; exact absurd (Finset.mem_univ i') hi'
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          rw [localElem_apply_ne_right I J hγα, zero_mul]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      have hr : (M * localElem I J α i i') ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ =
          M ⟨α, (i, j)⟩ ⟨α, (i, j')⟩ := by
        simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j']
            · simp [localElem_apply_same]
            · intro l _ hl
              simp [localElem_apply_same, hl]
            · intro hj'; exact absurd (Finset.mem_univ j') hj'
          · intro k _ hk
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [localElem_apply_same, hk]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          rw [localElem_apply_ne_left I J hγα, mul_zero]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      rw [← hl, hcomm, hr]
  · intro hM A hA
    have hcomm_gen : ∀ X ∈ localSubalgebra I J, X * M = M * X := by
      intro X hX
      ext p q
      rcases p with ⟨α, i, j⟩
      rcases q with ⟨β, i', j'⟩
      by_cases hαβ : α = β
      · subst hαβ
        simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
        have hl : (∑ γ : Λ, ∑ k : I γ, ∑ l : J γ,
            X ⟨α, (i, j)⟩ ⟨γ, (k, l)⟩ * M ⟨γ, (k, l)⟩ ⟨α, (i', j')⟩) =
            X ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ * M ⟨α, (i', j)⟩ ⟨α, (i', j')⟩ := by
          rw [Finset.sum_eq_single α]
          · rw [Finset.sum_eq_single i']
            · rw [Finset.sum_eq_single j]
              · intro l _ hl; rw [hX.2.1 α i i' j l hl.symm, zero_mul]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro k _ hk
              refine Finset.sum_eq_zero fun l _ => ?_
              rw [hM.2.1 α k i' l j' hk, mul_zero]
            · intro hi'; exact absurd (Finset.mem_univ i') hi'
          · intro γ _ hγα
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
            rw [hX.1 α γ i j k l hγα.symm, zero_mul]
          · intro hα; exact absurd (Finset.mem_univ α) hα
        have hr : (∑ γ : Λ, ∑ k : I γ, ∑ l : J γ,
            M ⟨α, (i, j)⟩ ⟨γ, (k, l)⟩ * X ⟨γ, (k, l)⟩ ⟨α, (i', j')⟩) =
            M ⟨α, (i, j)⟩ ⟨α, (i, j')⟩ * X ⟨α, (i, j')⟩ ⟨α, (i', j')⟩ := by
          rw [Finset.sum_eq_single α]
          · rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j']
              · intro l _ hl; rw [hX.2.1 α i i' l j' hl, mul_zero]
              · intro hj'; exact absurd (Finset.mem_univ j') hj'
            · intro k _ hk
              refine Finset.sum_eq_zero fun l _ => ?_
              rw [hM.2.1 α i k j l hk.symm, zero_mul]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro γ _ hγα
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
            rw [hM.1 α γ i j k l hγα.symm, zero_mul]
          · intro hα; exact absurd (Finset.mem_univ α) hα
        rw [hl, hr, hX.2.2 α i i' j j', hM.2.2 α i' i j j', mul_comm]
      · simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
        have hl0 : (∑ γ : Λ, ∑ k : I γ, ∑ l : J γ,
            X ⟨α, (i, j)⟩ ⟨γ, (k, l)⟩ * M ⟨γ, (k, l)⟩ ⟨β, (i', j')⟩) = 0 := by
          refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ =>
            Finset.sum_eq_zero fun l _ => ?_
          by_cases hαγ : α = γ
          · subst hαγ; rw [hM.1 α β k l i' j' hαβ, mul_zero]
          · rw [hX.1 α γ i j k l hαγ, zero_mul]
        have hr0 : (∑ γ : Λ, ∑ k : I γ, ∑ l : J γ,
            M ⟨α, (i, j)⟩ ⟨γ, (k, l)⟩ * X ⟨γ, (k, l)⟩ ⟨β, (i', j')⟩) = 0 := by
          refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ =>
            Finset.sum_eq_zero fun l _ => ?_
          by_cases hαγ : α = γ
          · subst hαγ; rw [hX.1 α β k l i' j' hαβ, mul_zero]
          · rw [hM.1 α γ i j k l hαγ, zero_mul]
        rw [hl0, hr0]
    exact ⟨hcomm_gen A hA, hcomm_gen (star A) (star_mem hA)⟩

/-- **Proposition 2A(3):** Finite-dimensional Type I double commutant theorem `(A')' = A`. -/
theorem typeI_double_commutant {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)] :
    StarSubalgebra.centralizer ℂ
        (commutantSubalgebra I J : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ)) =
      localSubalgebra I J := by
  ext M
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro hM
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hne
      have hcomm := (hM (centralProj I J α) (centralProj_mem_commutant I J α)).1
      have hl : (centralProj I J α * M) ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ =
          M ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ := by
        rw [centralProj, Matrix.diagonal_mul]
        simp
      have hr : (M * centralProj I J α) ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ = 0 := by
        rw [centralProj, Matrix.mul_diagonal]
        simp [hne.symm]
      rw [← hl, hcomm, hr]
    · intro α i i' j j' hne
      have hcomm := (hM (commutantElem I J α j j) (commutantElem_mem I J α j j)).1
      have hl : (commutantElem I J α j j * M) ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ =
          M ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ := by
        simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [commutantElem_apply_same]
            · intro l _ hl
              simp [commutantElem_apply_same, hl]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro k _ hk
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [commutantElem_apply_same, hk.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          rw [commutantElem_apply_ne_right I J hγα, zero_mul]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      have hr : (M * commutantElem I J α j j) ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ = 0 := by
        simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun l _ => ?_
        by_cases hγα : γ = α
        · subst hγα
          simp [commutantElem_apply_same, hne.symm]
        · rw [commutantElem_apply_ne_left I J hγα, mul_zero]
      rw [← hl, hcomm, hr]
    · intro α i i' j j'
      have hcomm := (hM (commutantElem I J α j j') (commutantElem_mem I J α j j')).1
      have hl : (commutantElem I J α j j' * M) ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ =
          M ⟨α, (i, j')⟩ ⟨α, (i', j')⟩ := by
        simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j']
            · simp [commutantElem_apply_same]
            · intro l _ hl
              simp [commutantElem_apply_same, hl]
            · intro hj'; exact absurd (Finset.mem_univ j') hj'
          · intro k _ hk
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [commutantElem_apply_same, hk.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          rw [commutantElem_apply_ne_right I J hγα, zero_mul]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      have hr : (M * commutantElem I J α j j') ⟨α, (i, j)⟩ ⟨α, (i', j')⟩ =
          M ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ := by
        simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single i']
          · rw [Finset.sum_eq_single j]
            · simp [commutantElem_apply_same]
            · intro l _ hl
              simp [commutantElem_apply_same, hl]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro k _ hk
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [commutantElem_apply_same, hk]
          · intro hi'; exact absurd (Finset.mem_univ i') hi'
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          rw [commutantElem_apply_ne_left I J hγα, mul_zero]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      rw [← hl, hcomm, hr]
  · intro hM B hB
    have hB' : B ∈ StarSubalgebra.centralizer ℂ
        (localSubalgebra I J : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ)) := by
      rw [typeI_commutant_eq]; exact hB
    have hsB' : star B ∈ StarSubalgebra.centralizer ℂ
        (localSubalgebra I J : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ)) := by
      rw [typeI_commutant_eq]; exact star_mem hB
    rw [StarSubalgebra.mem_centralizer_iff] at hB' hsB'
    exact ⟨(hB' M hM).1.symm, (hsB' M hM).1.symm⟩

/-- **Proposition 2A(2):** The center `Z(A) = A ⊓ A'` equals `centerAlgebra I J`
(exact `ℂ`-span of minimal central projections `{centralProj I J α}`). -/
theorem typeI_center_eq_span_centralProj {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)] :
    (localSubalgebra I J ⊓
      StarSubalgebra.centralizer ℂ
        (localSubalgebra I J : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ))) =
      centerAlgebra I J := by
  rw [typeI_commutant_eq]
  ext M
  rw [StarSubalgebra.mem_inf]
  constructor
  · rintro ⟨hL, hC⟩
    refine ⟨fun α =>
      M ⟨α, (Classical.arbitrary (I α), Classical.arbitrary (J α))⟩
        ⟨α, (Classical.arbitrary (I α), Classical.arbitrary (J α))⟩, ?_⟩
    rw [centerOp_eq_diagonal]
    ext p q
    rcases p with ⟨α, i, j⟩
    rcases q with ⟨β, i', j'⟩
    by_cases hpq : (⟨α, (i, j)⟩ : SectorIdx I J) = ⟨β, (i', j')⟩
    · have hαβ : α = β := congrArg Sigma.fst hpq
      subst hαβ
      have hii : i = i' := congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp hpq).2)
      have hjj : j = j' := congrArg Prod.snd (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp hpq).2)
      subst hii; subst hjj
      simp only [Matrix.diagonal_apply_eq]
      calc
        M ⟨α, (i, j)⟩ ⟨α, (i, j)⟩
            = M ⟨α, (i, Classical.arbitrary (J α))⟩ ⟨α, (i, Classical.arbitrary (J α))⟩ :=
          hL.2.2 α i i j (Classical.arbitrary (J α))
        _ = M ⟨α, (Classical.arbitrary (I α), Classical.arbitrary (J α))⟩
              ⟨α, (Classical.arbitrary (I α), Classical.arbitrary (J α))⟩ :=
          hC.2.2 α i (Classical.arbitrary (I α)) (Classical.arbitrary (J α)) (Classical.arbitrary (J α))
    · simp only [Matrix.diagonal_apply_ne _ hpq]
      by_cases hαβ : α = β
      · subst hαβ
        by_cases hjj : j = j'
        · subst hjj
          have hii : i ≠ i' := fun h => by subst h; exact hpq rfl
          exact hC.2.1 α i i' j j hii
        · exact hL.2.1 α i i' j j' hjj
      · exact hL.1 α β i j i' j' hαβ
  · rintro ⟨c, rfl⟩
    have hmem_sum : ∀ S : StarSubalgebra ℂ (Matrix (SectorIdx I J) (SectorIdx I J) ℂ),
        (∀ α, centralProj I J α ∈ S) → centerOp I J c ∈ S := by
      intro S hS
      unfold centerOp
      exact sum_mem fun α _ => S.smul_mem (hS α) (c α)
    exact ⟨hmem_sum _ (centralProj_mem_local I J), hmem_sum _ (centralProj_mem_commutant I J)⟩

/-- Linear equivalence `(Λ → ℂ) ≃ₗ[ℂ] centerAlgebra I J` witnessing `Z(A) ≅ ℂ^Λ`. -/
noncomputable def centerLinearEquiv {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)] :
    (Λ → ℂ) ≃ₗ[ℂ] centerAlgebra I J where
  toFun c := ⟨centerOp I J c, ⟨c, rfl⟩⟩
  invFun M α :=
    M.1 ⟨α, (Classical.arbitrary (I α), Classical.arbitrary (J α))⟩
      ⟨α, (Classical.arbitrary (I α), Classical.arbitrary (J α))⟩
  left_inv c := by
    ext α
    simp [centerOp_eq_diagonal]
  right_inv M := by
    rcases M with ⟨M, c, rfl⟩
    apply Subtype.ext
    simp [centerOp_eq_diagonal]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    ext p q
    simp [centerOp_eq_diagonal]
  map_smul' r c := by
    apply Subtype.ext
    ext p q
    change centerOp I J (r • c) p q = (r • centerOp I J c) p q
    rw [centerOp_eq_diagonal, centerOp_eq_diagonal]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [Matrix.diagonal_apply_ne _ hpq]

/-- Exact vector-space dimension `dim_ℂ Z(A) = Fintype.card Λ`. -/
theorem center_finrank_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)] :
    Module.finrank ℂ (centerAlgebra I J) = Fintype.card Λ := by
  rw [← (centerLinearEquiv I J).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-! ## Section 3: Proposition 2B — Conditional Expectations & Classical Edge-Mode Law -/

/-- Kraus operator `(1 / √m_α) ∑_{i ∈ I_α} |α, i, j⟩⟨α, i, k|` for `condExpChannel`. -/
noncomputable def condExpKraus {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Fintype (J α)] (idx : (α : Λ) × (J α × J α)) :
    Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  Matrix.of fun p q =>
    if h : p.1 = idx.1 ∧ q.1 = idx.1 then
      if (h.1 ▸ p.2.1 : I idx.1) = (h.2 ▸ q.2.1 : I idx.1) ∧
         (h.1 ▸ p.2.2 : J idx.1) = idx.2.1 ∧
         (h.2 ▸ q.2.2 : J idx.1) = idx.2.2 then
        ((1 / Real.sqrt (Fintype.card (J idx.1) : ℝ) : ℝ) : ℂ)
      else 0
    else 0

theorem condExpKraus_apply_same {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Fintype (J α)] (α : Λ) (j k : J α) (i i' : I α) (l l' : J α) :
    condExpKraus I J ⟨α, (j, k)⟩ ⟨α, (i, l)⟩ ⟨α, (i', l')⟩ =
      if i = i' ∧ l = j ∧ l' = k then
        ((1 / Real.sqrt (Fintype.card (J α) : ℝ) : ℝ) : ℂ)
      else 0 := by
  simp [condExpKraus]

theorem condExpKraus_apply_ne_left {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Fintype (J α)] {α β : Λ} (h : β ≠ α) (j k : J α)
    (i : I β) (l : J β) (q : SectorIdx I J) :
    condExpKraus I J ⟨α, (j, k)⟩ ⟨β, (i, l)⟩ q = 0 := by
  simp [condExpKraus, h]

theorem condExpKraus_apply_ne_right {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Fintype (J α)] {α γ : Λ} (h : γ ≠ α) (j k : J α)
    (p : SectorIdx I J) (i' : I γ) (l' : J γ) :
    condExpKraus I J ⟨α, (j, k)⟩ p ⟨γ, (i', l')⟩ = 0 := by
  simp [condExpKraus, h]

theorem condExpKraus_conjTranspose {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Fintype (J α)] (α : Λ) (j k : J α) :
    (condExpKraus I J ⟨α, (j, k)⟩)ᴴ = condExpKraus I J ⟨α, (k, j)⟩ := by
  ext p q
  rcases p with ⟨β, i, l⟩
  rcases q with ⟨γ, i', l'⟩
  by_cases hβα : β = α
  · subst hβα
    by_cases hγα : γ = β
    · subst hγα
      simp only [Matrix.conjTranspose_apply, condExpKraus_apply_same]
      by_cases h : i' = i ∧ l' = j ∧ l = k
      · rw [if_pos h, if_pos ⟨h.1.symm, h.2.2, h.2.1⟩]
        simp
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩), star_zero]
    · simp [Matrix.conjTranspose_apply, condExpKraus_apply_ne_right I J hγα,
        condExpKraus_apply_ne_left I J hγα]
  · simp [Matrix.conjTranspose_apply, condExpKraus_apply_ne_right I J hβα,
      condExpKraus_apply_ne_left I J hβα]

/-- Canonical trace-preserving CPTP conditional expectation `E_A` onto `localSubalgebra I J`,
tracing out `J α` and replacing it by `I_{J α} / m_α` while pinching inter-sector coherences. -/
noncomputable def condExpChannel {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)] :
    KrausChannel ((α : Λ) × (J α × J α)) (SectorIdx I J) (SectorIdx I J) where
  kraus := condExpKraus I J
  tp := by
    ext p q
    rcases p with ⟨β, i, l⟩
    rcases q with ⟨γ, i', l'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    by_cases hpq : (⟨β, (i, l)⟩ : SectorIdx I J) = ⟨γ, (i', l')⟩
    · have hβγ : β = γ := congrArg Sigma.fst hpq
      subst hβγ
      have hii : i = i' := congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp hpq).2)
      have hll : l = l' := congrArg Prod.snd (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp hpq).2)
      subst hii; subst hll
      simp only [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single β]
      · have hm_pos : (0 : ℝ) < (Fintype.card (J β) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hmC : (Fintype.card (J β) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        calc
          ∑ j : J β, ∑ k : J β, ∑ x : SectorIdx I J,
              star (condExpKraus I J ⟨β, (j, k)⟩ x ⟨β, (i, l)⟩) *
                condExpKraus I J ⟨β, (j, k)⟩ x ⟨β, (i, l)⟩
              = ∑ j : J β, ∑ k : J β,
                  star (condExpKraus I J ⟨β, (j, k)⟩ ⟨β, (i, j)⟩ ⟨β, (i, l)⟩) *
                    condExpKraus I J ⟨β, (j, k)⟩ ⟨β, (i, j)⟩ ⟨β, (i, l)⟩ := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single (⟨β, (i, j)⟩ : SectorIdx I J)]
            · rintro ⟨δ, i'', l''⟩ _ hx
              by_cases hδβ : δ = β
              · subst hδβ
                have hne : i ≠ i'' ∨ j ≠ l'' := by
                  by_contra hboth
                  push Not at hboth
                  exact hx (by rw [hboth.1, hboth.2])
                rcases hne with hii' | hjl'
                · simp [condExpKraus_apply_same, hii'.symm]
                · simp [condExpKraus_apply_same, hjl'.symm]
              · rw [condExpKraus_apply_ne_left I J hδβ, star_zero, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          _ = ∑ j : J β, ((1 / (Fintype.card (J β) : ℝ) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single l]
            · simp only [condExpKraus_apply_same, true_and, if_true, Complex.star_def,
                Complex.conj_ofReal]
              rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hm_pos)]
            · intro k _ hk
              simp [condExpKraus_apply_same, hk.symm]
            · intro hl; exact absurd (Finset.mem_univ l) hl
          _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
            field_simp [hmC]
      · intro α _ hαβ
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun x _ => ?_
        rw [condExpKraus_apply_ne_right I J hαβ.symm, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ β) hmem
    · simp only [Matrix.one_apply_ne hpq]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases hβα : β = α
      · subst hβα
        by_cases hγα : γ = β
        · subst hγα
          rcases x with ⟨δ, i'', l''⟩
          by_cases hδβ : δ = γ
          · subst hδβ
            have hne_pair : i ≠ i' ∨ l ≠ l' := by
              by_contra hboth
              push Not at hboth
              exact hpq (by rw [hboth.1, hboth.2])
            simp only [condExpKraus_apply_same]
            split_ifs <;> simp_all
          · rw [condExpKraus_apply_ne_left I J hδβ, star_zero, zero_mul]
        · rw [condExpKraus_apply_ne_right I J hγα, mul_zero]
      · rw [condExpKraus_apply_ne_right I J hβα, star_zero, zero_mul]

/-- Explicit entry formula for `(condExpChannel I J).apply X`. -/
theorem condExpChannel_apply_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (condExpChannel I J).apply X =
      localOp I J (fun α => Matrix.of fun i i' =>
        ((1 / (Fintype.card (J α) : ℝ) : ℝ) : ℂ) * ∑ k : J α, X ⟨α, (i, k)⟩ ⟨α, (i', k)⟩) := by
  ext p q
  rcases p with ⟨β, i, l⟩
  rcases q with ⟨γ, i', l'⟩
  simp only [KrausChannel.apply, condExpChannel, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  by_cases hβγ : β = γ
  · subst hβγ
    rw [localOp_apply_same]
    by_cases hll : l = l'
    · subst hll
      rw [if_pos rfl, Matrix.of_apply, Finset.sum_eq_single β]
      · rw [Finset.sum_eq_single l]
        · have hm_pos : (0 : ℝ) < (Fintype.card (J β) : ℝ) :=
            Nat.cast_pos.mpr Fintype.card_pos
          calc
            ∑ k : J β, ∑ x : SectorIdx I J,
                (∑ y : SectorIdx I J, condExpKraus I J ⟨β, (l, k)⟩ ⟨β, (i, l)⟩ y * X y x) *
                  star (condExpKraus I J ⟨β, (l, k)⟩ ⟨β, (i', l)⟩ x)
                = ∑ k : J β,
                    (condExpKraus I J ⟨β, (l, k)⟩ ⟨β, (i, l)⟩ ⟨β, (i, k)⟩ *
                      X ⟨β, (i, k)⟩ ⟨β, (i', k)⟩) *
                      star (condExpKraus I J ⟨β, (l, k)⟩ ⟨β, (i', l)⟩ ⟨β, (i', k)⟩) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_eq_single (⟨β, (i', k)⟩ : SectorIdx I J)]
              · rw [Finset.sum_eq_single (⟨β, (i, k)⟩ : SectorIdx I J)]
                · rintro ⟨δ, i₁, l₁⟩ _ hy
                  by_cases hδβ : δ = β
                  · subst hδβ
                    have hne : i ≠ i₁ ∨ k ≠ l₁ := by
                      by_contra hboth; push Not at hboth; exact hy (by rw [hboth.1, hboth.2])
                    rcases hne with hii' | hkl'
                    · simp [condExpKraus_apply_same, hii']
                    · simp [condExpKraus_apply_same, hkl'.symm]
                  · rw [condExpKraus_apply_ne_right I J hδβ, zero_mul]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · rintro ⟨δ, i₂, l₂⟩ _ hx
                by_cases hδβ : δ = β
                · subst hδβ
                  have hne : i' ≠ i₂ ∨ k ≠ l₂ := by
                    by_contra hboth; push Not at hboth; exact hx (by rw [hboth.1, hboth.2])
                  rcases hne with hii' | hkl'
                  · simp [condExpKraus_apply_same, hii']
                  · simp [condExpKraus_apply_same, hkl'.symm]
                · rw [condExpKraus_apply_ne_right I J hδβ, star_zero, mul_zero]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            _ = ((1 / (Fintype.card (J β) : ℝ) : ℝ) : ℂ) *
                  ∑ k : J β, X ⟨β, (i, k)⟩ ⟨β, (i', k)⟩ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [condExpKraus_apply_same, true_and, if_true, Complex.star_def,
                Complex.conj_ofReal]
              rw [mul_assoc, mul_comm (X ⟨β, (i, k)⟩ ⟨β, (i', k)⟩) _, ← mul_assoc,
                ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hm_pos)]
        · intro j _ hj
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
          rw [Finset.sum_eq_zero, zero_mul]
          intro y _
          rcases y with ⟨δ, i₁, l₁⟩
          by_cases hδβ : δ = β
          · subst hδβ
            simp [condExpKraus_apply_same, hj.symm]
          · rw [condExpKraus_apply_ne_right I J hδβ, zero_mul]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      · intro α _ hαβ
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun x _ => ?_
        rw [condExpKraus_apply_ne_left I J hαβ.symm, star_zero, mul_zero]
      · intro hβ; exact absurd (Finset.mem_univ β) hβ
    · rw [if_neg hll]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases hβα : β = α
      · subst hβα
        by_cases hjl : l = j
        · subst hjl
          rcases x with ⟨δ, i₂, l₂⟩
          by_cases hδβ : δ = β
          · subst hδβ
            simp [condExpKraus_apply_same, Ne.symm hll]
          · rw [condExpKraus_apply_ne_right I J hδβ, star_zero, mul_zero]
        · rw [Finset.sum_eq_zero, zero_mul]
          intro y _
          rcases y with ⟨δ, i₁, l₁⟩
          by_cases hδβ : δ = β
          · subst hδβ
            simp [condExpKraus_apply_same, hjl]
          · rw [condExpKraus_apply_ne_right I J hδβ, zero_mul]
      · rw [condExpKraus_apply_ne_left I J hβα, star_zero, mul_zero]
  · rw [localOp_apply_ne I J _ hβγ]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases hγα : γ = α
    · subst hγα
      rw [Finset.sum_eq_zero, zero_mul]
      intro y _
      rw [condExpKraus_apply_ne_left I J hβγ, zero_mul]
    · rw [condExpKraus_apply_ne_left I J hγα, star_zero, mul_zero]

theorem condExpChannel_apply_mem {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (condExpChannel I J).apply X ∈ localSubalgebra I J := by
  rw [condExpChannel_apply_eq]
  exact localOp_mem I J _

theorem condExpChannel_apply_eq_self {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    {A : Matrix (SectorIdx I J) (SectorIdx I J) ℂ} (hA : A ∈ localSubalgebra I J) :
    (condExpChannel I J).apply A = A := by
  rw [condExpChannel_apply_eq]
  ext p q
  rcases p with ⟨α, i, j⟩
  rcases q with ⟨β, i', j'⟩
  by_cases hαβ : α = β
  · subst hαβ
    rw [localOp_apply_same]
    by_cases hjj : j = j'
    · subst hjj
      rw [if_pos rfl, Matrix.of_apply]
      have hsum : ∑ k : J α, A ⟨α, (i, k)⟩ ⟨α, (i', k)⟩ =
          ∑ _k : J α, A ⟨α, (i, j)⟩ ⟨α, (i', j)⟩ :=
        Finset.sum_congr rfl fun k _ => hA.2.2 α i i' k j
      rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmC : (Fintype.card (J α) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      field_simp [hmC]
    · rw [if_neg hjj, hA.2.1 α i i' j j' hjj]
  · rw [localOp_apply_ne I J _ hαβ, hA.1 α β i j i' j' hαβ]

theorem condExpChannel_idempotent {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (condExpChannel I J).apply ((condExpChannel I J).apply X) = (condExpChannel I J).apply X :=
  condExpChannel_apply_eq_self I J (condExpChannel_apply_mem I J X)

theorem condExpChannel_adjoint_eq_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (condExpChannel I J).adjoint X = (condExpChannel I J).apply X := by
  unfold KrausChannel.adjoint KrausChannel.apply condExpChannel
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 := condExpKraus_conjTranspose I J α j k
  have h2 := condExpKraus_conjTranspose I J α k j
  rw [h1, ← h2]

theorem condExpChannel_adjoint_eq_self {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    {A : Matrix (SectorIdx I J) (SectorIdx I J) ℂ} (hA : A ∈ localSubalgebra I J) :
    (condExpChannel I J).adjoint A = A := by
  rw [condExpChannel_adjoint_eq_apply]
  exact condExpChannel_apply_eq_self I J hA

theorem condExpChannel_preserves_expectation {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    {A : Matrix (SectorIdx I J) (SectorIdx I J) ℂ} (hA : A ∈ localSubalgebra I J)
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (A * (condExpChannel I J).apply X).trace = (A * X).trace := by
  rw [← (condExpChannel I J).trace_adjoint_eq A X, condExpChannel_adjoint_eq_self I J hA]

/-- **Proposition 2B(1):** `condExpChannel I J` is a trace-preserving CPTP conditional expectation
projecting onto `localSubalgebra I J` and preserving all `localSubalgebra I J` expectations. -/
theorem condExp_is_cptp_projection {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)] :
    (∀ X, (condExpChannel I J).apply X ∈ localSubalgebra I J) ∧
    (∀ A ∈ localSubalgebra I J, (condExpChannel I J).apply A = A) ∧
    (∀ X, (condExpChannel I J).apply ((condExpChannel I J).apply X) = (condExpChannel I J).apply X) ∧
    (∀ A ∈ localSubalgebra I J, ∀ X, (A * (condExpChannel I J).apply X).trace = (A * X).trace) :=
  ⟨condExpChannel_apply_mem I J, fun _ hA => condExpChannel_apply_eq_self I J hA,
   condExpChannel_idempotent I J, fun _ hA => condExpChannel_preserves_expectation I J hA⟩

/-- Kraus operator `(1 / √n_α) ∑_{j ∈ J_α} |α, i, j⟩⟨α, i', j|` for `commutantCondExpChannel`. -/
noncomputable def commutantCondExpKraus {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Fintype (I α)] (idx : (α : Λ) × (I α × I α)) :
    Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  Matrix.of fun p q =>
    if h : p.1 = idx.1 ∧ q.1 = idx.1 then
      if (h.1 ▸ p.2.2 : J idx.1) = (h.2 ▸ q.2.2 : J idx.1) ∧
         (h.1 ▸ p.2.1 : I idx.1) = idx.2.1 ∧
         (h.2 ▸ q.2.1 : I idx.1) = idx.2.2 then
        ((1 / Real.sqrt (Fintype.card (I idx.1) : ℝ) : ℝ) : ℂ)
      else 0
    else 0

theorem commutantCondExpKraus_apply_same {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Fintype (I α)] (α : Λ) (i₀ i₁ : I α) (i i' : I α) (l l' : J α) :
    commutantCondExpKraus I J ⟨α, (i₀, i₁)⟩ ⟨α, (i, l)⟩ ⟨α, (i', l')⟩ =
      if l = l' ∧ i = i₀ ∧ i' = i₁ then
        ((1 / Real.sqrt (Fintype.card (I α) : ℝ) : ℝ) : ℂ)
      else 0 := by
  simp [commutantCondExpKraus]

theorem commutantCondExpKraus_apply_ne_left {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Fintype (I α)] {α β : Λ} (h : β ≠ α) (i₀ i₁ : I α)
    (i : I β) (l : J β) (q : SectorIdx I J) :
    commutantCondExpKraus I J ⟨α, (i₀, i₁)⟩ ⟨β, (i, l)⟩ q = 0 := by
  simp [commutantCondExpKraus, h]

theorem commutantCondExpKraus_apply_ne_right {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Fintype (I α)] {α γ : Λ} (h : γ ≠ α) (i₀ i₁ : I α)
    (p : SectorIdx I J) (i' : I γ) (l' : J γ) :
    commutantCondExpKraus I J ⟨α, (i₀, i₁)⟩ p ⟨γ, (i', l')⟩ = 0 := by
  simp [commutantCondExpKraus, h]

theorem commutantCondExpKraus_conjTranspose {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    [∀ α, Fintype (I α)] (α : Λ) (i₀ i₁ : I α) :
    (commutantCondExpKraus I J ⟨α, (i₀, i₁)⟩)ᴴ = commutantCondExpKraus I J ⟨α, (i₁, i₀)⟩ := by
  ext p q
  rcases p with ⟨β, i, l⟩
  rcases q with ⟨γ, i', l'⟩
  by_cases hβα : β = α
  · subst hβα
    by_cases hγα : γ = β
    · subst hγα
      simp only [Matrix.conjTranspose_apply, commutantCondExpKraus_apply_same]
      by_cases h : l' = l ∧ i' = i₀ ∧ i = i₁
      · rw [if_pos h, if_pos ⟨h.1.symm, h.2.2, h.2.1⟩]
        simp
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩), star_zero]
    · simp [Matrix.conjTranspose_apply, commutantCondExpKraus_apply_ne_right I J hγα,
        commutantCondExpKraus_apply_ne_left I J hγα]
  · simp [Matrix.conjTranspose_apply, commutantCondExpKraus_apply_ne_right I J hβα,
      commutantCondExpKraus_apply_ne_left I J hβα]

/-- Canonical trace-preserving CPTP conditional expectation `E_{A'}` onto `commutantSubalgebra I J`,
tracing out `I α` and replacing it by `I_{I α} / n_α` while pinching inter-sector coherences. -/
noncomputable def commutantCondExpChannel {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] :
    KrausChannel ((α : Λ) × (I α × I α)) (SectorIdx I J) (SectorIdx I J) where
  kraus := commutantCondExpKraus I J
  tp := by
    ext p q
    rcases p with ⟨β, i, l⟩
    rcases q with ⟨γ, i', l'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    by_cases hpq : (⟨β, (i, l)⟩ : SectorIdx I J) = ⟨γ, (i', l')⟩
    · have hβγ : β = γ := congrArg Sigma.fst hpq
      subst hβγ
      have hii : i = i' := congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp hpq).2)
      have hll : l = l' := congrArg Prod.snd (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp hpq).2)
      subst hii; subst hll
      simp only [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single β]
      · have hn_pos : (0 : ℝ) < (Fintype.card (I β) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hnC : (Fintype.card (I β) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        calc
          ∑ i₀ : I β, ∑ i₁ : I β, ∑ x : SectorIdx I J,
              star (commutantCondExpKraus I J ⟨β, (i₀, i₁)⟩ x ⟨β, (i, l)⟩) *
                commutantCondExpKraus I J ⟨β, (i₀, i₁)⟩ x ⟨β, (i, l)⟩
              = ∑ i₀ : I β, ∑ i₁ : I β,
                  star (commutantCondExpKraus I J ⟨β, (i₀, i₁)⟩ ⟨β, (i₀, l)⟩ ⟨β, (i, l)⟩) *
                    commutantCondExpKraus I J ⟨β, (i₀, i₁)⟩ ⟨β, (i₀, l)⟩ ⟨β, (i, l)⟩ := by
            refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.sum_eq_single (⟨β, (i₀, l)⟩ : SectorIdx I J)]
            · rintro ⟨δ, i'', l''⟩ _ hx
              by_cases hδβ : δ = β
              · subst hδβ
                have hne : i₀ ≠ i'' ∨ l ≠ l'' := by
                  by_contra hboth; push Not at hboth; exact hx (by rw [hboth.1, hboth.2])
                rcases hne with hii' | hll'
                · simp [commutantCondExpKraus_apply_same, hii'.symm]
                · simp [commutantCondExpKraus_apply_same, hll'.symm]
              · rw [commutantCondExpKraus_apply_ne_left I J hδβ, star_zero, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          _ = ∑ i₀ : I β, ((1 / (Fintype.card (I β) : ℝ) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i₀ _ => ?_
            rw [Finset.sum_eq_single i]
            · simp only [commutantCondExpKraus_apply_same, true_and, if_true, Complex.star_def,
                Complex.conj_ofReal]
              rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hn_pos)]
            · intro i₁ _ hi₁
              simp [commutantCondExpKraus_apply_same, hi₁.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
            field_simp [hnC]
      · intro α _ hαβ
        refine Finset.sum_eq_zero fun i₀ _ => Finset.sum_eq_zero fun i₁ _ =>
          Finset.sum_eq_zero fun x _ => ?_
        rw [commutantCondExpKraus_apply_ne_right I J hαβ.symm, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ β) hmem
    · simp only [Matrix.one_apply_ne hpq]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun i₀ _ =>
        Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases hβα : β = α
      · subst hβα
        by_cases hγα : γ = β
        · subst hγα
          rcases x with ⟨δ, i'', l''⟩
          by_cases hδβ : δ = γ
          · subst hδβ
            have hne_pair : i ≠ i' ∨ l ≠ l' := by
              by_contra hboth; push Not at hboth; exact hpq (by rw [hboth.1, hboth.2])
            simp only [commutantCondExpKraus_apply_same]
            split_ifs <;> simp_all
          · rw [commutantCondExpKraus_apply_ne_left I J hδβ, star_zero, zero_mul]
        · rw [commutantCondExpKraus_apply_ne_right I J hγα, mul_zero]
      · rw [commutantCondExpKraus_apply_ne_right I J hβα, star_zero, zero_mul]

/-- Explicit entry formula for `(commutantCondExpChannel I J).apply X`. -/
theorem commutantCondExpChannel_apply_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (commutantCondExpChannel I J).apply X =
      commutantOp I J (fun α => Matrix.of fun j j' =>
        ((1 / (Fintype.card (I α) : ℝ) : ℝ) : ℂ) * ∑ k : I α, X ⟨α, (k, j)⟩ ⟨α, (k, j')⟩) := by
  ext p q
  rcases p with ⟨β, i, l⟩
  rcases q with ⟨γ, i', l'⟩
  simp only [KrausChannel.apply, commutantCondExpChannel, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  by_cases hβγ : β = γ
  · subst hβγ
    rw [commutantOp_apply_same]
    by_cases hii : i = i'
    · subst hii
      rw [if_pos rfl, Matrix.of_apply, Finset.sum_eq_single β]
      · rw [Finset.sum_eq_single i]
        · have hn_pos : (0 : ℝ) < (Fintype.card (I β) : ℝ) :=
            Nat.cast_pos.mpr Fintype.card_pos
          calc
            ∑ k : I β, ∑ x : SectorIdx I J,
                (∑ y : SectorIdx I J, commutantCondExpKraus I J ⟨β, (i, k)⟩ ⟨β, (i, l)⟩ y * X y x) *
                  star (commutantCondExpKraus I J ⟨β, (i, k)⟩ ⟨β, (i, l')⟩ x)
                = ∑ k : I β,
                    (commutantCondExpKraus I J ⟨β, (i, k)⟩ ⟨β, (i, l)⟩ ⟨β, (k, l)⟩ *
                      X ⟨β, (k, l)⟩ ⟨β, (k, l')⟩) *
                      star (commutantCondExpKraus I J ⟨β, (i, k)⟩ ⟨β, (i, l')⟩ ⟨β, (k, l')⟩) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_eq_single (⟨β, (k, l')⟩ : SectorIdx I J)]
              · rw [Finset.sum_eq_single (⟨β, (k, l)⟩ : SectorIdx I J)]
                · rintro ⟨δ, i₁, l₁⟩ _ hy
                  by_cases hδβ : δ = β
                  · subst hδβ
                    have hne : l ≠ l₁ ∨ k ≠ i₁ := by
                      by_contra hboth; push Not at hboth; exact hy (by rw [hboth.1, hboth.2])
                    rcases hne with hll' | hki'
                    · simp [commutantCondExpKraus_apply_same, hll']
                    · simp [commutantCondExpKraus_apply_same, hki'.symm]
                  · rw [commutantCondExpKraus_apply_ne_right I J hδβ, zero_mul]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · rintro ⟨δ, i₂, l₂⟩ _ hx
                by_cases hδβ : δ = β
                · subst hδβ
                  have hne : l' ≠ l₂ ∨ k ≠ i₂ := by
                    by_contra hboth; push Not at hboth; exact hx (by rw [hboth.1, hboth.2])
                  rcases hne with hll' | hki'
                  · simp [commutantCondExpKraus_apply_same, hll']
                  · simp [commutantCondExpKraus_apply_same, hki'.symm]
                · rw [commutantCondExpKraus_apply_ne_right I J hδβ, star_zero, mul_zero]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            _ = ((1 / (Fintype.card (I β) : ℝ) : ℝ) : ℂ) *
                  ∑ k : I β, X ⟨β, (k, l)⟩ ⟨β, (k, l')⟩ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [commutantCondExpKraus_apply_same, true_and, if_true, Complex.star_def,
                Complex.conj_ofReal]
              rw [mul_assoc, mul_comm (X ⟨β, (k, l)⟩ ⟨β, (k, l')⟩) _, ← mul_assoc,
                ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hn_pos)]
        · intro i₀ _ hi₀
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
          rw [Finset.sum_eq_zero, zero_mul]
          intro y _
          rcases y with ⟨δ, i₁, l₁⟩
          by_cases hδβ : δ = β
          · subst hδβ
            simp [commutantCondExpKraus_apply_same, hi₀.symm]
          · rw [commutantCondExpKraus_apply_ne_right I J hδβ, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro α _ hαβ
        refine Finset.sum_eq_zero fun i₀ _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun x _ => ?_
        rw [commutantCondExpKraus_apply_ne_left I J hαβ.symm, star_zero, mul_zero]
      · intro hβ; exact absurd (Finset.mem_univ β) hβ
    · rw [if_neg hii]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun i₀ _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases hβα : β = α
      · subst hβα
        by_cases hii₀ : i = i₀
        · subst hii₀
          rcases x with ⟨δ, i₂, l₂⟩
          by_cases hδβ : δ = β
          · subst hδβ
            simp [commutantCondExpKraus_apply_same, Ne.symm hii]
          · rw [commutantCondExpKraus_apply_ne_right I J hδβ, star_zero, mul_zero]
        · rw [Finset.sum_eq_zero, zero_mul]
          intro y _
          rcases y with ⟨δ, i₁, l₁⟩
          by_cases hδβ : δ = β
          · subst hδβ
            simp [commutantCondExpKraus_apply_same, hii₀]
          · rw [commutantCondExpKraus_apply_ne_right I J hδβ, zero_mul]
      · rw [commutantCondExpKraus_apply_ne_left I J hβα, star_zero, mul_zero]
  · rw [commutantOp_apply_ne I J _ hβγ]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun i₀ _ =>
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases hγα : γ = α
    · subst hγα
      rw [Finset.sum_eq_zero, zero_mul]
      intro y _
      rw [commutantCondExpKraus_apply_ne_left I J hβγ, zero_mul]
    · rw [commutantCondExpKraus_apply_ne_left I J hγα, star_zero, mul_zero]

theorem commutantCondExpChannel_apply_mem {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (commutantCondExpChannel I J).apply X ∈ commutantSubalgebra I J := by
  rw [commutantCondExpChannel_apply_eq]
  exact commutantOp_mem I J _

theorem commutantCondExpChannel_apply_eq_self {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    {B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ} (hB : B ∈ commutantSubalgebra I J) :
    (commutantCondExpChannel I J).apply B = B := by
  rw [commutantCondExpChannel_apply_eq]
  ext p q
  rcases p with ⟨α, i, j⟩
  rcases q with ⟨β, i', j'⟩
  by_cases hαβ : α = β
  · subst hαβ
    rw [commutantOp_apply_same]
    by_cases hii : i = i'
    · subst hii
      rw [if_pos rfl, Matrix.of_apply]
      have hsum : ∑ k : I α, B ⟨α, (k, j)⟩ ⟨α, (k, j')⟩ =
          ∑ _k : I α, B ⟨α, (i, j)⟩ ⟨α, (i, j')⟩ :=
        Finset.sum_congr rfl fun k _ => hB.2.2 α k i j j'
      rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hnC : (Fintype.card (I α) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      field_simp [hnC]
    · rw [if_neg hii, hB.2.1 α i i' j j' hii]
  · rw [commutantOp_apply_ne I J _ hαβ, hB.1 α β i j i' j' hαβ]

theorem commutantCondExpChannel_idempotent {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (commutantCondExpChannel I J).apply ((commutantCondExpChannel I J).apply X) =
      (commutantCondExpChannel I J).apply X :=
  commutantCondExpChannel_apply_eq_self I J (commutantCondExpChannel_apply_mem I J X)

theorem commutantCondExpChannel_adjoint_eq_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (commutantCondExpChannel I J).adjoint X = (commutantCondExpChannel I J).apply X := by
  unfold KrausChannel.adjoint KrausChannel.apply commutantCondExpChannel
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 := commutantCondExpKraus_conjTranspose I J α j k
  have h2 := commutantCondExpKraus_conjTranspose I J α k j
  rw [h1, ← h2]

theorem commutantCondExpChannel_preserves_expectation {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    {B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ} (hB : B ∈ commutantSubalgebra I J)
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (B * (commutantCondExpChannel I J).apply X).trace = (B * X).trace := by
  rw [← (commutantCondExpChannel I J).trace_adjoint_eq B X,
    commutantCondExpChannel_adjoint_eq_apply, commutantCondExpChannel_apply_eq_self I J hB]

/-- **Proposition 2B(2):** Classical edge-mode sector distribution `edgeLaw ρ : FinDist Λ`
induced by `ρ : DensityState (SectorIdx I J)` via `(Tr(P_α ρ)).re`. -/
noncomputable def edgeLaw {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (ρ : DensityState (SectorIdx I J)) : ObservationalFidelity.FinDist Λ where
  w α := (centralProj I J α * ρ.mat).trace.re
  nonneg α :=
    (isPosSemidef_of_starProjection (centralProj_isStarProjection I J α)).trace_mul_nonneg ρ.psd
  sum_eq_one := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      (centralProj_isOrthoProjFamily I J).2.1, Matrix.one_mul, ρ.trace_re]

theorem edgeLaw_condExp_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (ρ : DensityState (SectorIdx I J)) :
    edgeLaw I J ((condExpChannel I J).applyDensity ρ) = edgeLaw I J ρ := by
  refine ObservationalFidelity.FinDist.ext fun α => ?_
  change (centralProj I J α * (condExpChannel I J).apply ρ.mat).trace.re =
    (centralProj I J α * ρ.mat).trace.re
  rw [condExpChannel_preserves_expectation I J (centralProj_mem_local I J α)]

theorem edgeLaw_commutantCondExp_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (ρ : DensityState (SectorIdx I J)) :
    edgeLaw I J ((commutantCondExpChannel I J).applyDensity ρ) = edgeLaw I J ρ := by
  refine ObservationalFidelity.FinDist.ext fun α => ?_
  change (centralProj I J α * (commutantCondExpChannel I J).apply ρ.mat).trace.re =
    (centralProj I J α * ρ.mat).trace.re
  rw [commutantCondExpChannel_preserves_expectation I J (centralProj_mem_commutant I J α)]

theorem centralProj_mul_trace_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (ρ : DensityState (SectorIdx I J)) (α : Λ) :
    (centralProj I J α * ρ.mat).trace = ((edgeLaw I J ρ).w α : ℂ) := by
  have him : (centralProj I J α * ρ.mat).trace.im = 0 :=
    (isPosSemidef_of_starProjection (centralProj_isStarProjection I J α)).trace_mul_im_zero ρ.psd
  exact Complex.ext rfl (by simp [him])

theorem centralProj_mul_trace_eq_sum {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) (α : Λ) :
    (centralProj I J α * X).trace = ∑ i : I α, ∑ j : J α, X ⟨α, (i, j)⟩ ⟨α, (i, j)⟩ := by
  rw [centralProj, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single α]
  · simp
  · intro γ _ hγα
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    simp [hγα]
  · intro hα; exact absurd (Finset.mem_univ α) hα

/-- Center expectation equals integration against `edgeLaw`: `Tr(centerOp c * ρ) = ∑ α, c α * (edgeLaw ρ).w α`. -/
theorem center_expectation_eq_edgeLaw {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (c : Λ → ℂ) (ρ : DensityState (SectorIdx I J)) :
    (centerOp I J c * ρ.mat).trace = ∑ α : Λ, c α * ((edgeLaw I J ρ).w α : ℂ) := by
  unfold centerOp
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, centralProj_mul_trace_eq]

/-- Composing `E_{A'}` and `E_A` projects any density state onto the center `Z(A)` with weights
`(edgeLaw ρ).w α / (|I α| * |J α|)`. -/
theorem condExp_commutantCondExp_eq_center {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (ρ : DensityState (SectorIdx I J)) :
    (commutantCondExpChannel I J).apply ((condExpChannel I J).apply ρ.mat) =
      centerOp I J (fun α =>
        (((edgeLaw I J ρ).w α / ((Fintype.card (I α) : ℝ) * (Fintype.card (J α) : ℝ)) : ℝ) : ℂ)) := by
  rw [condExpChannel_apply_eq, commutantCondExpChannel_apply_eq, centerOp_eq_diagonal]
  ext p q
  rcases p with ⟨α, i, j⟩
  rcases q with ⟨β, i', j'⟩
  by_cases hαβ : α = β
  · subst hαβ
    rw [commutantOp_apply_same]
    by_cases hii : i = i'
    · subst hii
      by_cases hjj : j = j'
      · subst hjj
        simp only [if_true, Matrix.of_apply, localOp_apply_same, Matrix.diagonal_apply_eq]
        have hsum : ∑ k : I α, ∑ l : J α, ρ.mat ⟨α, (k, l)⟩ ⟨α, (k, l)⟩ =
            ((edgeLaw I J ρ).w α : ℂ) := by
          rw [← centralProj_mul_trace_eq_sum I J ρ.mat α, centralProj_mul_trace_eq]
        have hmul :
            (∑ k : I α, ((1 / (Fintype.card (J α) : ℝ) : ℝ) : ℂ) *
                ∑ l : J α, ρ.mat ⟨α, (k, l)⟩ ⟨α, (k, l)⟩) =
              ((1 / (Fintype.card (J α) : ℝ) : ℝ) : ℂ) * ((edgeLaw I J ρ).w α : ℂ) := by
          rw [← Finset.mul_sum, hsum]
        rw [hmul]
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_natCast]
        ring
      · have hne : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨α, (i, j')⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hjj (congrArg Prod.snd hp)
        simp [localOp_apply_same, hjj]
    · simp [hii]
  · have hne : (⟨α, (i, j)⟩ : SectorIdx I J) ≠ ⟨β, (i', j')⟩ := by
      intro h; exact hαβ (congrArg Sigma.fst h)
    rw [commutantOp_apply_ne I J _ hαβ, Matrix.diagonal_apply_ne _ hne]

/-! ## Section 4: Proposition 2C — Endogenous OpenComponents, Blindness, Healing & Witnesses -/

/-- State space `DensityState × ℕ` (quantum density matrix paired with silence counter). -/
abbrev QState {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] : Type :=
  DensityState (SectorIdx I J) × ℕ

/-- Private internal port sites `(α : Λ) × (I α × I α)` induced by `localSubalgebra I J`. -/
abbrev IntA {Λ : Type} (I : Λ → Type) : Type :=
  (α : Λ) × (I α × I α)

/-- Quantized `A`-observation readout over `IntA I`. -/
abbrev ObsA {Λ : Type} (I : Λ → Type) : Type :=
  IntA I → ℕ

/-- `A`-local CPTP disturbance channels whose Kraus operators belong to `localSubalgebra I J`. -/
abbrev DistA {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (κA : Type) [Fintype κA] [DecidableEq κA] : Type :=
  { Φ : KrausChannel κA (SectorIdx I J) (SectorIdx I J) // ∀ k, Φ.kraus k ∈ localSubalgebra I J }

/-- Private internal port sites `(α : Λ) × (J α × J α)` induced by `commutantSubalgebra I J`. -/
abbrev IntA' {Λ : Type} (J : Λ → Type) : Type :=
  (α : Λ) × (J α × J α)

/-- Quantized `A'`-observation readout over `IntA' J`. -/
abbrev ObsA' {Λ : Type} (J : Λ → Type) : Type :=
  IntA' J → ℕ

/-- `A'`-local CPTP disturbance channels whose Kraus operators belong to `commutantSubalgebra I J`. -/
abbrev DistA' {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (κA' : Type) [Fintype κA'] [DecidableEq κA'] : Type :=
  { Ψ : KrausChannel κA' (SectorIdx I J) (SectorIdx I J) // ∀ k, Ψ.kraus k ∈ commutantSubalgebra I J }

/-- Quantized local readout `obsA` on `IntA I` using `condExpChannel I J`. -/
noncomputable def obsA {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (scale : ℕ) (ρ : DensityState (SectorIdx I J)) (x : IntA I) : ℕ :=
  let j₀ := Classical.arbitrary (J x.1)
  Nat.floor ((scale : ℝ) * ‖((condExpChannel I J).apply ρ.mat) ⟨x.1, (x.2.1, j₀)⟩ ⟨x.1, (x.2.2, j₀)⟩‖)

theorem obsA_indep_j {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (scale : ℕ) (ρ : DensityState (SectorIdx I J)) (x : IntA I) (j : J x.1) :
    obsA I J scale ρ x =
      Nat.floor ((scale : ℝ) * ‖((condExpChannel I J).apply ρ.mat) ⟨x.1, (x.2.1, j)⟩ ⟨x.1, (x.2.2, j)⟩‖) := by
  have hmem := condExpChannel_apply_mem I J ρ.mat
  simp only [obsA, hmem.2.2 x.1 x.2.1 x.2.2 (Classical.arbitrary (J x.1)) j]

/-- Quantized commutant readout `obsA'` on `IntA' J` using `commutantCondExpChannel I J`. -/
noncomputable def obsA' {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (scale : ℕ) (ρ : DensityState (SectorIdx I J)) (y : IntA' J) : ℕ :=
  let i₀ := Classical.arbitrary (I y.1)
  Nat.floor ((scale : ℝ) * ‖((commutantCondExpChannel I J).apply ρ.mat) ⟨y.1, (i₀, y.2.1)⟩ ⟨y.1, (i₀, y.2.2)⟩‖)

theorem obsA'_indep_i {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (scale : ℕ) (ρ : DensityState (SectorIdx I J)) (y : IntA' J) (i : I y.1) :
    obsA' I J scale ρ y =
      Nat.floor ((scale : ℝ) * ‖((commutantCondExpChannel I J).apply ρ.mat) ⟨y.1, (i, y.2.1)⟩ ⟨y.1, (i, y.2.2)⟩‖) := by
  have hmem := commutantCondExpChannel_apply_mem I J ρ.mat
  simp only [obsA', hmem.2.2 y.1 (Classical.arbitrary (I y.1)) i y.2.1 y.2.2]

/-- Endogenous local-algebra component `C_A` exposing only `Ext := Λ` (central edge modes)
and keeping `IntA` private. -/
noncomputable def inducedLocalComponent {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (κA : Type) [Fintype κA] [DecidableEq κA]
    (scale : ℕ) (HA : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
    (warnA : ℕ) (threshA : ℝ) :
    Becoming.OpenComposition.OpenComponent
      (QState I J) (ObsA I) (DistA I J κA) (IntA I) Λ where
  next s oa Φ := (Φ.val.applyDensity s.1, if oa.2 then 0 else s.2 + 1)
  drawInt s x := obsA I J scale s.1 x
  drawExt s α := Nat.floor ((scale : ℝ) * (edgeLaw I J s.1).w α)
  emitAlarm _ obs := decide (∃ x, warnA ≤ obs x)
  silenceLoad s := s.2
  favours s := threshA ≤ (HA * s.1.mat).trace.re

/-- Endogenous commutant component `C_{A'}` sharing only `Ext := Λ` with `C_A` and holding
private commutant sites `IntA'`. -/
noncomputable def inducedCommutantComponent {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (κA' : Type) [Fintype κA'] [DecidableEq κA']
    (scale : ℕ) (HA' : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
    (warnA' : ℕ) (threshA' : ℝ) :
    Becoming.OpenComposition.OpenComponent
      (QState I J) (ObsA' J) (DistA' I J κA') (IntA' J) Λ where
  next s oa Ψ := (Ψ.val.applyDensity s.1, if oa.2 then 0 else s.2 + 1)
  drawInt s y := obsA' I J scale s.1 y
  drawExt s α := Nat.floor ((scale : ℝ) * (edgeLaw I J s.1).w α)
  emitAlarm _ obs := decide (∃ y, warnA' ≤ obs y)
  silenceLoad s := s.2
  favours s := threshA' ≤ (HA' * s.1.mat).trace.re

/-- Direct horizontal composition `OpenComponent.compose C_A C_{A'}` glued along the endogenous
central edge-mode boundary `Ext := Λ`. -/
noncomputable def composedSubalgebraComponent {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (κA κA' : Type) [Fintype κA] [DecidableEq κA] [Fintype κA'] [DecidableEq κA']
    (scale : ℕ) (HA HA' : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
    (warnA warnA' : ℕ) (threshA threshA' : ℝ) :
    Becoming.OpenComposition.OpenComponent
      (QState I J × QState I J) (ObsA I × ObsA' J) (DistA I J κA × DistA' I J κA')
      (Sum (IntA I) (IntA' J)) Λ :=
  Becoming.OpenComposition.OpenComponent.compose
    (inducedLocalComponent I J κA scale HA warnA threshA)
    (inducedCommutantComponent I J κA' scale HA' warnA' threshA')

/-- Any `A'`-local Kraus channel has trivial adjoint action on `A` and leaves all `A`-expectations,
`condExpChannel`, `edgeLaw`, and `inducedLocalComponent` readouts/preferences invariant. -/
theorem commutantChannel_preserves_local {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    {κA' : Type} [Fintype κA'] [DecidableEq κA']
    (Ψ : DistA' I J κA') :
    (∀ A ∈ localSubalgebra I J, Ψ.val.adjoint A = A) ∧
    (∀ A ∈ localSubalgebra I J, ∀ X, (A * Ψ.val.apply X).trace = (A * X).trace) ∧
    (∀ X, (condExpChannel I J).apply (Ψ.val.apply X) = (condExpChannel I J).apply X) ∧
    (∀ ρ : DensityState (SectorIdx I J), edgeLaw I J (Ψ.val.applyDensity ρ) = edgeLaw I J ρ) := by
  have hadj : ∀ A ∈ localSubalgebra I J, Ψ.val.adjoint A = A := by
    intro A hA
    unfold KrausChannel.adjoint
    have hcomm : ∀ k : κA', A * Ψ.val.kraus k = Ψ.val.kraus k * A := by
      intro k
      have hk : Ψ.val.kraus k ∈ StarSubalgebra.centralizer ℂ
          (localSubalgebra I J : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ)) := by
        rw [typeI_commutant_eq I J]; exact Ψ.property k
      rw [StarSubalgebra.mem_centralizer_iff] at hk
      exact (hk A hA).1
    calc
      ∑ k : κA', (Ψ.val.kraus k)ᴴ * A * Ψ.val.kraus k
          = ∑ k : κA', (Ψ.val.kraus k)ᴴ * Ψ.val.kraus k * A := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_assoc, hcomm k, ← Matrix.mul_assoc]
      _ = (∑ k : κA', (Ψ.val.kraus k)ᴴ * Ψ.val.kraus k) * A := (Finset.sum_mul _ _ _).symm
      _ = 1 * A := by rw [Ψ.val.tp]
      _ = A := Matrix.one_mul A
  have hexp : ∀ A ∈ localSubalgebra I J, ∀ X, (A * Ψ.val.apply X).trace = (A * X).trace := by
    intro A hA X
    rw [← Ψ.val.trace_adjoint_eq A X, hadj A hA]
  have hcond : ∀ X, (condExpChannel I J).apply (Ψ.val.apply X) = (condExpChannel I J).apply X := by
    intro X
    rw [condExpChannel_apply_eq, condExpChannel_apply_eq]
    congr 1
    ext α i i'
    simp only [Matrix.of_apply]
    congr 1
    have htr : ∀ M : Matrix (SectorIdx I J) (SectorIdx I J) ℂ,
        (localElem I J α i' i * M).trace = ∑ k : J α, M ⟨α, (i, k)⟩ ⟨α, (i', k)⟩ := by
      intro M
      change (∑ p : (γ : Λ) × (I γ × J γ), (localElem I J α i' i * M) p p) = _
      rw [Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type, Matrix.mul_apply]
      rw [Finset.sum_eq_single α]
      · rw [Finset.sum_eq_single i']
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single (⟨α, (i, k)⟩ : SectorIdx I J)]
          · simp [localElem_apply_same]
          · rintro ⟨γ, i₁, l₁⟩ _ hy
            by_cases hγα : γ = α
            · subst hγα
              have hne : i ≠ i₁ ∨ k ≠ l₁ := by
                by_contra hboth; push Not at hboth; exact hy (by rw [hboth.1, hboth.2])
              simp only [localElem_apply_same]
              split_ifs <;> simp_all
            · rw [localElem_apply_ne_right I J hγα, zero_mul]
          · intro hk; exact absurd (Finset.mem_univ _) hk
        · intro i₂ _ hi₂
          refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun y _ => ?_
          rcases y with ⟨γ, i₁, l₁⟩
          by_cases hγα : γ = α
          · subst hγα
            simp only [localElem_apply_same]
            split_ifs <;> simp_all
          · rw [localElem_apply_ne_right I J hγα, zero_mul]
        · intro hi'; exact absurd (Finset.mem_univ i') hi'
      · intro γ _ hγα
        refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun l _ =>
          Finset.sum_eq_zero fun y _ => ?_
        rw [localElem_apply_ne_left I J hγα, zero_mul]
      · intro hα; exact absurd (Finset.mem_univ α) hα
    rw [← htr (Ψ.val.apply X), ← htr X, hexp _ (localElem_mem I J α i' i) X]
  have hedge : ∀ ρ : DensityState (SectorIdx I J),
      edgeLaw I J (Ψ.val.applyDensity ρ) = edgeLaw I J ρ := by
    intro ρ
    refine ObservationalFidelity.FinDist.ext fun α => ?_
    change (centralProj I J α * Ψ.val.apply ρ.mat).trace.re = (centralProj I J α * ρ.mat).trace.re
    rw [hexp _ (centralProj_mem_local I J α) ρ.mat]
  exact ⟨hadj, hexp, hcond, hedge⟩

/-- Explicit witness matrix `B ∈ commutantSubalgebra I J \ centerAlgebra I J` acting as
Pauli-X on `{j₀, j₁}` in sector `α₀`. -/
def drainWitnessOp {Λ : Type} [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) : Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  commutantElem I J α₀ j₀ j₁ + commutantElem I J α₀ j₁ j₀

theorem drainWitnessOp_mem_commutant {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) :
    drainWitnessOp I J α₀ j₀ j₁ ∈ commutantSubalgebra I J :=
  add_mem (commutantElem_mem I J α₀ j₀ j₁) (commutantElem_mem I J α₀ j₁ j₀)

theorem commutantElem_conjTranspose {Λ : Type} [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) :
    (commutantElem I J α₀ j₀ j₁)ᴴ = commutantElem I J α₀ j₁ j₀ := by
  ext p q
  rcases p with ⟨α, i, j⟩
  rcases q with ⟨β, i', j'⟩
  simp only [Matrix.conjTranspose_apply]
  by_cases hα₀ : α = α₀
  · subst hα₀
    by_cases hβ₀ : β = α
    · subst hβ₀
      simp only [commutantElem_apply_same]
      by_cases h : i' = i ∧ j' = j₀ ∧ j = j₁
      · rw [if_pos h, if_pos ⟨h.1.symm, h.2.2, h.2.1⟩, star_one]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩), star_zero]
    · rw [commutantElem_apply_ne_left I J hβ₀, commutantElem_apply_ne_right I J hβ₀, star_zero]
  · rw [commutantElem_apply_ne_right I J hα₀, commutantElem_apply_ne_left I J hα₀, star_zero]

theorem drainWitnessOp_isHermitian {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) :
    IsHermitian (drainWitnessOp I J α₀ j₀ j₁) := by
  rw [drainWitnessOp, IsHermitian, Matrix.conjTranspose_add,
    commutantElem_conjTranspose, commutantElem_conjTranspose, add_comm]

theorem drainWitnessOp_not_mem_center {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    drainWitnessOp I J α₀ j₀ j₁ ∉ centerAlgebra I J := by
  rintro ⟨c, hc⟩
  let i₀ := Classical.arbitrary (I α₀)
  have hentry := congrFun (congrFun hc ⟨α₀, (i₀, j₀)⟩) ⟨α₀, (i₀, j₁)⟩
  have hne_idx : (⟨α₀, (i₀, j₀)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := by
    intro h
    have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
    exact hne (congrArg Prod.snd hp)
  rw [centerOp_eq_diagonal, Matrix.diagonal_apply_ne _ hne_idx] at hentry
  simp only [drainWitnessOp, Matrix.add_apply, commutantElem_apply_same, hne, hne.symm,
    and_self, and_false, ↓reduceIte, add_zero] at hentry
  exact one_ne_zero hentry

/-- Pinching Kraus channel on `(α, j) : (α : Λ) × J α` inside `commutantSubalgebra I J`. -/
noncomputable def commutantPinchChannel {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] :
    DistA' I J ((α : Λ) × J α) :=
  ⟨{ kraus := fun idx => commutantElem I J idx.1 idx.2 idx.2
     tp := by
       ext p q
       rcases p with ⟨α, i, j⟩
       rcases q with ⟨β, i', j'⟩
       simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
       rw [Fintype.sum_sigma]
       by_cases hpq : (⟨α, (i, j)⟩ : SectorIdx I J) = ⟨β, (i', j')⟩
       · have hαβ : α = β := congrArg Sigma.fst hpq
         subst hαβ
         have hii : i = i' := congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp hpq).2)
         have hjj : j = j' := congrArg Prod.snd (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp hpq).2)
         subst hii; subst hjj
         simp only [Matrix.one_apply_eq]
         rw [Finset.sum_eq_single α]
         · rw [Finset.sum_eq_single j]
           · rw [Finset.sum_eq_single (⟨α, (i, j)⟩ : SectorIdx I J)]
             · simp [commutantElem_apply_same]
             · rintro ⟨δ, i₁, l₁⟩ _ hx
               by_cases hδα : δ = α
               · subst hδα
                 have hne : i ≠ i₁ ∨ j ≠ l₁ := by
                   by_contra hboth; push Not at hboth; exact hx (by rw [hboth.1, hboth.2])
                 simp only [commutantElem_apply_same]
                 split_ifs <;> simp_all
               · rw [commutantElem_apply_ne_left I J hδα, star_zero, zero_mul]
             · intro hmem; exact absurd (Finset.mem_univ _) hmem
           · intro l _ hl
             refine Finset.sum_eq_zero fun x _ => ?_
             rcases x with ⟨δ, i₁, l₁⟩
             by_cases hδα : δ = α
             · subst hδα
               simp [commutantElem_apply_same, hl.symm]
             · rw [commutantElem_apply_ne_left I J hδα, star_zero, zero_mul]
           · intro hj; exact absurd (Finset.mem_univ j) hj
         · intro γ _ hγα
           refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun x _ => ?_
           rw [commutantElem_apply_ne_right I J hγα.symm, mul_zero]
         · intro hα; exact absurd (Finset.mem_univ α) hα
       · simp only [Matrix.one_apply_ne hpq]
         refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun l _ =>
           Finset.sum_eq_zero fun x _ => ?_
         by_cases hγα : γ = α
         · subst hγα
           by_cases hβα : β = γ
           · subst hβα
             rcases x with ⟨δ, i₁, l₁⟩
             by_cases hδβ : δ = β
             · subst hδβ
               have hne : i ≠ i' ∨ j ≠ j' := by
                 by_contra hboth; push Not at hboth; exact hpq (by rw [hboth.1, hboth.2])
               simp only [commutantElem_apply_same]
               split_ifs <;> simp_all
             · rw [commutantElem_apply_ne_left I J hδβ, star_zero, zero_mul]
           · rw [commutantElem_apply_ne_right I J hβα, mul_zero]
         · rw [commutantElem_apply_ne_right I J (Ne.symm hγα), star_zero, zero_mul] },
   fun idx => commutantElem_mem I J idx.1 idx.2 idx.2⟩

theorem commutantPinchChannel_apply_offDiag_J {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) {α β : Λ} (i : I α) (j : J α)
    (i' : I β) (j' : J β) (h : α ≠ β ∨ (∃ hαβ : α = β, hαβ ▸ j ≠ j')) :
    (commutantPinchChannel I J).val.apply X ⟨α, (i, j)⟩ ⟨β, (i', j')⟩ = 0 := by
  simp only [commutantPinchChannel, KrausChannel.apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_sigma]
  dsimp only
  refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun l _ =>
    Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hγα : γ = α
  · subst γ
    by_cases hβγ : β = α
    · subst β
      rcases y with ⟨δ, i₁, l₁⟩
      rcases x with ⟨ε, i₂, l₂⟩
      by_cases hδα : δ = α
      · subst δ
        by_cases hεα : ε = α
        · subst hεα
          simp only [commutantElem_apply_same]
          split_ifs with h1 h2
          · rcases h with hne | ⟨_, hjj⟩
            · exact absurd rfl hne
            · exact absurd (h1.2.1.trans h2.2.1.symm) hjj
          · simp
          · simp
          · simp
        · rw [commutantElem_apply_ne_right I J hεα, star_zero, mul_zero]
      · rw [commutantElem_apply_ne_right I J hδα, zero_mul, zero_mul]
    · rw [commutantElem_apply_ne_left I J hβγ, star_zero, mul_zero]
  · rw [commutantElem_apply_ne_left I J (Ne.symm hγα), zero_mul, zero_mul]

theorem drainWitnessOp_mul_pinch_trace {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) (X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (drainWitnessOp I J α₀ j₀ j₁ * (commutantPinchChannel I J).val.apply X).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  rcases p with ⟨α, i, j⟩
  rcases q with ⟨β, i', j'⟩
  by_cases hα₀ : α = α₀
  · subst α
    by_cases hβ₀ : β = α₀
    · subst β
      by_cases hjj : j = j'
      · subst hjj
        simp only [drainWitnessOp, Matrix.add_apply, commutantElem_apply_same]
        by_cases hj0 : j = j₀
        · subst hj0; simp [hne]
        · simp [hj0]
      · rw [commutantPinchChannel_apply_offDiag_J I J X i' j' i j (Or.inr ⟨rfl, Ne.symm hjj⟩),
          mul_zero]
    · rw [drainWitnessOp, Matrix.add_apply, commutantElem_apply_ne_right I J hβ₀,
        commutantElem_apply_ne_right I J hβ₀, add_zero, zero_mul]
  · rw [drainWitnessOp, Matrix.add_apply, commutantElem_apply_ne_left I J hα₀,
      commutantElem_apply_ne_left I J hα₀, add_zero, zero_mul]

theorem drainWitnessOp_sq_isPosSemidef {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    IsPosSemidef (1 - drainWitnessOp I J α₀ j₀ j₁ * drainWitnessOp I J α₀ j₀ j₁) := by
  let B := drainWitnessOp I J α₀ j₀ j₁
  have hBB : B * B = commutantElem I J α₀ j₀ j₀ + commutantElem I J α₀ j₁ j₁ := by
    ext p q
    rcases p with ⟨α, i, j⟩
    rcases q with ⟨β, i', j'⟩
    by_cases hαβ : α = β
    · subst hαβ
      by_cases hα₀ : α = α₀
      · subst hα₀
        simp only [Matrix.mul_apply, Matrix.add_apply]
        rw [Fintype.sum_sigma]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α]
        · by_cases hii : i = i'
          · subst hii
            rw [Finset.sum_eq_single i]
            · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
              have hj1_mem : j₁ ∈ Finset.univ.erase j₀ :=
                Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₁⟩
              rw [← Finset.add_sum_erase _ _ hj1_mem]
              have hz : ∑ l ∈ (Finset.univ.erase j₀).erase j₁,
                  B ⟨α, (i, j)⟩ ⟨α, (i, l)⟩ * B ⟨α, (i, l)⟩ ⟨α, (i, j')⟩ = 0 := by
                refine Finset.sum_eq_zero fun l hl => ?_
                have hl1 : l ≠ j₁ := (Finset.mem_erase.mp hl).1
                have hl0 : l ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
                simp only [B, drainWitnessOp, Matrix.add_apply, commutantElem_apply_same]
                by_cases h1 : j = j₀ ∧ l = j₁
                · exact absurd h1.2 hl1
                · by_cases h2 : j = j₁ ∧ l = j₀
                  · exact absurd h2.2 hl0
                  · simp [h1, h2]
              rw [hz, add_zero]
              simp only [B, drainWitnessOp, Matrix.add_apply, commutantElem_apply_same]
              by_cases hj0 : j = j₀ <;> by_cases hj1 : j = j₁ <;>
                by_cases hj0' : j' = j₀ <;> by_cases hj1' : j' = j₁ <;>
                simp [hj0, hj1, hj0', hj1', hne, Ne.symm hne]
            · intro k _ hk
              refine Finset.sum_eq_zero fun l _ => ?_
              simp [B, drainWitnessOp, commutantElem_apply_same, hk.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · simp only [commutantElem_apply_same, hii, false_and, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
            by_cases hik : i = k
            · subst hik; simp [B, drainWitnessOp, commutantElem_apply_same, hii]
            · simp [B, drainWitnessOp, commutantElem_apply_same, hik]
        · intro γ _ hγα
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          simp [B, drainWitnessOp, commutantElem_apply_ne_right I J hγα]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      · simp only [Matrix.add_apply, B, drainWitnessOp]
        rw [commutantElem_apply_ne_left I J hα₀, commutantElem_apply_ne_left I J hα₀, add_zero]
        simp only [Matrix.mul_apply]
        rw [Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun x _ => ?_
        simp only [Matrix.add_apply]
        rw [commutantElem_apply_ne_left I J hα₀, commutantElem_apply_ne_left I J hα₀, add_zero, zero_mul]
    · simp only [Matrix.mul_apply, Matrix.add_apply]
      have hl : (∑ x : SectorIdx I J, B ⟨α, (i, j)⟩ x * B x ⟨β, (i', j')⟩) = 0 := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases hγα : γ = α₀
        · subst hγα
          by_cases hβγ : β = γ
          · subst hβγ
            have hαγ : α ≠ β := hαβ
            simp [B, drainWitnessOp, commutantElem_apply_ne_left I J hαγ]
          · simp [B, drainWitnessOp, commutantElem_apply_ne_right I J hβγ]
        · simp [B, drainWitnessOp, commutantElem_apply_ne_right I J hγα]
      rw [hl]
      simp [commutantElem, commutantOp_apply_ne I J _ hαβ]
  have hdiag_idem : ∀ j : J α₀,
      commutantElem I J α₀ j j * commutantElem I J α₀ j j = commutantElem I J α₀ j j := by
    intro j
    ext p q; rcases p with ⟨α, i, l⟩; rcases q with ⟨β, i', l'⟩
    simp only [Matrix.mul_apply]
    by_cases hα : α = α₀
    · subst α
      by_cases hβ : β = α₀
      · subst β
        rw [Fintype.sum_sigma]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single α₀]
        · rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp only [commutantElem_apply_same]
              by_cases hii : i = i' <;> by_cases hlj : l = j <;> by_cases hlj' : l' = j <;>
                simp [hii, hlj, hlj']
            · intro k _ hk; simp [commutantElem_apply_same, hk]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro k _ hk; refine Finset.sum_eq_zero fun l₁ _ => ?_
            simp [commutantElem_apply_same, hk.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro γ _ hγα; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l₁ _ => ?_
          rw [commutantElem_apply_ne_right I J hγα, zero_mul]
        · intro hα; exact absurd (Finset.mem_univ α₀) hα
      · rw [commutantElem_apply_ne_right I J hβ]
        refine Finset.sum_eq_zero fun x _ => ?_
        rcases x with ⟨γ, k, l₁⟩
        by_cases hγ : γ = α₀
        · subst γ; rw [commutantElem_apply_ne_right I J hβ, mul_zero]
        · rw [commutantElem_apply_ne_right I J hγ, zero_mul]
    · rw [commutantElem_apply_ne_left I J hα]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [commutantElem_apply_ne_left I J hα, zero_mul]
  have hdiag_orth : ∀ j a : J α₀, j ≠ a →
      commutantElem I J α₀ j j * commutantElem I J α₀ a a = 0 := by
    intro j a hja
    ext p q; rcases p with ⟨α, i, l⟩; rcases q with ⟨β, i', l'⟩
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨γ, k, l₁⟩
    by_cases hγ : γ = α₀
    · subst γ
      by_cases hα : α = α₀
      · subst α
        by_cases hβ : β = α₀
        · subst β
          simp only [commutantElem_apply_same]
          split_ifs with h1 h2
          · exact absurd (h1.2.2.symm.trans h2.2.1) hja
          · simp
          · simp
          · simp
        · rw [commutantElem_apply_ne_right I J hβ, mul_zero]
      · rw [commutantElem_apply_ne_left I J hα, zero_mul]
    · rw [commutantElem_apply_ne_right I J hγ, zero_mul]
  have hP_proj : IsStarProjection (commutantElem I J α₀ j₀ j₀ + commutantElem I J α₀ j₁ j₁) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, mul_add, add_mul, add_mul, hdiag_idem j₀, hdiag_idem j₁,
        hdiag_orth j₀ j₁ hne, hdiag_orth j₁ j₀ hne.symm, add_zero, zero_add]
    · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
        commutantElem_conjTranspose, commutantElem_conjTranspose]
  rw [show drainWitnessOp I J α₀ j₀ j₁ * drainWitnessOp I J α₀ j₀ j₁ =
      commutantElem I J α₀ j₀ j₀ + commutantElem I J α₀ j₁ j₁ from hBB]
  exact isPosSemidef_of_starProjection hP_proj.one_sub

theorem drainWitnessOp_abs_trace_le_one {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) (σ : DensityState (SectorIdx I J)) :
    |(drainWitnessOp I J α₀ j₀ j₁ * σ.mat).trace.re| ≤ 1 := by
  have h1 := σ.psd.abs_trace_mul_le_trace
    (drainWitnessOp_isHermitian I J α₀ j₀ j₁)
    (drainWitnessOp_sq_isPosSemidef I J α₀ hne)
  rw [σ.trace_re] at h1
  exact h1

/-- Pure superposition state `(1/√2)(|α₀, i₀, j₀⟩ + |α₀, i₀, j₁⟩)` witnessing `B`-coherence. -/
noncomputable def drainWitnessState {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) : DensityState (SectorIdx I J) :=
  let i₀ := Classical.arbitrary (I α₀)
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let v : SectorIdx I J → ℂ :=
    fun p => if p = ⟨α₀, (i₀, j₀)⟩ ∨ p = ⟨α₀, (i₀, j₁)⟩ then c else 0
  have hv : star v ⬝ᵥ v = 1 := by
    have hne_p : (⟨α₀, (i₀, j₀)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := by
      intro h
      have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
      exact hne (congrArg Prod.snd hp)
    have hsum : (∑ p : SectorIdx I J, star (v p) * v p) =
        star (v ⟨α₀, (i₀, j₀)⟩) * v ⟨α₀, (i₀, j₀)⟩ +
          star (v ⟨α₀, (i₀, j₁)⟩) * v ⟨α₀, (i₀, j₁)⟩ := by
      have hp01 : (⟨α₀, (i₀, j₀)⟩ : SectorIdx I J) ∈ (Finset.univ : Finset (SectorIdx I J)) :=
        Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ _ hp01]
      have hp1_mem : (⟨α₀, (i₀, j₁)⟩ : SectorIdx I J) ∈
          (Finset.univ.erase ⟨α₀, (i₀, j₀)⟩ : Finset (SectorIdx I J)) :=
        Finset.mem_erase.mpr ⟨hne_p.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hp1_mem]
      have hrest : ∑ p ∈ (Finset.univ.erase ⟨α₀, (i₀, j₀)⟩).erase ⟨α₀, (i₀, j₁)⟩,
          star (v p) * v p = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have h1 : p ≠ ⟨α₀, (i₀, j₁)⟩ := (Finset.mem_erase.mp hp).1
        have h0 : p ≠ ⟨α₀, (i₀, j₀)⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        simp [v, h0, h1]
      rw [hrest, add_zero]
    change (∑ p : SectorIdx I J, star (v p) * v p) = 1
    rw [hsum]
    simp only [v, true_or, or_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, c]
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  DensityState.pure v hv

/-- **Proposition 2C(1) (`commutant_drain_blind_to_local`):**
Every `A'`-local channel `Ψ` preserves ALL `A`-expectations, `E_A`, `edgeLaw`, and `C_A`
readouts/preferences; yet whenever some sector has `m_{α₀} ≥ 2` (`j₀ ≠ j₁ : J α₀`), there exist
a Hermitian observable `B ∈ A' \ Z(A)`, state `ρ`, and `A'`-local channel `Ψ` such that `B`
drains strictly from `1` to `0` while `C_A` is completely blind. -/
theorem commutant_drain_blind_to_local {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (κA : Type) [Fintype κA] [DecidableEq κA]
    (scale : ℕ) {HA : Matrix (SectorIdx I J) (SectorIdx I J) ℂ} (hHA : HA ∈ localSubalgebra I J)
    (warnA : ℕ) (threshA : ℝ)
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    ∃ (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
      (ρ : DensityState (SectorIdx I J))
      (Ψ : DistA' I J ((α : Λ) × J α)),
      IsHermitian B ∧
      B ∈ commutantSubalgebra I J ∧
      B ∉ centerAlgebra I J ∧
      (∀ A ∈ localSubalgebra I J, (A * Ψ.val.apply ρ.mat).trace = (A * ρ.mat).trace) ∧
      (inducedLocalComponent I J κA scale HA warnA threshA).drawInt (Ψ.val.applyDensity ρ, 0) =
        (inducedLocalComponent I J κA scale HA warnA threshA).drawInt (ρ, 0) ∧
      (inducedLocalComponent I J κA scale HA warnA threshA).drawExt (Ψ.val.applyDensity ρ, 0) =
        (inducedLocalComponent I J κA scale HA warnA threshA).drawExt (ρ, 0) ∧
      ((inducedLocalComponent I J κA scale HA warnA threshA).favours (Ψ.val.applyDensity ρ, 0) ↔
        (inducedLocalComponent I J κA scale HA warnA threshA).favours (ρ, 0)) ∧
      (B * ρ.mat).trace.re = 1 ∧
      (B * Ψ.val.apply ρ.mat).trace.re = 0 := by
  let B := drainWitnessOp I J α₀ j₀ j₁
  let ρ := drainWitnessState I J α₀ hne
  let Ψ := commutantPinchChannel I J
  refine ⟨B, ρ, Ψ, drainWitnessOp_isHermitian I J α₀ j₀ j₁,
    drainWitnessOp_mem_commutant I J α₀ j₀ j₁,
    drainWitnessOp_not_mem_center I J α₀ hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    exact (commutantChannel_preserves_local I J Ψ).2.1 A hA ρ.mat
  · ext x
    change obsA I J scale (Ψ.val.applyDensity ρ) x = obsA I J scale ρ x
    simp only [obsA, KrausChannel.applyDensity]
    rw [(commutantChannel_preserves_local I J Ψ).2.2.1 ρ.mat]
  · ext α
    change Nat.floor ((scale : ℝ) * (edgeLaw I J (Ψ.val.applyDensity ρ)).w α) =
      Nat.floor ((scale : ℝ) * (edgeLaw I J ρ).w α)
    rw [(commutantChannel_preserves_local I J Ψ).2.2.2 ρ]
  · change threshA ≤ (HA * Ψ.val.apply ρ.mat).trace.re ↔ threshA ≤ (HA * ρ.mat).trace.re
    rw [(commutantChannel_preserves_local I J Ψ).2.1 HA hHA ρ.mat]
  · let i₀ := Classical.arbitrary (I α₀)
    have hne_p : (⟨α₀, (i₀, j₀)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := by
      intro h
      have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
      exact hne (congrArg Prod.snd hp)
    have htr : (B * ρ.mat).trace = 1 := by
      change (drainWitnessOp I J α₀ j₀ j₁ * (drainWitnessState I J α₀ hne).mat).trace = 1
      rw [drainWitnessState, DensityState.pure_mul_trace]
      simp only [dotProduct, Matrix.mulVec]
      have hsplit : ∀ f : SectorIdx I J → ℂ,
          (∀ p, p ≠ ⟨α₀, (i₀, j₀)⟩ → p ≠ ⟨α₀, (i₀, j₁)⟩ → f p = 0) →
          ∑ p : SectorIdx I J, f p = f ⟨α₀, (i₀, j₀)⟩ + f ⟨α₀, (i₀, j₁)⟩ := by
        intro f hf
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨α₀, (i₀, j₀)⟩)]
        have hp1 : (⟨α₀, (i₀, j₁)⟩ : SectorIdx I J) ∈
            Finset.univ.erase ⟨α₀, (i₀, j₀)⟩ :=
          Finset.mem_erase.mpr ⟨hne_p.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ f hp1]
        have hz : ∑ p ∈ (Finset.univ.erase ⟨α₀, (i₀, j₀)⟩).erase ⟨α₀, (i₀, j₁)⟩, f p = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          exact hf p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Finset.mem_erase.mp hp).1
        rw [hz, add_zero]
      have houter : (∑ p : SectorIdx I J,
          star (if p = ⟨α₀, (i₀, j₀)⟩ ∨ p = ⟨α₀, (i₀, j₁)⟩
            then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
            ∑ q : SectorIdx I J, drainWitnessOp I J α₀ j₀ j₁ p q *
              (if q = ⟨α₀, (i₀, j₀)⟩ ∨ q = ⟨α₀, (i₀, j₁)⟩
                then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        rw [hsplit]
        · have hinner0 : (∑ q : SectorIdx I J, drainWitnessOp I J α₀ j₀ j₁ ⟨α₀, (i₀, j₀)⟩ q *
              (if q = ⟨α₀, (i₀, j₀)⟩ ∨ q = ⟨α₀, (i₀, j₁)⟩
                then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)) =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
            rw [hsplit]
            · simp [drainWitnessOp, commutantElem_apply_same, hne, hne.symm]
            · intro q hq0 hq1; simp [hq0, hq1]
          have hinner1 : (∑ q : SectorIdx I J, drainWitnessOp I J α₀ j₀ j₁ ⟨α₀, (i₀, j₁)⟩ q *
              (if q = ⟨α₀, (i₀, j₀)⟩ ∨ q = ⟨α₀, (i₀, j₁)⟩
                then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)) =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
            rw [hsplit]
            · simp [drainWitnessOp, commutantElem_apply_same, hne, hne.symm]
            · intro q hq0 hq1; simp [hq0, hq1]
          simp only [true_or, or_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          rw [hinner0, hinner1]
        · intro p hp0 hp1; simp [hp0, hp1]
      change (∑ p : SectorIdx I J,
          star (if p = ⟨α₀, (i₀, j₀)⟩ ∨ p = ⟨α₀, (i₀, j₁)⟩
            then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
            ∑ q : SectorIdx I J, drainWitnessOp I J α₀ j₀ j₁ p q *
              (if q = ⟨α₀, (i₀, j₀)⟩ ∨ q = ⟨α₀, (i₀, j₁)⟩
                then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)) = 1
      rw [houter, ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [htr]; simp
  · rw [drainWitnessOp_mul_pinch_trace I J α₀ hne ρ.mat]; simp

/-- Widened local observable component exposing `B`-readout `Nat.floor (scale * |(B * ρ).trace.re|)`
on `Option (IntA I)` (`none` = widened `B` port, `some x` = original `IntA I` ports) and resetting
to safe quenched state upon alarm `oa.2 = true`. -/
noncomputable def widenedLocalComponent {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (κA : Type) [Fintype κA] [DecidableEq κA]
    (scale : ℕ) (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
    (safeState : DensityState (SectorIdx I J)) :
    Becoming.OpenComposition.OpenComponent
      (QState I J) (Option (IntA I) → ℕ) (DistA I J κA) (Option (IntA I)) Λ where
  next s oa Φ :=
    if oa.2 then (safeState, 0) else (Φ.val.applyDensity s.1, s.2 + 1)
  drawInt s
    | none => Nat.floor ((scale : ℝ) * |(B * s.1.mat).trace.re|)
    | some x => obsA I J scale s.1 x
  drawExt s α := Nat.floor ((scale : ℝ) * (edgeLaw I J s.1).w α)
  emitAlarm _ obs := decide (obs none = 0)
  silenceLoad _ := 0
  favours s := 1 ≤ Nat.floor ((scale : ℝ) * |(B * s.1.mat).trace.re|)

/-- Entry bound `‖ρ.mat p q‖ ≤ 1` for every `DensityState`. -/
theorem densityState_entry_norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (p q : n) : ‖ρ.mat p q‖ ≤ 1 := by
  have hdiag_le : ∀ r : n, (ρ.mat r r).re ≤ 1 := fun r => by
    have htr : ρ.mat.trace.re = 1 := ρ.trace_re
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] at htr
    have hle : (ρ.mat r r).re ≤ ∑ i : n, (ρ.mat i i).re :=
      Finset.single_le_sum (fun i _ => ρ.psd.diag_nonneg i) (Finset.mem_univ r)
    linarith
  have hre_sq : (ρ.mat p q).re ^ 2 + (ρ.mat p q).im ^ 2 ≤ (ρ.mat p p).re * (ρ.mat q q).re := by
    by_cases hpq : p = q
    · subst hpq
      rw [ρ.isHermitian.diag_im_zero p]
      have h0 : 0 ≤ (ρ.mat p p).re := ρ.psd.diag_nonneg p
      nlinarith
    · have hquad : ∀ t : ℝ, ∀ ζ : ℂ, ‖ζ‖ = 1 →
          0 ≤ (ρ.mat p p).re + 2 * t * (ζ * ρ.mat p q).re + t ^ 2 * (ρ.mat q q).re := by
        intro t ζ hζ
        let v : n → ℂ := Pi.single p 1 + (t : ℂ) • ζ • Pi.single q 1
        have hq := ρ.psd.2 v
        have hstar : star v = Pi.single p 1 + (t : ℂ) • star ζ • Pi.single q 1 := by
          ext k
          dsimp only [v]
          simp only [Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul,
            Complex.star_def, Complex.conj_ofReal]
          by_cases hkp : k = p
          · subst hkp; simp [hpq]
          · by_cases hkq : k = q
            · subst hkq; simp [Ne.symm hpq, mul_comm]
            · simp [hkp, hkq]
        have hcol : ∀ a b : n, (Pi.single a (1 : ℂ) : n → ℂ) ⬝ᵥ ρ.mat.col b = ρ.mat a b :=
          fun a b => by simp [dotProduct, Pi.single_apply]
        have hqp : ρ.mat q p = star (ρ.mat p q) := ρ.isHermitian.apply_conj p q
        have hζsq : star ζ * ζ = 1 := by
          have hns : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ]; norm_num
          rw [mul_comm, Complex.star_def, Complex.mul_conj, hns, Complex.ofReal_one]
        have hval : star v ⬝ᵥ (ρ.mat *ᵥ v) =
            ρ.mat p p + (t : ℂ) * (ζ * ρ.mat p q + star (ζ * ρ.mat p q)) +
              (t : ℂ) * (t : ℂ) * ρ.mat q q := by
          rw [hstar]
          dsimp [v]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
            add_dotProduct, add_dotProduct]
          simp only [dotProduct_smul, smul_dotProduct, Matrix.mulVec_single, MulOpposite.op_one,
            one_smul, smul_eq_mul, hcol, Complex.real_smul, hqp, ← Complex.star_def]
          calc
            ρ.mat p p + (t : ℂ) * (star ζ * star (ρ.mat p q)) +
                ((t : ℂ) * (ζ * ρ.mat p q) + (t : ℂ) * (ζ * ((t : ℂ) * (star ζ * ρ.mat q q))))
                = ρ.mat p p + (t : ℂ) * (ζ * ρ.mat p q + star (ζ * ρ.mat p q)) +
                    (t : ℂ) * (t : ℂ) * (star ζ * ζ) * ρ.mat q q := by
                  simp only [star_mul]; ring
            _ = ρ.mat p p + (t : ℂ) * (ζ * ρ.mat p q + star (ζ * ρ.mat p q)) +
                  (t : ℂ) * (t : ℂ) * ρ.mat q q := by rw [hζsq, mul_one]
        rw [hval] at hq
        have hre : (ρ.mat p p + (t : ℂ) * (ζ * ρ.mat p q + star (ζ * ρ.mat p q)) +
              (t : ℂ) * (t : ℂ) * ρ.mat q q).re =
            (ρ.mat p p).re + 2 * t * (ζ * ρ.mat p q).re + t ^ 2 * (ρ.mat q q).re := by
          have himq : (ρ.mat q q).im = 0 := ρ.isHermitian.diag_im_zero q
          simp [Complex.add_re, Complex.mul_re, Complex.conj_re, himq]
          ring
        linarith
      by_cases hzero : ρ.mat p q = 0
      · rw [hzero]; simp [mul_nonneg (ρ.psd.diag_nonneg p) (ρ.psd.diag_nonneg q)]
      · have hnorm_pos : 0 < ‖ρ.mat p q‖ := norm_pos_iff.mpr hzero
        let ζ : ℂ := star (ρ.mat p q) / (‖ρ.mat p q‖ : ℂ)
        have hζ_norm : ‖ζ‖ = 1 := by
          simp [ζ, Complex.norm_real, div_self (ne_of_gt hnorm_pos)]
        have hζ_mul : (ζ * ρ.mat p q).re = ‖ρ.mat p q‖ := by
          have h1 : star (ρ.mat p q) * ρ.mat p q = ((‖ρ.mat p q‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc
            (ζ * ρ.mat p q).re
                = ((star (ρ.mat p q) * ρ.mat p q) / (‖ρ.mat p q‖ : ℂ)).re := by
                  dsimp [ζ]; rw [div_mul_eq_mul_div]
            _ = (((‖ρ.mat p q‖ ^ 2 / ‖ρ.mat p q‖ : ℝ) : ℂ)).re := by
                  rw [h1]; simp [Complex.ofReal_div, Complex.ofReal_pow]
            _ = ‖ρ.mat p q‖ := by
                  simp [pow_two, mul_div_cancel_right₀ _ (ne_of_gt hnorm_pos)]
        have hdisc : ∀ t : ℝ, 0 ≤ (ρ.mat p p).re + 2 * t * ‖ρ.mat p q‖ + t ^ 2 * (ρ.mat q q).re :=
          fun t => by simpa [hζ_mul] using hquad t ζ hζ_norm
        have hqq_nonneg : 0 ≤ (ρ.mat q q).re := ρ.psd.diag_nonneg q
        by_cases hqq0 : (ρ.mat q q).re = 0
        · have hbad := hdisc (-((ρ.mat p p).re + 1) / (2 * ‖ρ.mat p q‖))
          rw [hqq0, mul_zero, add_zero] at hbad
          have h2 : 2 * (-((ρ.mat p p).re + 1) / (2 * ‖ρ.mat p q‖)) * ‖ρ.mat p q‖ =
              -((ρ.mat p p).re + 1) := by field_simp
          linarith
        · have hqq_pos : 0 < (ρ.mat q q).re := lt_of_le_of_ne hqq_nonneg (Ne.symm hqq0)
          have hmin := hdisc (-‖ρ.mat p q‖ / (ρ.mat q q).re)
          have hmul_eq :
              (ρ.mat p p).re + 2 * (-‖ρ.mat p q‖ / (ρ.mat q q).re) * ‖ρ.mat p q‖ +
                (-‖ρ.mat p q‖ / (ρ.mat q q).re) ^ 2 * (ρ.mat q q).re =
              (ρ.mat p p).re - ‖ρ.mat p q‖ ^ 2 / (ρ.mat q q).re := by
            field_simp [ne_of_gt hqq_pos]; ring
          rw [hmul_eq] at hmin
          have hle_div : ‖ρ.mat p q‖ ^ 2 / (ρ.mat q q).re ≤ (ρ.mat p p).re := by linarith
          have hle_mul : ‖ρ.mat p q‖ ^ 2 ≤ (ρ.mat p p).re * (ρ.mat q q).re :=
            (div_le_iff₀ hqq_pos).mp hle_div
          rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two, ← pow_two] at hle_mul
  have hprod : (ρ.mat p p).re * (ρ.mat q q).re ≤ 1 := by
    have h1 := hdiag_le p
    have h2 := hdiag_le q
    nlinarith [ρ.psd.diag_nonneg p, ρ.psd.diag_nonneg q]
  have hsq : ‖ρ.mat p q‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two, ← pow_two]
    linarith
  nlinarith [norm_nonneg (ρ.mat p q), sq_nonneg (1 - ‖ρ.mat p q‖)]

/-- Universal bound `obsA I J scale ρ x ≤ scale` for every density state. -/
theorem obsA_le_scale {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (scale : ℕ) (ρ : DensityState (SectorIdx I J)) (x : IntA I) :
    obsA I J scale ρ x ≤ scale := by
  rw [obsA_indep_j I J scale ρ x (Classical.arbitrary (J x.1))]
  rw [condExpChannel_apply_eq, localOp_apply_same, if_pos rfl, Matrix.of_apply]
  have hm_pos : (0 : ℝ) < (Fintype.card (J x.1) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_le : ‖((1 / (Fintype.card (J x.1) : ℝ) : ℝ) : ℂ) *
      ∑ k : J x.1, ρ.mat ⟨x.1, (x.2.1, k)⟩ ⟨x.1, (x.2.2, k)⟩‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      (1 / (Fintype.card (J x.1) : ℝ)) *
          ‖∑ k : J x.1, ρ.mat ⟨x.1, (x.2.1, k)⟩ ⟨x.1, (x.2.2, k)⟩‖
          ≤ (1 / (Fintype.card (J x.1) : ℝ)) *
              ∑ k : J x.1, ‖ρ.mat ⟨x.1, (x.2.1, k)⟩ ⟨x.1, (x.2.2, k)⟩‖ := by
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (Fintype.card (J x.1) : ℝ)) * ∑ _k : J x.1, (1 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ => densityState_entry_norm_le_one ρ _ _) (by positivity)
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel (ne_of_gt hm_pos)]
  exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) scale])

/-- Universal bound `obsA' I J scale ρ y ≤ scale` for every density state. -/
theorem obsA'_le_scale {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (scale : ℕ) (ρ : DensityState (SectorIdx I J)) (y : IntA' J) :
    obsA' I J scale ρ y ≤ scale := by
  rw [obsA'_indep_i I J scale ρ y (Classical.arbitrary (I y.1))]
  rw [commutantCondExpChannel_apply_eq, commutantOp_apply_same, if_pos rfl, Matrix.of_apply]
  have hn_pos : (0 : ℝ) < (Fintype.card (I y.1) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_le : ‖((1 / (Fintype.card (I y.1) : ℝ) : ℝ) : ℂ) *
      ∑ k : I y.1, ρ.mat ⟨y.1, (k, y.2.1)⟩ ⟨y.1, (k, y.2.2)⟩‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      (1 / (Fintype.card (I y.1) : ℝ)) *
          ‖∑ k : I y.1, ρ.mat ⟨y.1, (k, y.2.1)⟩ ⟨y.1, (k, y.2.2)⟩‖
          ≤ (1 / (Fintype.card (I y.1) : ℝ)) *
              ∑ k : I y.1, ‖ρ.mat ⟨y.1, (k, y.2.1)⟩ ⟨y.1, (k, y.2.2)⟩‖ := by
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (Fintype.card (I y.1) : ℝ)) * ∑ _k : I y.1, (1 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ => densityState_entry_norm_le_one ρ _ _) (by positivity)
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel (ne_of_gt hn_pos)]
  exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) scale])

/-- Universal bound `Nat.floor (scale * (edgeLaw I J ρ).w α) ≤ scale` for every density state. -/
theorem drawExt_le_scale {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (scale : ℕ) (ρ : DensityState (SectorIdx I J)) (α : Λ) :
    Nat.floor ((scale : ℝ) * (edgeLaw I J ρ).w α) ≤ scale := by
  have hw_le : (edgeLaw I J ρ).w α ≤ 1 := by
    calc
      (edgeLaw I J ρ).w α ≤ ∑ β : Λ, (edgeLaw I J ρ).w β :=
        Finset.single_le_sum (fun β _ => (edgeLaw I J ρ).nonneg β) (Finset.mem_univ α)
      _ = 1 := (edgeLaw I J ρ).sum_eq_one
  exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) scale])

/-- **Proposition 2C(2) (`widening_subalgebra_heals_blindness`):**
(a) Enlarging `S₁ ≤ S₂` shrinks the commutant `centralizer ℂ S₂ ≤ centralizer ℂ S₁`
    (`StarSubalgebra.centralizer_le`).
(b) Adjoining the witness `B` to `localSubalgebra I J` places `B ∈ A₂` and expels the pinching
    channel `Ψ` from `A₂'` (`Ψ.kraus ⟨α₀, j₀⟩ ∉ centralizer ℂ A₂`).
(c) On `widenedLocalComponent`, we obtain an explicit `Becoming.OpenComposition.InterfaceContract`
    and `composeContract` detecting the drained `B`-readout (`emitAlarm = true`) and certifying
    countdown reset (`eta = 0 → ¬ favours`) — a direct `InterfaceContract`/`composeContract`
    construction structurally analogous to `Becoming.OpenComposition.widen_interface_heals_blindness`. -/
theorem widening_subalgebra_heals_blindness {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (κA κA' : Type) [Fintype κA] [DecidableEq κA] [Fintype κA'] [DecidableEq κA']
    (scale : ℕ) (warnA' : ℕ)
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    (∀ S₁ S₂ : StarSubalgebra ℂ (Matrix (SectorIdx I J) (SectorIdx I J) ℂ),
      S₁ ≤ S₂ →
      StarSubalgebra.centralizer ℂ (S₂ : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ)) ≤
        StarSubalgebra.centralizer ℂ (S₁ : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ))) ∧
    (let B := drainWitnessOp I J α₀ j₀ j₁
     let A₂ := localSubalgebra I J ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
     let Ψ := commutantPinchChannel I J
     let ρ := drainWitnessState I J α₀ hne
     let safeState := Ψ.val.applyDensity ρ
     localSubalgebra I J ≤ A₂ ∧
     B ∈ A₂ ∧
     StarSubalgebra.centralizer ℂ (A₂ : Set _) ≤ commutantSubalgebra I J ∧
     Ψ.val.kraus ⟨α₀, j₀⟩ ∉ StarSubalgebra.centralizer ℂ (A₂ : Set _) ∧
     let Cw := widenedLocalComponent I J κA scale B safeState
     let C' := inducedCommutantComponent I J κA' scale 0 warnA' 1
     Cw.emitAlarm (Ψ.val.applyDensity ρ, 0) (Cw.drawInt (Ψ.val.applyDensity ρ, 0)) = true ∧
     Nonempty (Becoming.OpenComposition.InterfaceContract
       (Becoming.OpenComposition.OpenComponent.compose Cw C') ((ρ, 0), (ρ, 0)))) := by
  classical
  refine ⟨fun S₁ S₂ h => StarSubalgebra.centralizer_le ℂ _ _ (SetLike.coe_subset_coe.mpr h), ?_⟩
  intro B A₂ Ψ ρ safeState
  have hle : localSubalgebra I J ≤ A₂ := le_sup_left
  have hB : B ∈ A₂ :=
    StarSubalgebra.mem_sup_right (StarAlgebra.self_mem_adjoin_singleton ℂ B)
  have hcent : StarSubalgebra.centralizer ℂ (A₂ : Set _) ≤ commutantSubalgebra I J := by
    rw [← typeI_commutant_eq I J]
    exact StarSubalgebra.centralizer_le ℂ _ _ (SetLike.coe_subset_coe.mpr hle)
  have hnot : Ψ.val.kraus ⟨α₀, j₀⟩ ∉ StarSubalgebra.centralizer ℂ (A₂ : Set _) := by
    intro hmem
    rw [StarSubalgebra.mem_centralizer_iff] at hmem
    have hcomm := (hmem B hB).1
    let i₀ := Classical.arbitrary (I α₀)
    have h1 := congrFun (congrFun hcomm ⟨α₀, (i₀, j₀)⟩) ⟨α₀, (i₀, j₁)⟩
    have hl : (B * Ψ.val.kraus ⟨α₀, j₀⟩) ⟨α₀, (i₀, j₀)⟩ ⟨α₀, (i₀, j₁)⟩ = 0 := by
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun l _ => ?_
      dsimp only [Ψ, commutantPinchChannel]
      by_cases hγα : γ = α₀
      · subst hγα
        simp [commutantElem_apply_same, hne.symm]
      · rw [commutantElem_apply_ne_left I J hγα, mul_zero]
    have hr : (Ψ.val.kraus ⟨α₀, j₀⟩ * B) ⟨α₀, (i₀, j₀)⟩ ⟨α₀, (i₀, j₁)⟩ = 1 := by
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single α₀]
      · rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · dsimp only [Ψ, commutantPinchChannel, B, drainWitnessOp]
            simp [commutantElem_apply_same, hne]
          · intro l _ hl
            dsimp only [Ψ, commutantPinchChannel]
            simp only [commutantElem_apply_same]
            split_ifs with h
            · exact absurd h.2.2 hl
            · simp
          · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
        · intro k _ hk
          refine Finset.sum_eq_zero fun l _ => ?_
          dsimp only [Ψ, commutantPinchChannel]
          simp [commutantElem_apply_same, hk.symm]
        · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
      · intro γ _ hγα
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
        dsimp only [Ψ, commutantPinchChannel]
        rw [commutantElem_apply_ne_right I J hγα, zero_mul]
      · intro hα₀; exact absurd (Finset.mem_univ α₀) hα₀
    rw [hl, hr] at h1
    exact zero_ne_one h1
  have hsafe0 : (B * safeState.mat).trace.re = 0 := by
    change (drainWitnessOp I J α₀ j₀ j₁ * (commutantPinchChannel I J).val.apply ρ.mat).trace.re = 0
    rw [drainWitnessOp_mul_pinch_trace I J α₀ hne ρ.mat]
    simp
  have halarm : (widenedLocalComponent I J κA scale B safeState).emitAlarm
      (Ψ.val.applyDensity ρ, 0)
      ((widenedLocalComponent I J κA scale B safeState).drawInt (Ψ.val.applyDensity ρ, 0)) = true := by
    change decide (Nat.floor ((scale : ℝ) * |(B * safeState.mat).trace.re|) = 0) = true
    rw [hsafe0]
    simp
  let Cw := widenedLocalComponent I J κA scale B safeState
  let C' := inducedCommutantComponent I J κA' scale 0 warnA' 1
  let cW : Becoming.OpenComposition.InterfaceContract Cw (ρ, 0) :=
    { tol := fun _ _ => True
      warnObs := fun obs => obs none = 0
      preCapInt := fun _ => scale
      preCapExt := fun _ => scale
      postBudgetInt := fun _ => scale
      postBudgetExt := fun _ => scale
      maxSilence := 0
      maxLag := 1
      K := fun _ => True
      eta := fun s => if Cw.favours s then 1 else 0
      init_in := trivial
      cert := Becoming.Viability.certificate_disturbed_iff.mpr
        ⟨fun s _ =>
          ⟨fun
            | none => Nat.floor_le_of_le (by
                have hb := drainWitnessOp_abs_trace_le_one I J α₀ hne s.1
                have hs_nonneg : (0 : ℝ) ≤ scale := Nat.cast_nonneg _
                nlinarith)
            | some x => obsA_le_scale I J scale s.1 x,
           fun α => drawExt_le_scale I J scale s.1 α,
           Nat.le_refl 0,
           fun h0 =>
             ⟨fun hfav => by simp [hfav] at h0,
              fun
                | none => Nat.floor_le_of_le (by
                    have hb := drainWitnessOp_abs_trace_le_one I J α₀ hne s.1
                    have hs_nonneg : (0 : ℝ) ≤ scale := Nat.cast_nonneg _
                    nlinarith)
                | some x => obsA_le_scale I J scale s.1 x,
              fun α => drawExt_le_scale I J scale s.1 α⟩⟩,
         fun _ _ _ _ => trivial⟩
      eta_bound := fun s _ => by split_ifs <;> norm_num
      emits_on_warn := fun s obs _ hwarn => by simp [Cw, widenedLocalComponent, hwarn]
      eta_alarm_step := fun s obs dist _ _ pos => by
        have hfav : ¬ Cw.favours (Cw.next s (obs, true) dist) := by
          simp [Cw, widenedLocalComponent, hsafe0]
        change (if Cw.favours (Cw.next s (obs, true) dist) then 1 else 0) <
          (if Cw.favours s then 1 else 0)
        rw [if_neg hfav]
        by_cases hs : Cw.favours s
        · rw [if_pos hs]; exact Nat.zero_lt_one
        · rw [if_neg hs] at pos; exact absurd pos (Nat.lt_irrefl 0)
      eta_alarm_zero := fun s obs dist _ _ _ => by
        have hfav : ¬ Cw.favours (Cw.next s (obs, true) dist) := by
          simp [Cw, widenedLocalComponent, hsafe0]
        change (if Cw.favours (Cw.next s (obs, true) dist) then 1 else 0) = 0
        rw [if_neg hfav] }
  let cComm : Becoming.OpenComposition.InterfaceContract C' (ρ, 0) :=
    { tol := fun oa _ => oa.2 = true
      warnObs := fun _ => False
      preCapInt := fun _ => scale
      preCapExt := fun _ => scale
      postBudgetInt := fun _ => scale
      postBudgetExt := fun _ => scale
      maxSilence := 0
      maxLag := 0
      K := fun s => s.2 = 0
      eta := fun _ => 0
      init_in := rfl
      cert := Becoming.Viability.certificate_disturbed_iff.mpr
        ⟨fun s hs =>
          ⟨fun y => obsA'_le_scale I J scale s.1 y,
           fun α => drawExt_le_scale I J scale s.1 α,
           by simp [C', inducedCommutantComponent, hs],
           fun _ =>
             ⟨fun hfav => by simp [C', inducedCommutantComponent] at hfav; norm_num at hfav,
              fun y => obsA'_le_scale I J scale s.1 y,
              fun α => drawExt_le_scale I J scale s.1 α⟩⟩,
         fun s m hadm _ => by simp [C', inducedCommutantComponent, hadm]⟩
      eta_bound := fun _ _ => Nat.le_refl 0
      emits_on_warn := fun _ _ _ h => False.elim h
      eta_alarm_step := fun _ _ _ _ _ pos => absurd pos (Nat.lt_irrefl 0)
      eta_alarm_zero := fun _ _ _ _ _ _ => rfl }
  exact ⟨hle, hB, hcent, hnot, halarm, ⟨Becoming.OpenComposition.composeContract cW cComm⟩⟩

/-! ### Explicit `8×8` Two-Sector Witness (`dim Z(A) = 2 > 1`) & Non-Commutativity -/

theorem twoSector_card_eq_eight :
    Fintype.card (SectorIdx (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2)) = 8 := by
  decide

theorem twoSector_center_nontrivial :
    Module.finrank ℂ (centerAlgebra (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2)) = 2 ∧
    1 < Module.finrank ℂ (centerAlgebra (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2)) ∧
    centralProj (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2) 0 ∈
      centerAlgebra (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2) ∧
    centralProj (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2) 0 ≠ 0 ∧
    centralProj (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2) 0 ≠ 1 := by
  let I : Fin 2 → Type := fun _ => Fin 2
  let J : Fin 2 → Type := fun _ => Fin 2
  have hdim : Module.finrank ℂ (centerAlgebra I J) = 2 := by
    rw [center_finrank_eq I J]; decide
  have hdim2 : 1 < Module.finrank ℂ (centerAlgebra I J) := by omega
  refine ⟨hdim, hdim2, ?_, ?_, ?_⟩
  · rw [← typeI_center_eq_span_centralProj I J, StarSubalgebra.mem_inf, typeI_commutant_eq I J]
    exact ⟨centralProj_mem_local I J 0, centralProj_mem_commutant I J 0⟩
  · intro h0
    have h := congrFun (congrFun h0 ⟨0, (0, 0)⟩) ⟨0, (0, 0)⟩
    simp [centralProj] at h
  · intro h1
    have h := congrFun (congrFun h1 ⟨1, (0, 0)⟩) ⟨1, (0, 0)⟩
    simp [centralProj] at h

theorem twoSector_local_noncommutative :
    ∃ X Y : Matrix (SectorIdx (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2))
        (SectorIdx (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2)) ℂ,
      X ∈ localSubalgebra (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2) ∧
      Y ∈ localSubalgebra (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 2) ∧
      X * Y ≠ Y * X := by
  let I : Fin 2 → Type := fun _ => Fin 2
  let J : Fin 2 → Type := fun _ => Fin 2
  let X := localElem I J 0 0 1
  let Y := localElem I J 0 0 0
  refine ⟨X, Y, localElem_mem I J 0 0 1, localElem_mem I J 0 0 0, ?_⟩
  intro hcomm
  have h := congrFun (congrFun hcomm ⟨0, (0, 0)⟩) ⟨0, (1, 0)⟩
  have hl : (X * Y) ⟨0, (0, 0)⟩ ⟨0, (1, 0)⟩ = 0 := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ?_
    by_cases hγ0 : γ = 0
    · subst hγ0; simp [X, Y, localElem_apply_same]
    · dsimp only [X]; rw [localElem_apply_ne_right I J hγ0, zero_mul]
  have hr : (Y * X) ⟨0, (0, 0)⟩ ⟨0, (1, 0)⟩ = 1 := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [X, Y, localElem_apply_same]
        · intro l _ hl0; simp [Y, localElem_apply_same, hl0.symm]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      · intro k _ hk0; refine Finset.sum_eq_zero fun l _ => ?_
        simp [Y, localElem_apply_same, hk0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    · intro γ _ hγ0; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      dsimp only [Y]; rw [localElem_apply_ne_right I J hγ0, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  rw [hl, hr] at h
  exact zero_ne_one h

/-! ### Commutative Specialization (`n_α = 1`, `I α = Unit`) -/

theorem unitLocal_le_commutant {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (J : Λ → Type*) [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] :
    localSubalgebra (fun _ => Unit) J ≤ commutantSubalgebra (fun _ => Unit) J := by
  intro M hM
  refine ⟨hM.1, ?_, ?_⟩
  · intro α i i' j j' hii
    exact absurd (Subsingleton.elim i i') hii
  · intro α i i' j j'
    rw [Subsingleton.elim i i']

theorem unitLocal_center_eq_local {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (J : Λ → Type*) [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)] :
    centerAlgebra (fun _ => Unit) J = localSubalgebra (fun _ => Unit) J := by
  rw [← typeI_center_eq_span_centralProj (fun _ => Unit) J, typeI_commutant_eq]
  exact inf_eq_left.mpr (unitLocal_le_commutant J)

theorem unitLocal_commutative {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (J : Λ → Type*) [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    {A B : Matrix (SectorIdx (fun _ => Unit) J) (SectorIdx (fun _ => Unit) J) ℂ}
    (hA : A ∈ localSubalgebra (fun _ => Unit) J)
    (hB : B ∈ localSubalgebra (fun _ => Unit) J) :
    A * B = B * A := by
  have hB' : B ∈ StarSubalgebra.centralizer ℂ
      (localSubalgebra (fun _ => Unit) J :
        Set (Matrix (SectorIdx (fun _ => Unit) J) (SectorIdx (fun _ => Unit) J) ℂ)) := by
    rw [typeI_commutant_eq]
    exact unitLocal_le_commutant J hB
  rw [StarSubalgebra.mem_centralizer_iff] at hB'
  exact (hB' A hA).1

theorem unitLocal_condExp_eq_center {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (J : Λ → Type*) [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (ρ : DensityState (SectorIdx (fun _ => Unit) J)) :
    (condExpChannel (fun _ => Unit) J).apply ρ.mat =
      centerOp (fun _ => Unit) J (fun α =>
        (((edgeLaw (fun _ => Unit) J ρ).w α / (Fintype.card (J α) : ℝ) : ℝ) : ℂ)) := by
  have h := condExp_commutantCondExp_eq_center (fun _ => Unit) J ρ
  have hcomm_id : (commutantCondExpChannel (fun _ => Unit) J).apply
      ((condExpChannel (fun _ => Unit) J).apply ρ.mat) =
      (condExpChannel (fun _ => Unit) J).apply ρ.mat :=
    commutantCondExpChannel_apply_eq_self (fun _ => Unit) J
      (unitLocal_le_commutant J (condExpChannel_apply_mem (fun _ => Unit) J ρ.mat))
  rw [hcomm_id] at h
  simpa using h

theorem unitUnit_full_classical {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (ρ : DensityState (SectorIdx (fun _ : Λ => Unit) (fun _ : Λ => Unit))) :
    localSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) =
      commutantSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) ∧
    (condExpChannel (fun _ : Λ => Unit) (fun _ : Λ => Unit)).apply ρ.mat =
      Matrix.diagonal (fun p => ((edgeLaw (fun _ : Λ => Unit) (fun _ : Λ => Unit) ρ).w p.1 : ℂ)) := by
  refine ⟨?_, ?_⟩
  · apply le_antisymm (unitLocal_le_commutant (fun _ : Λ => Unit))
    intro M hM
    refine ⟨hM.1, ?_, ?_⟩
    · intro α i i' j j' hjj; exact absurd (Subsingleton.elim j j') hjj
    · intro α i i' j j'; rw [Subsingleton.elim j j']
  · rw [unitLocal_condExp_eq_center, centerOp_eq_diagonal]
    simp


def LocalSubalgebraAgree {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (ρ₁ ρ₂ : DensityState (SectorIdx I J)) : Prop :=
  ∀ A ∈ localSubalgebra I J, (A * ρ₁.mat).trace = (A * ρ₂.mat).trace

/-- Quantum viability guard thresholding a commutant observable `B` at expectation `1`. -/
def quantumExpectGuard {n : Type} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (ρ : DensityState n) : Prop :=
  (B * ρ.mat).trace.re = 1

/-- Widened agreement relation exposing `B` expectation alongside all `localSubalgebra` expectations. -/
def WidenedSubalgebraAgree {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
    (ρ₁ ρ₂ : DensityState (SectorIdx I J)) : Prop :=
  LocalSubalgebraAgree I J ρ₁ ρ₂ ∧ (B * ρ₁.mat).trace = (B * ρ₂.mat).trace

/-- **L3 Commutant-Drain Viability Split (`l3_commutant_drain_viability_split`):**
Whenever a Type I sector has multiplicity `j₀ ≠ j₁`, there exist density states `ρSafe` and
`ρDrained` sharing all `localSubalgebra` expectations while splitting `quantumExpectGuard B`,
and **Tier 0a `Becoming.agree_refutes_factorizing_cert`** directly proves no certificate respecting
`LocalSubalgebraAgree` can be both sound and complete on `quantumExpectGuard B`. -/
theorem l3_commutant_drain_viability_split {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (κA : Type) [Fintype κA] [DecidableEq κA]
    (scale : ℕ) {HA : Matrix (SectorIdx I J) (SectorIdx I J) ℂ}
    (hHA : HA ∈ localSubalgebra I J)
    (warnA : ℕ) (threshA : ℝ) (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    ∃ (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
      (ρSafe ρDrained : DensityState (SectorIdx I J)),
      LocalSubalgebraAgree I J ρSafe ρDrained ∧
      quantumExpectGuard B ρSafe ∧
      ¬ quantumExpectGuard B ρDrained ∧
      ∀ (cert : DensityState (SectorIdx I J) → Prop),
        Becoming.Respects (LocalSubalgebraAgree I J) cert →
        ((∀ ρ, cert ρ → quantumExpectGuard B ρ) → ¬ cert ρSafe) ∧
        ((∀ ρ, quantumExpectGuard B ρ → cert ρ) → cert ρDrained) ∧
        ¬ ((∀ ρ, quantumExpectGuard B ρ → cert ρ) ∧
           (∀ ρ, cert ρ → quantumExpectGuard B ρ)) := by
  obtain ⟨B, ρ, Ψ, _, _, _, hLoc, _, _, _, hOne, hZero⟩ :=
    commutant_drain_blind_to_local I J κA scale hHA warnA threshA α₀ hne
  have hAgreePair : LocalSubalgebraAgree I J ρ (Ψ.val.applyDensity ρ) := fun A hA =>
    (hLoc A hA).symm
  have hBadGuard : ¬ quantumExpectGuard B (Ψ.val.applyDensity ρ) := fun hBad => by
    have hBadRe : (B * Ψ.val.apply ρ.mat).trace.re = 1 := hBad
    linarith [hBadRe, hZero]
  refine ⟨B, ρ, Ψ.val.applyDensity ρ, hAgreePair, hOne, hBadGuard, fun cert hResp =>
    Becoming.agree_refutes_factorizing_cert hAgreePair hOne hBadGuard cert hResp⟩

/-- **L3 Boundary Widening Healing (`l3_commutant_widening_heals`):**
Adding `B` into `WidenedSubalgebraAgree` refines `LocalSubalgebraAgree`, respects `quantumExpectGuard B`,
exposes the commutant drain via `Becoming.widening_heals_pair_breaks_agree`, and admits a
pointwise-exact widened certificate via `Becoming.widening_heals_iff`. -/
theorem l3_commutant_widening_heals {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (∀ ρ₁ ρ₂, WidenedSubalgebraAgree I J B ρ₁ ρ₂ → LocalSubalgebraAgree I J ρ₁ ρ₂) ∧
    ((∃ cert : DensityState (SectorIdx I J) → Prop,
        Becoming.Respects (WidenedSubalgebraAgree I J B) cert ∧
        ∀ ρ, cert ρ ↔ quantumExpectGuard B ρ) ↔
      Becoming.Respects (WidenedSubalgebraAgree I J B) (quantumExpectGuard B)) ∧
    Becoming.Respects (WidenedSubalgebraAgree I J B) (quantumExpectGuard B) ∧
    (∀ ρSafe ρDrained,
      quantumExpectGuard B ρSafe →
      ¬ quantumExpectGuard B ρDrained →
      ¬ WidenedSubalgebraAgree I J B ρSafe ρDrained) := by
  have hRef : ∀ ρ₁ ρ₂, WidenedSubalgebraAgree I J B ρ₁ ρ₂ → LocalSubalgebraAgree I J ρ₁ ρ₂ :=
    fun _ _ h => h.1
  have hResp : Becoming.Respects (WidenedSubalgebraAgree I J B) (quantumExpectGuard B) := by
    intro ρ₁ ρ₂ hAgree hOne
    unfold quantumExpectGuard at hOne ⊢
    rw [← hAgree.2]
    exact hOne
  exact ⟨hRef, Becoming.widening_heals_iff hRef, hResp, fun _ _ hYes hNo =>
    Becoming.widening_heals_pair_breaks_agree hYes hNo hResp⟩

end QuantumOperatorLayer
