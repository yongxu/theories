import Mathlib
import LayerJoins.PairwiseTables

/-!
# Finite separation: the Farkas alternative for finitely many points, and exposed points from irredundant ones

Finitely many points `x : ι → V` of a real vector space, no topology. Proved here:
* a vector is a nonnegative combination of the points, or some functional is nonnegative at the
  points and negative at it (`finite_farkas`), by induction on the number of points, for every
  family and every target at each number; the two alternatives exclude each other
  (`not_inCone_of_separated`);
* points at which some functional is `1` are exposed exactly where none of them is a nonnegative
  combination of the others (`exposedAt_of_irredundant`, `irredundant_of_exposedAt`,
  `exposedAt_iff_irredundant`);
* every finite family has an irredundant subfamily generating the same cone
  (`exists_irredundant_subfamily`), by removing one redundant point at a time.
-/

namespace LayerJoins

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}

/-- `b` is a nonnegative combination of the points `x i`. -/
def InCone [Fintype ι] (x : ι → V) (b : V) : Prop :=
  ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ b = ∑ i, c i • x i

/-- No point `x k` is a nonnegative combination of the others. -/
def Irredundant [Fintype ι] (x : ι → V) : Prop :=
  ∀ k, ¬ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ c k = 0 ∧ x k = ∑ i, c i • x i

/-- The Farkas alternative for families indexed by `Fin n`, for every `n`, every family and every
target:
`b` is a nonnegative combination of the `y i`, or some functional is nonnegative at every `y i`
and negative at `b`. No premise. -/
theorem finite_farkas_fin : ∀ (n : ℕ) (y : Fin n → V) (b : V),
    (∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ b = ∑ i, c i • y i) ∨
      ∃ ψ : V →ₗ[ℝ] ℝ, (∀ i, 0 ≤ ψ (y i)) ∧ ψ b < 0 := by
  intro n
  induction n with
  | zero =>
    intro y b
    by_cases hb : b = 0
    · exact Or.inl ⟨fun _ => 0, fun _ => le_rfl, by simp [hb]⟩
    · right
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℝ hb
      rcases lt_or_gt_of_ne hφ with h | h
      · exact ⟨φ, fun i => i.elim0, h⟩
      · exact ⟨-φ, fun i => i.elim0, by simpa using h⟩
  | succ n ih =>
    intro y b
    set z := y (Fin.last n) with hz
    rcases ih (fun i => y i.castSucc) b with ⟨c, hc0, hcb⟩ | ⟨ψ, hψy, hψb⟩
    · refine Or.inl ⟨Fin.snoc c 0, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simpa using hc0 j
      · rw [Fin.sum_univ_castSucc]
        simp [hcb]
    by_cases hψz : 0 ≤ ψ z
    · refine Or.inr ⟨ψ, fun i => ?_, hψb⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hψz
      · exact hψy j
    have hzn : ψ z < 0 := lt_of_not_ge hψz
    have hzne : ψ z ≠ 0 := hzn.ne
    set lam : Fin n → ℝ := fun i => -ψ (y i.castSucc) / ψ z with hlam
    set μ : ℝ := ψ b / ψ z with hμ
    have hlam0 : ∀ i, 0 ≤ lam i := fun i =>
      div_nonneg_of_nonpos (by linarith [hψy i]) hzn.le
    have hμ0 : 0 ≤ μ := div_nonneg_of_nonpos hψb.le hzn.le
    rcases ih (fun i => y i.castSucc + lam i • z) (b - μ • z) with ⟨c, hc0, hcb⟩ | ⟨φ, hφy, hφb⟩
    · refine Or.inl ⟨Fin.snoc c (μ + ∑ i, c i * lam i), fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          exact add_nonneg hμ0 (Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (hlam0 i))
        · simpa using hc0 j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hb : b = (b - μ • z) + μ • z := by abel
        rw [hb, hcb]
        simp only [smul_add, Finset.sum_add_distrib, add_smul, Finset.sum_smul, smul_smul]
        rw [← hz]
        abel
    · refine Or.inr ⟨φ - (φ z / ψ z) • ψ, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← hz]
          rw [div_mul_cancel₀ _ hzne, sub_self]
        · have h := hφy j
          simp only [map_add, map_smul, smul_eq_mul, hlam] at h
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          have heq : φ (y j.castSucc) - φ z / ψ z * ψ (y j.castSucc) =
              φ (y j.castSucc) + -ψ (y j.castSucc) / ψ z * φ z := by
            field_simp
            ring
          rw [heq]
          exact h
      · have h := hφb
        simp only [map_sub, map_smul, smul_eq_mul, hμ] at h
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        have heq : φ b - φ z / ψ z * ψ b = φ b - ψ b / ψ z * φ z := by
          field_simp
        rw [heq]
        exact h

/-- The Farkas alternative for finitely many points: `b` is a nonnegative combination of the
points, or some functional is nonnegative at every point and negative at `b`. Premise: `ι` finite; no other.
`finite_farkas_fin` transported along `Fintype.equivFin`. -/
theorem finite_farkas [Fintype ι] (x : ι → V) (b : V) :
    InCone x b ∨ ∃ ψ : V →ₗ[ℝ] ℝ, (∀ i, 0 ≤ ψ (x i)) ∧ ψ b < 0 := by
  set e := Fintype.equivFin ι
  rcases finite_farkas_fin (Fintype.card ι) (fun j => x (e.symm j)) b with
    ⟨c, hc0, hcb⟩ | ⟨ψ, hψ, hψb⟩
  · refine Or.inl ⟨fun i => c (e i), fun i => hc0 _, ?_⟩
    rw [hcb, ← Equiv.sum_comp e (fun j => c j • x (e.symm j))]
    simp
  · refine Or.inr ⟨ψ, fun i => ?_, hψb⟩
    simpa using hψ (e i)

/-- The two alternatives of `finite_farkas` exclude each other: a functional nonnegative at the
points and negative at `b` shows that `b` is not a nonnegative combination of them. -/
theorem not_inCone_of_separated [Fintype ι] {x : ι → V} {b : V} (ψ : V →ₗ[ℝ] ℝ)
    (hψ : ∀ i, 0 ≤ ψ (x i)) (hψb : ψ b < 0) : ¬ InCone x b := by
  rintro ⟨c, hc0, rfl⟩
  simp only [map_sum, map_smul, smul_eq_mul] at hψb
  exact absurd hψb (not_lt.2 (Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (hψ i)))

/-- Irredundant points at which a functional `u` is `1` are exposed: for each `k`, `finite_farkas`
applied to the other points (with `x k` replaced by `0`) and the target `x k` gives a separating
`ψ`, and `ψ - ψ (x k) • u` exposes `x k`. Premises: `ι` finite, `hu`, `hirr`. -/
theorem exposedAt_of_irredundant [Fintype ι] {x : ι → V} (u : V →ₗ[ℝ] ℝ)
    (hu : ∀ i, u (x i) = 1) (hirr : Irredundant x) : ExposedAt x := by
  classical
  intro k
  rcases finite_farkas (fun i => if i = k then 0 else x i) (x k) with ⟨c, hc0, hcb⟩ | ⟨ψ, hψ, hψk⟩
  · exfalso
    refine hirr k ⟨fun i => if i = k then 0 else c i, fun i => ?_, by simp, ?_⟩
    · dsimp only
      split_ifs
      · exact le_rfl
      · exact hc0 i
    · rw [hcb]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      split_ifs <;> simp
  · have hother : ∀ j, j ≠ k → 0 ≤ ψ (x j) := fun j hj => by
      simpa [hj] using hψ j
    refine ⟨ψ - ψ (x k) • u, fun i => ?_, ?_, fun j hj => ?_⟩
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hu, mul_one]
      by_cases hik : i = k
      · subst hik; simp
      · linarith [hother i hik]
    · simp [hu]
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hu, mul_one]
      linarith [hother j hj]

/-- Exposed points at which a functional `u` is `1` are irredundant: a nonnegative combination of
the others equal to `x k` has, under the functional exposing `x k`, all its coefficients zero, so
`x k = 0`, against `u (x k) = 1`. Premises: `ι` finite, `hu`, `hexp`. -/
theorem irredundant_of_exposedAt [Fintype ι] {x : ι → V} (u : V →ₗ[ℝ] ℝ)
    (hu : ∀ i, u (x i) = 1) (hexp : ExposedAt x) : Irredundant x := by
  rintro k ⟨c, hc0, hck, hxk⟩
  obtain ⟨φ, hφpos, hφk, hφj⟩ := hexp k
  have hsum : ∑ i, c i * φ (x i) = 0 := by
    rw [← hφk]
    conv_rhs => rw [hxk]
    simp [map_sum, map_smul, smul_eq_mul]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hc0 i) (hφpos i)).1 hsum
  have hc : ∀ i, c i = 0 := fun i => by
    by_cases hik : i = k
    · rw [hik, hck]
    · rcases mul_eq_zero.1 (hzero i (Finset.mem_univ i)) with h | h
      · exact h
      · exact absurd h (hφj i hik).ne'
  have hx0 : x k = 0 := by rw [hxk]; simp [hc]
  have h1 := hu k
  rw [hx0, map_zero] at h1
  exact zero_ne_one h1

/-- Points at which a functional `u` is `1` are exposed exactly where they are irredundant.
Premises: `ι` finite, `hu`. -/
theorem exposedAt_iff_irredundant [Fintype ι] {x : ι → V} (u : V →ₗ[ℝ] ℝ)
    (hu : ∀ i, u (x i) = 1) : ExposedAt x ↔ Irredundant x :=
  ⟨irredundant_of_exposedAt u hu, exposedAt_of_irredundant u hu⟩

/-- `b` is a nonnegative combination of the points indexed by the finite set `s`. -/
def InConeOn (x : ι → V) (s : Finset ι) (b : V) : Prop :=
  ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ b = ∑ i ∈ s, c i • x i

/-- A sum over the subtype of a finite set `s` is the sum over `s` of the coefficients extended by
`0` outside `s`. -/
theorem sum_subtype_eq_sum_extend (x : ι → V) (s : Finset ι) (c : s → ℝ) [DecidablePred (· ∈ s)] :
    ∑ i : s, c i • x i = ∑ i ∈ s, (fun i => if h : i ∈ s then c ⟨i, h⟩ else 0) i • x i := by
  rw [← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

/-- `InCone` of the subfamily indexed by `s` is `InConeOn x s`. -/
theorem inCone_subtype_iff (x : ι → V) (s : Finset ι) (b : V) :
    InCone (fun i : s => x i) b ↔ InConeOn x s b := by
  classical
  constructor
  · rintro ⟨c, hc0, rfl⟩
    refine ⟨fun i => if h : i ∈ s then c ⟨i, h⟩ else 0, fun i => ?_,
      sum_subtype_eq_sum_extend x s c⟩
    dsimp only
    split_ifs
    · exact hc0 _
    · exact le_rfl
  · rintro ⟨c, hc0, rfl⟩
    exact ⟨fun i => c i, fun i => hc0 i, (Finset.sum_coe_sort s fun i => c i • x i).symm⟩

/-- Removing a point `x k` (`k ∈ s`) that is a nonnegative combination of the points of `s` with
coefficient `0` at `k` leaves the cone of the points of `s` unchanged. -/
theorem inConeOn_erase_iff [DecidableEq ι] (x : ι → V) (s : Finset ι) {k : ι} (hk : k ∈ s) (d : ι → ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hdk : d k = 0) (hxk : x k = ∑ i ∈ s, d i • x i) (b : V) :
    InConeOn x s b ↔ InConeOn x (s.erase k) b := by
  have hxk' : x k = ∑ i ∈ s.erase k, d i • x i := by
    rw [hxk, ← Finset.sum_erase_add s _ hk, hdk, zero_smul, add_zero]
  constructor
  · rintro ⟨c, hc0, rfl⟩
    refine ⟨fun i => c i + c k * d i, fun i => add_nonneg (hc0 i) (mul_nonneg (hc0 k) (hd0 i)), ?_⟩
    rw [← Finset.sum_erase_add s _ hk, hxk', Finset.smul_sum]
    simp only [add_smul, Finset.sum_add_distrib, smul_smul]
  · rintro ⟨c, hc0, rfl⟩
    refine ⟨Function.update c k 0, fun i => ?_, ?_⟩
    · by_cases h : i = k
      · subst h; simp
      · simp [Function.update_of_ne h, hc0 i]
    · rw [← Finset.sum_erase_add s _ hk]
      simp only [Function.update_self, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Every finite set `s` of indices contains a set `t` whose points are irredundant and generate the
same cone as those of `s`; by strong induction on the size of `s`, removing one redundant point at
a time. -/
theorem exists_irredundant_subset (x : ι → V) : ∀ (n : ℕ) (s : Finset ι), s.card = n →
    ∃ t : Finset ι, t ⊆ s ∧ Irredundant (fun i : t => x i) ∧ ∀ b, InConeOn x s b ↔ InConeOn x t b := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    by_cases hirr : Irredundant (fun i : s => x i)
    · exact ⟨s, subset_rfl, hirr, fun _ => Iff.rfl⟩
    · simp only [Irredundant, not_forall, not_not] at hirr
      obtain ⟨k, c, hc0, hck, hxk⟩ := hirr
      set d : ι → ℝ := fun i => if h : i ∈ s then c ⟨i, h⟩ else 0 with hd
      have hd0 : ∀ i, 0 ≤ d i := fun i => by
        simp only [hd]; split_ifs
        · exact hc0 _
        · exact le_rfl
      have hdk : d k = 0 := by simp [hd, k.2, hck]
      have hxk' : x k = ∑ i ∈ s, d i • x i := by
        rw [hxk, sum_subtype_eq_sum_extend x s c]
      have hcard : (s.erase k).card < n := by
        rw [← hs]; exact Finset.card_erase_lt_of_mem k.2
      obtain ⟨t, hts, htirr, htcone⟩ := ih _ hcard (s.erase k) rfl
      refine ⟨t, hts.trans (Finset.erase_subset _ _), htirr, fun b => ?_⟩
      rw [inConeOn_erase_iff x s k.2 d hd0 hdk hxk' b]
      exact htcone b

/-- Pruning: every finite family has an irredundant subfamily generating the same cone. No
premise beyond finiteness; a zero point is redundant. -/
theorem exists_irredundant_subfamily [Fintype ι] (x : ι → V) :
    ∃ s : Finset ι, Irredundant (fun i : s => x i) ∧
      ∀ b, InCone x b ↔ InCone (fun i : s => x i) b := by
  obtain ⟨t, -, htirr, htcone⟩ := exists_irredundant_subset x _ Finset.univ rfl
  refine ⟨t, htirr, fun b => ?_⟩
  rw [inCone_subtype_iff]
  exact htcone b

end LayerJoins

#print axioms LayerJoins.finite_farkas
#print axioms LayerJoins.not_inCone_of_separated
#print axioms LayerJoins.exposedAt_of_irredundant
#print axioms LayerJoins.irredundant_of_exposedAt
#print axioms LayerJoins.exposedAt_iff_irredundant
#print axioms LayerJoins.exists_irredundant_subfamily
