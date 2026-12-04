import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# All pairs of effects have a joint table exactly where finitely many exposed unit points are
# linearly independent

Finite points `x : ι → V` of a real vector space, functionals `V →ₗ[ℝ] ℝ` read only through their
values at the points. An effect takes values in `[0, 1]` at the points; a joint table for two
effects `e`, `f` is a functional `g` with `max 0 (e + f - 1) ≤ g ≤ min e f` at every point (the four
entries `g`, `e - g`, `f - g`, `1 - e - f + g` nonnegative there when a unit functional is `1` at
the points).

Proved here:
* independent points: every pair of effects has a table (`allPairsAt_of_linearIndependent`), and
  every point is exposed (`exposedAt_of_linearIndependent`);
* exposed points at which some functional is `1` and every pair of effects has a table are linearly
  independent (`linearIndependent_of_exposedAt_allPairsAt`), by induction on finite sets of indices;
* the two directions together (`allPairsAt_iff_linearIndependent`);
* neither premise of the hard direction can be dropped: one zero point (`unit_premise_needed`), and
  two points with their midpoint (`exposed_premise_needed`). In the second the points lie on a
  segment and the midpoint is a redundant generating point: what fails without exposedness is the
  independence of the listed points, not the existence of tables.
-/

namespace OperationalSpace.Cones

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}

/-- `φ` is nonnegative at every point `x i`. -/
def PosAt (x : ι → V) (φ : V →ₗ[ℝ] ℝ) : Prop := ∀ i, 0 ≤ φ (x i)

/-- `φ` takes values in `[0, 1]` at every point `x i`. -/
def EffectAt (x : ι → V) (φ : V →ₗ[ℝ] ℝ) : Prop := ∀ i, 0 ≤ φ (x i) ∧ φ (x i) ≤ 1

/-- `g` is a joint table for `e` and `f` at the points: `max 0 (e + f - 1) ≤ g ≤ min e f` at
every `x i`. -/
def TableAt (x : ι → V) (e f g : V →ₗ[ℝ] ℝ) : Prop :=
  ∀ i, max 0 (e (x i) + f (x i) - 1) ≤ g (x i) ∧ g (x i) ≤ min (e (x i)) (f (x i))

/-- Every pair of effects at the points has a joint table. -/
def AllPairsAt (x : ι → V) : Prop :=
  ∀ e f : V →ₗ[ℝ] ℝ, EffectAt x e → EffectAt x f → ∃ g, TableAt x e f g

/-- Every point is exposed: some functional nonnegative at the points vanishes at `x k` and is
positive at every other point. This makes points with distinct indices non-proportional: one
point for each exposed ray of the cone the points generate, and no redundant one. -/
def ExposedAt (x : ι → V) : Prop :=
  ∀ k, ∃ φ : V →ₗ[ℝ] ℝ, PosAt x φ ∧ φ (x k) = 0 ∧ ∀ j, j ≠ k → 0 < φ (x j)

/-- `ExposedAt` for the points indexed by a finite set `s`. -/
def ExposedOn (x : ι → V) (s : Finset ι) : Prop :=
  ∀ k ∈ s, ∃ φ : V →ₗ[ℝ] ℝ,
    (∀ i ∈ s, 0 ≤ φ (x i)) ∧ φ (x k) = 0 ∧ ∀ j ∈ s, j ≠ k → 0 < φ (x j)

/-- `AllPairsAt` for the points indexed by a finite set `s`. -/
def AllPairsOn (x : ι → V) (s : Finset ι) : Prop :=
  ∀ e f : V →ₗ[ℝ] ℝ, (∀ i ∈ s, 0 ≤ e (x i) ∧ e (x i) ≤ 1) →
    (∀ i ∈ s, 0 ≤ f (x i) ∧ f (x i) ≤ 1) →
    ∃ g : V →ₗ[ℝ] ℝ, ∀ i ∈ s,
      max 0 (e (x i) + f (x i) - 1) ≤ g (x i) ∧ g (x i) ≤ min (e (x i)) (f (x i))

/-- For `a b ∈ [0, 1]`: `max 0 (a + b - 1) ≤ a * b ≤ min a b`. -/
theorem product_mem_table {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    max 0 (a + b - 1) ≤ a * b ∧ a * b ≤ min a b :=
  ⟨max_le (mul_nonneg ha0 hb0)
      (by nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)]),
    le_min (mul_le_of_le_one_right ha0 hb1) (mul_le_of_le_one_left hb0 ha1)⟩

/-- Linearly independent points take any prescribed values under some functional on `V`
(coordinates on their span, `LinearIndependent.repr`, extended by `LinearMap.exists_extend`). -/
theorem exists_linearMap_values_of_linearIndependent {x : ι → V} (hx : LinearIndependent ℝ x)
    (w : ι → ℝ) : ∃ φ : V →ₗ[ℝ] ℝ, ∀ i, φ (x i) = w i := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Finsupp.linearCombination ℝ w).comp hx.repr)
  refine ⟨φ, fun i => ?_⟩
  have hmem : x i ∈ Submodule.span ℝ (Set.range x) := Submodule.subset_span ⟨i, rfl⟩
  have h := LinearMap.congr_fun hφ ⟨x i, hmem⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, hx.repr_eq_single i ⟨x i, hmem⟩ rfl, Finsupp.linearCombination_single, smul_eq_mul,
    one_mul]

/-- Linearly independent points: every pair of effects has a joint table, namely the functional
with values `e (x i) * f (x i)`. -/
theorem allPairsAt_of_linearIndependent {x : ι → V} (hx : LinearIndependent ℝ x) :
    AllPairsAt x := by
  intro e f he hf
  obtain ⟨g, hg⟩ :=
    exists_linearMap_values_of_linearIndependent hx (fun i => e (x i) * f (x i))
  refine ⟨g, fun i => ?_⟩
  rw [hg i]
  exact product_mem_table (he i).1 (he i).2 (hf i).1 (hf i).2

/-- Linearly independent points: every point is exposed, by the functional `0` at `x k` and `1`
at the other points. -/
theorem exposedAt_of_linearIndependent {x : ι → V} (hx : LinearIndependent ℝ x) :
    ExposedAt x := by
  classical
  intro k
  obtain ⟨φ, hφ⟩ :=
    exists_linearMap_values_of_linearIndependent hx (fun i => if i = k then (0 : ℝ) else 1)
  refine ⟨φ, fun i => ?_, by simp [hφ], fun j hj => by simp [hφ, hj]⟩
  rw [hφ]
  split_ifs <;> norm_num

/-- Step 1 (a rigid positive functional). On a finite set `s` of indices, from a functional
nonnegative at the points and positive at one of them, there is such a functional `f` whose zero
set at the points is maximal, so that every functional vanishing where `f` vanishes is a multiple
of `f` at the points. -/
theorem exists_rigid_on (x : ι → V) (s : Finset ι) (u : V →ₗ[ℝ] ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u (x i)) (hu1 : ∃ i ∈ s, 0 < u (x i)) :
    ∃ f : V →ₗ[ℝ] ℝ, (∀ i ∈ s, 0 ≤ f (x i)) ∧ (∃ i ∈ s, 0 < f (x i)) ∧
      ∀ h : V →ₗ[ℝ] ℝ, (∀ i ∈ s, f (x i) = 0 → h (x i) = 0) →
        ∃ c : ℝ, ∀ i ∈ s, h (x i) = c * f (x i) := by
  classical
  obtain ⟨f, ⟨hf0, hf1⟩, hmin⟩ :=
    (InvImage.wf (fun f : V →ₗ[ℝ] ℝ => (s.filter (fun i => f (x i) ≠ 0)).card)
      wellFounded_lt).has_min
      {f : V →ₗ[ℝ] ℝ | (∀ i ∈ s, 0 ≤ f (x i)) ∧ ∃ i ∈ s, 0 < f (x i)} ⟨u, hu0, hu1⟩
  refine ⟨f, hf0, hf1, fun h hZ => ?_⟩
  by_contra hne
  push Not at hne
  have hTne : (s.filter (fun i => f (x i) ≠ 0)).Nonempty := by
    obtain ⟨i, hi, hpos⟩ := hf1
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hpos.ne'⟩⟩
  obtain ⟨i0, hi0T, hi0max⟩ :=
    (s.filter (fun i => f (x i) ≠ 0)).exists_max_image (fun i => h (x i) / f (x i)) hTne
  have hfi0 : f (x i0) ≠ 0 := (Finset.mem_filter.1 hi0T).2
  have hle : ∀ i ∈ s, h (x i) ≤ h (x i0) / f (x i0) * f (x i) := by
    intro i hi
    by_cases hfi : f (x i) = 0
    · rw [hZ i hi hfi, hfi, mul_zero]
    · have hpos : 0 < f (x i) := lt_of_le_of_ne (hf0 i hi) (Ne.symm hfi)
      have hr := hi0max i (Finset.mem_filter.2 ⟨hi, hfi⟩)
      rwa [div_le_iff₀ hpos] at hr
  obtain ⟨j, hj, hjne⟩ := hne (h (x i0) / f (x i0))
  apply hmin ((h (x i0) / f (x i0)) • f - h)
  · refine ⟨fun i hi => ?_, j, hj, ?_⟩
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith [hle i hi]
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      exact lt_of_le_of_ne (by linarith [hle j hj]) (fun h' => hjne (by linarith))
  · show (s.filter _).card < (s.filter _).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i0, hi0T, ?_⟩
      simp only [Finset.mem_filter, not_and, not_not, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul]
      intro _
      rw [div_mul_cancel₀ _ hfi0, sub_self]
    · intro i hi
      simp only [Finset.mem_filter, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul] at hi ⊢
      refine ⟨hi.1, fun hfi => hi.2 ?_⟩
      rw [hfi, hZ i hi.1 hfi, mul_zero, sub_zero]

/-- Steps 2–4 (an isolating functional). On a nonempty finite set `s` of indices whose points are
exposed, are all `1` under some functional `u`, and have a joint table for every pair of effects,
some point `x y` is `1` under a functional that vanishes at every other point of `s`. -/
theorem exists_isolating_on (x : ι → V) (s : Finset ι) (u : V →ₗ[ℝ] ℝ)
    (hu : ∀ i ∈ s, u (x i) = 1) (hs : s.Nonempty) (hexp : ExposedOn x s)
    (hall : AllPairsOn x s) :
    ∃ y ∈ s, ∃ f : V →ₗ[ℝ] ℝ, f (x y) = 1 ∧ ∀ j ∈ s, j ≠ y → f (x j) = 0 := by
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨f₀, hf₀0, hf₀1, hrig⟩ := exists_rigid_on x s u
    (fun i hi => by rw [hu i hi]; exact zero_le_one) ⟨i₀, hi₀, by rw [hu i₀ hi₀]; exact one_pos⟩
  obtain ⟨y, hy, hymax⟩ := s.exists_max_image (fun i => f₀ (x i)) ⟨i₀, hi₀⟩
  have hMpos : 0 < f₀ (x y) := by
    obtain ⟨i, hi, hpos⟩ := hf₀1
    exact lt_of_lt_of_le hpos (hymax i hi)
  have hf : ∀ v, ((f₀ (x y))⁻¹ • f₀) v = f₀ v / f₀ (x y) := fun v => by
    simp [div_eq_inv_mul]
  have hfy : ((f₀ (x y))⁻¹ • f₀) (x y) = 1 := by rw [hf]; exact div_self hMpos.ne'
  refine ⟨y, hy, (f₀ (x y))⁻¹ • f₀, hfy, ?_⟩
  intro i hi hiy
  by_contra hfi
  rw [hf] at hfi
  have hf₀i : 0 < f₀ (x i) :=
    lt_of_le_of_ne (hf₀0 i hi) (fun h => hfi (by rw [← h, zero_div]))
  obtain ⟨φ, hφ0, hφi, hφpos⟩ := hexp i hi
  have hφy : 0 < φ (x y) := hφpos y hy (Ne.symm hiy)
  have hle : ∀ j ∈ s, φ (x j) ≤ ∑ k ∈ s, φ (x k) :=
    fun j hj => Finset.single_le_sum (f := fun k => φ (x k)) (fun k hk => hφ0 k hk) hj
  have hNpos : 0 < ∑ k ∈ s, φ (x k) := lt_of_lt_of_le hφy (hle y hy)
  have hq : ∀ v, ((∑ k ∈ s, φ (x k))⁻¹ • φ) v = φ v / ∑ k ∈ s, φ (x k) := fun v => by
    simp [div_eq_inv_mul]
  obtain ⟨g, hg⟩ := hall ((f₀ (x y))⁻¹ • f₀) ((∑ k ∈ s, φ (x k))⁻¹ • φ)
    (fun j hj => by
      rw [hf]
      exact ⟨div_nonneg (hf₀0 j hj) hMpos.le, (div_le_one hMpos).2 (hymax j hj)⟩)
    (fun j hj => by
      rw [hq]
      exact ⟨div_nonneg (hφ0 j hj) hNpos.le, (div_le_one hNpos).2 (hle j hj)⟩)
  -- Step 3: the table vanishes where `f₀` vanishes, so it is a multiple of `f₀` at the points.
  obtain ⟨c, hc⟩ := hrig g (fun j hj hz => by
    obtain ⟨hlo, hhi⟩ := hg j hj
    rw [hf, hz, zero_div] at hlo hhi
    exact le_antisymm (hhi.trans (min_le_left _ _)) ((le_max_left _ _).trans hlo))
  obtain ⟨hylo, hyhi⟩ := hg y hy
  rw [hfy] at hylo hyhi
  have hgy : ((∑ k ∈ s, φ (x k))⁻¹ • φ) (x y) ≤ g (x y) := by
    have := (le_max_right _ _).trans hylo
    linarith
  have hqy : 0 < ((∑ k ∈ s, φ (x k))⁻¹ • φ) (x y) := by rw [hq]; exact div_pos hφy hNpos
  have hcpos : 0 < c * f₀ (x y) := by rw [← hc y hy]; linarith
  -- Step 4: at the point `x i` the exposing effect is `0`, which the forced table cannot meet.
  obtain ⟨_, hihi⟩ := hg i hi
  have hqi : ((∑ k ∈ s, φ (x k))⁻¹ • φ) (x i) = 0 := by rw [hq, hφi, zero_div]
  have hgi : g (x i) ≤ 0 := (hihi.trans (min_le_right _ _)).trans_eq hqi
  rw [hc i hi] at hgi
  have hc0 : 0 < c := pos_of_mul_pos_left hcpos hMpos.le
  nlinarith

/-- Step 5 (the induction on finite sets of indices). If every point is `1` under `u`, then on
every finite set `s` of indices whose points are exposed and have a joint table for every pair of
effects, a vanishing combination of the points of `s` has all its coefficients zero on `s`. -/
theorem coefficients_zero_on (x : ι → V) (u : V →ₗ[ℝ] ℝ) (hu : ∀ i, u (x i) = 1) :
    ∀ s : Finset ι, ExposedOn x s → AllPairsOn x s →
      ∀ g : ι → ℝ, ∑ i ∈ s, g i • x i = 0 → ∀ i ∈ s, g i = 0 := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hexp hall g hsum
    obtain rfl | hs := s.eq_empty_or_nonempty
    · simp
    obtain ⟨y, hy, f, hfy, hf0⟩ := exists_isolating_on x s u (fun i _ => hu i) hs hexp hall
    have hgy : g y = 0 := by
      have h := congrArg f hsum
      rw [map_sum, Finset.sum_eq_single y] at h
      · simpa [hfy] using h
      · intro j hj hjy
        simp [hf0 j hj hjy]
      · intro h'
        exact absurd hy h'
    have hsum' : ∑ i ∈ s.erase y, g i • x i = 0 := by
      rw [← Finset.add_sum_erase s _ hy, hgy, zero_smul, zero_add] at hsum
      exact hsum
    have hexp' : ExposedOn x (s.erase y) := by
      intro k hk
      obtain ⟨φ, h0, hk0, hpos⟩ := hexp k (Finset.mem_of_mem_erase hk)
      exact ⟨φ, fun i hi => h0 i (Finset.mem_of_mem_erase hi), hk0,
        fun j hj hjk => hpos j (Finset.mem_of_mem_erase hj) hjk⟩
    have hall' : AllPairsOn x (s.erase y) := by
      intro e e' he he'
      have hrest : ∀ d : V →ₗ[ℝ] ℝ, (∀ j ∈ s.erase y, 0 ≤ d (x j) ∧ d (x j) ≤ 1) →
          (∀ j ∈ s.erase y, (d - d (x y) • f) (x j) = d (x j)) ∧
          (∀ j ∈ s, 0 ≤ (d - d (x y) • f) (x j) ∧ (d - d (x y) • f) (x j) ≤ 1) := by
        intro d hd
        have hdj : ∀ j ∈ s.erase y, (d - d (x y) • f) (x j) = d (x j) := fun j hj => by
          simp [hf0 j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)]
        refine ⟨hdj, fun j hj => ?_⟩
        by_cases hjy : j = y
        · rw [hjy]
          simp [hfy]
        · rw [hdj j (Finset.mem_erase.2 ⟨hjy, hj⟩)]
          exact hd j (Finset.mem_erase.2 ⟨hjy, hj⟩)
      obtain ⟨ha, haeff⟩ := hrest e he
      obtain ⟨hb, hbeff⟩ := hrest e' he'
      obtain ⟨t, ht⟩ := hall _ _ haeff hbeff
      exact ⟨t, fun j hj => by
        rw [← ha j hj, ← hb j hj]
        exact ht j (Finset.mem_of_mem_erase hj)⟩
    intro i hi
    by_cases hiy : i = y
    · rw [hiy]
      exact hgy
    · exact ih _ (Finset.erase_ssubset hy) hexp' hall' g hsum' i (Finset.mem_erase.2 ⟨hiy, hi⟩)

/-- Finitely many exposed points, all `1` under a functional `u`, at which every pair of effects
has a joint table, are linearly independent. -/
theorem linearIndependent_of_exposedAt_allPairsAt [Fintype ι] {x : ι → V} (u : V →ₗ[ℝ] ℝ)
    (hu : ∀ i, u (x i) = 1) (hexp : ExposedAt x) (hall : AllPairsAt x) :
    LinearIndependent ℝ x := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  refine coefficients_zero_on x u hu Finset.univ (fun k _ => ?_) (fun e f he hf => ?_) c hc i
    (Finset.mem_univ i)
  · obtain ⟨φ, h0, hk, hpos⟩ := hexp k
    exact ⟨φ, fun i _ => h0 i, hk, fun j _ hj => hpos j hj⟩
  · obtain ⟨g, hg⟩ := hall e f (fun i => he i (Finset.mem_univ i))
      (fun i => hf i (Finset.mem_univ i))
    exact ⟨g, fun i _ => hg i⟩

/-- For finitely many exposed points, all `1` under a functional `u`: every pair of effects has a
joint table exactly when the points are linearly independent. -/
theorem allPairsAt_iff_linearIndependent [Fintype ι] {x : ι → V} (u : V →ₗ[ℝ] ℝ)
    (hu : ∀ i, u (x i) = 1) (hexp : ExposedAt x) :
    AllPairsAt x ↔ LinearIndependent ℝ x :=
  ⟨linearIndependent_of_exposedAt_allPairsAt u hu hexp, allPairsAt_of_linearIndependent⟩

/-- The unit premise cannot be dropped: the single point `0` of `ℝ` is exposed and every pair of
effects has a joint table there, no functional is `1` at it, and it is not linearly
independent. -/
theorem unit_premise_needed :
    ExposedAt (fun _ : Unit => (0 : ℝ)) ∧ AllPairsAt (fun _ : Unit => (0 : ℝ)) ∧
      (¬ ∃ u : ℝ →ₗ[ℝ] ℝ, ∀ i : Unit, u ((fun _ : Unit => (0 : ℝ)) i) = 1) ∧
      ¬ LinearIndependent ℝ (fun _ : Unit => (0 : ℝ)) := by
  refine ⟨fun k => ⟨0, fun _ => le_rfl, by simp, fun j hj => absurd (Subsingleton.elim j k) hj⟩,
    fun e f _ _ => ⟨0, fun _ => ?_⟩, fun ⟨u, hu⟩ => by simpa using hu (),
    fun h => LinearIndependent.ne_zero () h rfl⟩
  simp

/-- Three points of `ℝ × ℝ`: `(0, 1)`, `(1, 1)` and their midpoint `(1/2, 1)`. -/
noncomputable def midpointTriple : Fin 3 → ℝ × ℝ := ![(0, 1), (1, 1), (1 / 2, 1)]

/-- Exposedness cannot be dropped: the points `(0, 1)`, `(1, 1)`, `(1/2, 1)` are all `1` under the
second coordinate and every pair of effects has a joint table there (the functional with values
`e * f` at the two end points), yet they are not linearly independent. -/
theorem exposed_premise_needed :
    (∀ i, LinearMap.snd ℝ ℝ ℝ (midpointTriple i) = 1) ∧ AllPairsAt midpointTriple ∧
      ¬ LinearIndependent ℝ midpointTriple := by
  have hmid : midpointTriple 2 =
      (1 / 2 : ℝ) • midpointTriple 0 + (1 / 2 : ℝ) • midpointTriple 1 := by
    ext <;> simp [midpointTriple]
    all_goals norm_num
  have hlin : ∀ φ : ℝ × ℝ →ₗ[ℝ] ℝ,
      φ (midpointTriple 2) = (φ (midpointTriple 0) + φ (midpointTriple 1)) / 2 := by
    intro φ
    rw [hmid, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨fun i => ?_, fun e f he hf => ?_, fun h => ?_⟩
  · fin_cases i <;> simp [midpointTriple]
  · set a0 := e (midpointTriple 0)
    set a1 := e (midpointTriple 1)
    set b0 := f (midpointTriple 0)
    set b1 := f (midpointTriple 1)
    let g : ℝ × ℝ →ₗ[ℝ] ℝ :=
      (a0 * b0) • LinearMap.snd ℝ ℝ ℝ + (a1 * b1 - a0 * b0) • LinearMap.fst ℝ ℝ ℝ
    have hg0 : g (midpointTriple 0) = a0 * b0 := by simp [g, midpointTriple]
    have hg1 : g (midpointTriple 1) = a1 * b1 := by simp [g, midpointTriple]
    have t0 := product_mem_table (he 0).1 (he 0).2 (hf 0).1 (hf 0).2
    have t1 := product_mem_table (he 1).1 (he 1).2 (hf 1).1 (hf 1).2
    have h0 : max 0 (a0 + b0 - 1) ≤ g (midpointTriple 0) ∧
        g (midpointTriple 0) ≤ min a0 b0 := by rw [hg0]; exact t0
    have h1 : max 0 (a1 + b1 - 1) ≤ g (midpointTriple 1) ∧
        g (midpointTriple 1) ≤ min a1 b1 := by rw [hg1]; exact t1
    have h2 : max 0 (e (midpointTriple 2) + f (midpointTriple 2) - 1) ≤ g (midpointTriple 2) ∧
        g (midpointTriple 2) ≤ min (e (midpointTriple 2)) (f (midpointTriple 2)) := by
      rw [hlin e, hlin f, hlin g, hg0, hg1]
      obtain ⟨l0, u0⟩ := t0
      obtain ⟨l1, u1⟩ := t1
      have p0 := (le_max_left _ _).trans l0
      have q0 := (le_max_right _ _).trans l0
      have p1 := (le_max_left _ _).trans l1
      have q1 := (le_max_right _ _).trans l1
      have r0 := u0.trans (min_le_left _ _)
      have s0 := u0.trans (min_le_right _ _)
      have r1 := u1.trans (min_le_left _ _)
      have s1 := u1.trans (min_le_right _ _)
      exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
    refine ⟨g, fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · have := Fintype.linearIndependent_iff.1 h ![1, 1, -2] (by
      rw [Fin.sum_univ_three]
      ext <;> simp [midpointTriple]
      all_goals norm_num) 0
    norm_num at this


end OperationalSpace.Cones
