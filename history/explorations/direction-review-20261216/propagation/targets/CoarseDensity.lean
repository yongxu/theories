import ExactTarget
import FiniteBalls
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! In finite dimension every point lies a bounded distance from
a station. Uniformly bounded travel inside radar balls therefore
controls the last leg of any trip. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {a : G →+ V} {D : Travel G}

theorem radius [FiniteDimensional ℝ V] (full : Submodule.span ℝ (range a) = ⊤) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v, ∃ x, ‖a x - v‖ ≤ R := by
  classical
  let b := Module.finBasis ℝ V
  choose C p h using fun i => tracks a full (b i)
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun _ _ => p _),?_⟩
  intro v
  choose x m using fun i => h i (b.repr v i)
  refine ⟨∑ i, x i,?_⟩
  rw [map_sum,← b.sum_repr v,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => m i)

theorem step_towards {R : ℝ} (r : 0 ≤ R) (h : ∀ v, ∃ x, ‖a x - v‖ ≤ R)
    (x : G) {n : ℕ} (m : ‖a x‖ ≤ (n:ℝ)+1+R) :
    ∃ y, ‖a y‖ ≤ (n:ℝ)+R ∧ ‖a (x-y)‖ ≤ 1+2*R := by
  by_cases b : ‖a x‖ ≤ (n:ℝ)+R
  · exact ⟨x,b,by simp; positivity⟩
  have le : (n:ℝ) ≤ ‖a x‖ := by linarith
  have pos : 0 < ‖a x‖ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let v := ((n:ℝ)/‖a x‖) • a x
  have sz : ‖v‖ = n := by
    unfold v
    rw [norm_smul_of_nonneg (show 0 ≤ (n:ℝ)/‖a x‖ by positivity),div_mul_cancel₀ _ pos.ne']
  have rm : ‖a x-v‖ = ‖a x‖ - n := by
    rw [show a x-v = (1-(n:ℝ)/‖a x‖) • a x by rw [sub_smul,one_smul],
      norm_smul_of_nonneg (sub_nonneg.mpr ((div_le_one pos).mpr le)),
      sub_mul,one_mul,div_mul_cancel₀ _ pos.ne']
  obtain ⟨y,t⟩ := h v
  refine ⟨y,?_,?_⟩
  · linarith only [sz,t,norm_sub_norm_le (a y) v]
  · rw [map_sub]
    have k := norm_sub_le (a x-v) (a y-v)
    rw [sub_sub_sub_cancel_right] at k
    linarith only [k,rm,t,m]

namespace Travel

theorem finite_controlled [FiniteDimensional ℝ V] (D : Travel G)
    (full : Submodule.span ℝ (range a) = ⊤) (ball : FiniteBalls a) : D.Controlled a := by
  obtain ⟨R,r,h⟩ := radius full
  obtain ⟨K,t⟩ := ((ball (1+2*R)).image (fun x => (D.ticks x:ℝ))).bddAbove
  have k : 0 ≤ K := by
    have d : (D.ticks 0:ℝ) ≤ K := t ⟨0,by simp; positivity,rfl⟩
    simpa [D.idle] using d
  have bound (n : ℕ) (x) (m : ‖a x‖ ≤ (n:ℝ)+R) : (D.ticks x:ℝ) ≤ K*(n+1) := by
    induction n generalizing x with
    | zero =>
      have q : (D.ticks x:ℝ) ≤ K := t ⟨x,show ‖a x‖ ≤ 1+2*R by push_cast at m; linarith,rfl⟩
      simpa using q
    | succ n ih =>
      rw [Nat.cast_succ] at m ⊢
      obtain ⟨y,i,j⟩ := step_towards r h x m
      have q : (D.ticks (x-y):ℝ) ≤ K := t ⟨_,j,rfl⟩
      have w := (Nat.cast_le (α := ℝ)).mpr (D.join (x-y) y)
      rw [sub_add_cancel,Nat.cast_add] at w
      linarith only [w,q,ih y i]
  refine ⟨2*K,by positivity,fun x => ?_⟩
  have v := Nat.le_ceil ‖a x‖
  have u := Nat.ceil_lt_add_one (norm_nonneg (a x))
  exact (bound _ x (by linarith : ‖a x‖ ≤ (⌈‖a x‖⌉₊:ℝ) + R)).trans
    (by nlinarith [mul_le_mul_of_nonneg_left u.le k,mul_nonneg k (norm_nonneg (a x))])

omit [NormedSpace ℝ V] in
theorem Controlled.finite_balls (h : D.Controlled a) (small : D.LocallyFinite) :
    FiniteBalls a := by
  obtain ⟨C,c,b⟩ := h
  intro R
  obtain ⟨n,m⟩ := exists_nat_gt (C*(1+R))
  apply (small n).subset
  intro x i
  exact (Nat.cast_le (α := ℝ)).mp ((b x).trans
    ((mul_le_mul_of_nonneg_left (add_le_add_right i _) c).trans m.le))

end Travel
end
end Relay
