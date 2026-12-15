import CountingLaw
import Mathlib.Topology.Instances.RealVectorSpace

/-! The cone spans the whole space. Extend a count by
differences. Exact additivity on the full cone and the
probability bound imply continuity and hence real linearity. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

open Relay
local notation "W" => (ℝ × V)
variable {u v : V} {f : (ℝ × V) → ℝ} {x y : ℝ × V}

namespace Counts

def pad (x : W) : W := (2*‖x‖,0)

omit [NormedSpace ℝ V] in
theorem padded (x : W) : Future (pad x) ∧ Future (x + pad x) := by
  have l : |x.1| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (norm_fst_le x)
  simp only [Future,pad,norm_zero,Prod.snd_add,Prod.fst_add,add_zero]
  exact ⟨by positivity,by linarith [(abs_le.mp l).1,norm_snd_le x]⟩

def more (f : W → ℝ) (x : W) := f (x + pad x) - f (pad x)

omit [NormedSpace ℝ V] in
theorem shift (c : Counts f) (i : Future y) (j : Future (x+y)) :
    more f x = f (x+y) - f y := by
  rw [more,sub_eq_sub_iff_add_eq_add,← c.together _ _ (padded x).2 i,
    ← c.together _ _ j (padded x).1]
  congr 1
  abel

omit [NormedSpace ℝ V] in
theorem more_add (c : Counts f) (x y : W) :
    more f (x+y) = more f x + more f y := by
  have b := future_sum (padded x).2 (padded y).2
  have e : (x+y)+(pad x+pad y) = x+pad x+(y+pad y) := by abel
  rw [c.shift (future_sum (padded x).1 (padded y).1) (e.symm ▸ b),e,
    c.together _ _ (padded x).2 (padded y).2,c.together _ _ (padded x).1 (padded y).1]
  unfold more
  ring

theorem linear (c : Counts f) : ∃ F : W →ₗ[ℝ] ℝ, ∀ x, Future x → F x = f x := by
  let A : W →+ ℝ := {
    toFun := more f
    map_zero' := by simp [more]
    map_add' := c.more_add }
  have m : Continuous A := by
    apply AddMonoidHomClass.continuous_of_bound A 3
    intro z
    have p := c.bounds _ (padded z).1
    have q := c.bounds _ (padded z).2
    have u : z.1 ≤ ‖z‖ := (le_abs_self z.1).trans
      ((Real.norm_eq_abs _).symm.le.trans (norm_fst_le z))
    change ‖more f z‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    unfold more
    change 0 ≤ f (pad z) ∧ f (pad z) ≤ 2*‖z‖ at p
    change 0 ≤ f (z+pad z) ∧ f (z+pad z) ≤ z.1+2*‖z‖ at q
    constructor <;> linarith [norm_nonneg z]
  refine ⟨(A.toRealLinearMap m).toLinearMap,fun z b => ?_⟩
  change more f z = _
  rw [more,c.together _ _ b (padded z).1,add_sub_cancel_right]

end Counts

end
end Radar.Carrier
