import Worlds
import MeasuredFour

/-! The medium can honor an exact integer deadline on a chosen
set of lines while missing it by one tick on the other lines. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts
variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup G]
  (f : V → Prop) (a : G →+ V)

structure Rule : Prop where
  zero : f 0
  scale : ∀ v, f v → ∀ t : ℝ, f (t • v)

open Classical in
def charge (v : V) : ℕ :=
  if f v then ⌈‖v‖⌉₊ else ⌊‖v‖⌋₊ + 1

omit [InnerProductSpace ℝ V] in
theorem charge_le {v : V} {k : ℕ} :
    charge f v ≤ k ↔ ‖v‖ ≤ k ∧ (‖v‖ = (k:ℝ) → f v) := by
  unfold charge
  split
  · rename_i h
    simp [h,Nat.ceil_le]
  rename_i h
  rw [← Nat.lt_iff_add_one_le,Nat.floor_lt (norm_nonneg _)]
  exact ⟨fun e => ⟨e.le,fun u => (e.ne u).elim⟩,fun ⟨e,r⟩ => e.lt_of_ne (fun u => h (r u))⟩

omit [InnerProductSpace ℝ V] in
theorem window (v : V) :
    ‖v‖ ≤ (charge f v:ℝ) ∧ (charge f v:ℝ) ≤ ‖v‖ + 1 := by
  refine ⟨(charge_le f |>.mp (le_refl (charge f v))).1,?_⟩
  unfold charge
  split
  · exact (Nat.ceil_lt_add_one (norm_nonneg _)).le
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (norm_nonneg _)) _

variable {f} (r : Rule f)
include r

theorem Rule.sum {x y : V} (hx : f x) (hy : f y)
    (e : ‖x+y‖ = ‖x‖ + ‖y‖) : f (x+y) := by
  by_cases h : x = 0
  · simpa only [h,zero_add] using hy
  have q : ‖x‖ • (x+y) = (‖x‖+‖y‖) • x := by
    rw [smul_add,add_smul,norm_add_eq_iff_real.mp e]
  have k := r.scale _ (r.scale x hx (‖x‖+‖y‖)) ‖x‖⁻¹
  rwa [← q,inv_smul_smul₀ (norm_ne_zero_iff.mpr h)] at k

theorem Rule.join (x y : V) : charge f (x+y) ≤ charge f x + charge f y := by
  rw [charge_le,Nat.cast_add]
  have u := (window f x).1
  have v := (window f y).1
  have t := norm_add_le x y
  refine ⟨t.trans (add_le_add u v),fun e => ?_⟩
  have eq (z) := ((charge_le f).mp (le_refl (charge f z))).2
  exact r.sum (eq x (by linarith)) (eq y (by linarith)) (by linarith)

end
end Relay.Deadline
