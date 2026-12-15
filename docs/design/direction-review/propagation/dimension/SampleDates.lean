import RatioTest
import Magnify

/-! Actual stations and integer dates approximate all the required
event positions at one scale. Even the station clock offsets may
be unbounded. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V}

open Filter Topology

theorem date (c : ℕ → ℝ) (t : ℝ) :
    ∃ s : ℕ → ℤ, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ((s n:ℝ) - c n)) atTop (𝓝 t) := by
  let f (n : ℕ) := (n:ℝ)*t + c n
  refine ⟨fun n => ⌊f n⌋,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε h
  obtain ⟨b,u⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop b,eventually_gt_atTop (0:ℕ)] with n j i
  have a := (div_lt_iff₀ h).mp (u.trans_le (Nat.cast_le.mpr j))
  have p : (0:ℝ) < n := Nat.cast_pos.mpr i
  have eq : (n:ℝ)⁻¹ * ((⌊f n⌋:ℝ) - c n) - t = (n:ℝ)⁻¹ * ((⌊f n⌋:ℝ) - f n) := by
    unfold f
    field_simp
    ring
  rw [Real.dist_eq,eq,abs_mul,abs_of_pos (inv_pos.mpr p),inv_mul_lt_iff₀ p,abs_lt]
  constructor <;> linarith [Int.floor_le (f n),Int.lt_floor_add_one (f n)]

variable {G : Type*} [AddCommGroup G]

def register (a : G →+ V) (d : G → ℝ) (u : ℤ × G) : W := ((u.1:ℝ)-d u.2,a u.2)

theorem stations (a : G →+ V) (full : Submodule.span ℝ (range a) = ⊤) (d : G → ℝ) :
    Samples (register a d) := by
  intro x
  obtain ⟨p,r⟩ := Relay.magnify a (v := x.2) (by rw [full]; trivial)
  obtain ⟨s,t⟩ := date (fun i => d (p i)) x.1
  exact ⟨fun i => (s i,p i),t.prodMk_nhds r⟩

end
end Radar.CausalCuts
