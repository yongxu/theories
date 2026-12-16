import SpinReading
import ConeBlock

/-! A positive label of unit weight is exactly a density
matrix on two complex amplitudes. Light signals are precisely
the singular ones among these labels. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

open Relay
local notation "W" => (ℝ × V)
variable {u v : V} {f : (ℝ × V) → ℝ} {x y : ℝ × V}

open Spin
open scoped ComplexOrder
variable {e a b : V}

variable (h : g.Basis3 e a b)
include h

theorem boundary (x : W) :
    (asMatrix g e a b x).det = ((g.lorentz x x / 4 : ℝ) : ℂ) := by
  rw [block,area,Metric.lorentz,dot_sum h,pow_two x.1]

theorem future (x : W) : (asMatrix g e a b x).PosSemidef ↔ Future x := by
  rw [block,positive,g.future_iff,Metric.lorentz,dot_sum h,pow_two x.1,sub_nonneg]

theorem ordered (x y : W) :
    (asMatrix g e a b y - asMatrix g e a b x).PosSemidef ↔ Future (y-x) := by
  rw [← map_sub,future h]

theorem density (A : Op) :
    A.PosSemidef ∧ A.trace = 1 ↔ ∃ x : V, ‖x‖ ≤ 1 ∧ asMatrix g e a b (ray x) = A := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨⟨t,x⟩,rfl⟩ := (represents h A).mp u.isHermitian
    rw [total_weight] at v
    have j : t = 1 := by simpa using congrArg Complex.re v
    subst t
    exact ⟨x,(future h _).mp u,rfl⟩
  rintro ⟨x,i,rfl⟩
  exact ⟨(future h _).mpr i,by rw [total_weight];simp [ray]⟩

theorem singular (v : V) :
    (asMatrix g e a b (ray v)).det = 0 ↔ ‖v‖ = 1 := by
  rw [boundary h]
  simp only [Metric.lorentz,ray,g.square,Complex.ofReal_eq_zero]
  constructor <;> intro s <;> nlinarith [norm_nonneg v]

end
end Radar.Carrier
