import Pencil
import Mathlib.Tactic.FieldSimp

/-! Compare actual heat and area increments, at any sequence of
past affine parameters approaching the event. Positive entropy per
area and temperature per unit acceleration are independent inputs. -/
namespace Horizon
noncomputable section
open Filter Topology

structure Constants where
  entropy : ℝ
  thermal : ℝ
  entropy_pos : 0 < entropy
  thermal_pos : 0 < thermal

namespace Constants
variable (K : Constants)

def coupling := (K.thermal * K.entropy)⁻¹

theorem positive : 0 < K.coupling := inv_pos.mpr (mul_pos K.thermal_pos K.entropy_pos)

def temperature (J : Experiment) := K.thermal * J.acceleration

def gap (J : Experiment) (s : ℝ) :=
  ((J.heat s-J.heat 0) - K.temperature J * K.entropy * (J.area s-J.area 0)) / s^2

def Balanced (J : Experiment) (s : ℕ → ℝ) :=
  Tendsto (fun n => K.gap J (s n)) atTop (𝓝 0)

variable (J : Experiment) {r : ℝ}

theorem coefficient (focus : Rest J.area (-r*J.area 0)) :
    Tendsto (K.gap J) (𝓝[<] (0:ℝ))
      (𝓝 (J.acceleration * J.area 0 / 2 *
        (K.thermal * K.entropy * r - J.stress 0))) := by
  have h := (J.variation focus (K.temperature J * K.entropy)).limit
  have eq : ((K.temperature J * K.entropy * r - J.acceleration * J.stress 0)*J.area 0)/2 =
      J.acceleration * J.area 0 / 2 * (K.thermal * K.entropy * r - J.stress 0) := by
    unfold temperature
    ring
  rw [eq] at h
  apply h.congr'
  filter_upwards with s
  unfold gap
  ring

theorem balance_iff (focus : Rest J.area (-r*J.area 0)) {s : ℕ → ℝ}
    (past : Tendsto s atTop (𝓝[<] (0:ℝ))) :
    K.Balanced J s ↔ r = K.coupling * J.stress 0 := by
  have h : Tendsto (fun n => K.gap J (s n)) atTop _ := (K.coefficient J focus).comp past
  have p : 0 < J.acceleration * J.area 0 / 2 := half_pos (mul_pos J.positive J.live)
  have q := (mul_pos K.thermal_pos K.entropy_pos).ne'
  have eq : r = K.coupling * J.stress 0 ↔ K.thermal*K.entropy*r - J.stress 0 = 0 := by
    rw [coupling,inv_mul_eq_div,eq_div_iff q,sub_eq_zero,mul_comm r]
  rw [eq]
  constructor
  · intro b
    exact (mul_eq_zero.mp (tendsto_nhds_unique h b)).resolve_left p.ne'
  · intro e
    rw [e,mul_zero] at h
    exact h

end Constants
end
end Horizon
