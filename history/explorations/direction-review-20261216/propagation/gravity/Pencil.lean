import Equilibrium

/-! Four transverse separation functions in a transported
orthonormal screen, initially at rest. The signed area agrees
with area near zero. Only the initial second variations enter. -/
namespace Horizon
noncomputable section
open Filter Topology

structure Pencil where
  A : ℝ
  positive : 0 < A
  u : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  z : ℝ → ℝ
  uu : u 0 = 1
  vv : v 0 = 0
  ww : w 0 = 0
  zz : z 0 = 1

namespace Pencil
variable (J : Pencil)

def area (s : ℝ) := J.A * (J.u s * J.z s - J.v s * J.w s)

theorem initial : J.area 0 = J.A := by simp [area,J.uu,J.zz,J.vv]

/-- The four entries refer to the screen map from geodesic
deviation. The trace need not be assigned separately. -/
structure Responds (a b c d : ℝ) : Prop where
  u : Rest J.u (-a)
  v : Rest J.v (-b)
  w : Rest J.w (-c)
  z : Rest J.z (-d)

variable {J} {a b c d : ℝ}

theorem Responds.focus (h : J.Responds a b c d) : Rest J.area (-(a+d)*J.A) := by
  have q := ((h.u.mul h.z).sub (h.v.mul h.w)).const_mul J.A
  rw [J.uu,J.zz,J.vv,J.ww] at q
  convert q using 1
  ring

theorem Responds.near (h : J.Responds a b c d) : ∀ᶠ s in 𝓝 (0:ℝ), 0 < J.area s :=
  h.focus.at_zero.continuousAt.eventually (eventually_gt_nhds (J.initial.symm ▸ J.positive))

end Pencil

structure Experiment where
  area : ℝ → ℝ
  stress : ℝ → ℝ
  heat : ℝ → ℝ
  acceleration : ℝ
  live : 0 < area 0
  positive : 0 < acceleration
  cont : ContinuousAt stress 0
  transport : ∀ᶠ s in 𝓝 (0:ℝ),
    HasDerivAt heat (s * (-(acceleration) * stress s * area s)) s

namespace Experiment
variable (J : Experiment)

theorem heat_rest (h : ContinuousAt J.area 0) :
    Rest J.heat (-J.acceleration * J.stress 0 * J.area 0) := by
  exact flux (j := fun s => -J.acceleration * J.stress s * J.area s)
    ((continuousAt_const.mul J.cont).mul h) J.transport

theorem variation {r : ℝ} (h : Rest J.area (-(r)*J.area 0)) (c : ℝ) :
    Rest (fun s => J.heat s - c*J.area s)
      ((c*r-J.acceleration*J.stress 0)*J.area 0) := by
  convert (J.heat_rest h.at_zero.continuousAt).sub (h.const_mul c) using 1
  ring

end Experiment
end
end Horizon
