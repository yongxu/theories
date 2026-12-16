import ReturnDesk
import ProperControls

/-! Use only settings that pass calibration. Whenever the
derived vector maps erase the direction, every local detector on
every raw transmission agrees with the replacement. -/
namespace Relay.Travel
noncomputable section
open Set Filter Topology Radar Radar.Carrier
variable {G H V : Type*} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Travel G} {a : G →+ V} {x y : G} {k l : ℕ}

open Module
local notation "W" => (ℝ × V)
local notation "N" => (Module.finrank ℝ V)
variable {w f : ℕ → G → ℝ}

variable {P Q : Type*} {B : Stations a}

namespace Desk
variable {R : Desk D w P Q} {n i : ℕ} {ε : ℝ}

abbrev Checked (R : Desk D w P Q) (B : Stations a) :=
  {t : P × (V →ₗ[ℝ] V) // R.Calibrated B t.1 t.2}

def test (e : R.Calibrated B R.reset 0) : Test V (R.Checked B) where
  port t := t.val.2
  accept t := R.joint t.val.1
  prob t := R.prob t.val.1
  keep := ⟨(R.keep,LinearMap.id),R.through B⟩
  reset := ⟨(R.reset,0),e⟩
  through := rfl
  empty := rfl

theorem Controls.steers [FiniteDimensional ℝ V] (c : R.Controls B) :
    (test c.1).Steering := by
  intro F i p
  obtain ⟨t,h⟩ := c.2 F i p
  exact ⟨⟨(t,F),h⟩,rfl⟩

theorem zero_local (e : R.Calibrated B R.reset 0) (r : D.Coordinates a) (b : D.Fair w)
    (t : Fin n → R.Checked B) (z : (test e).Erases i t) :
    R.LocalZero i (fun j => (t j).val.1) := by
  intro q l y s
  have u := congrArg (B.tilt D w (R.read R.keep q)) (z (a y))
  simp only [map_add,map_smul,map_sum,map_zero,smul_eq_mul] at u
  have j (m) : R.read (t m).val.1 q l y = w l y * R.read R.keep q 1 0 +
      B.tilt D w (R.read R.keep q) ((test e).port (t m) (a y)) :=
    Calibrated.action (t m).property r b q s
  simp only [j,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,e.action r b q s,LinearMap.zero_apply,map_zero,add_zero]
  rw [(R.counter R.keep q).predict b r B s]
  linarith only [u]

theorem Stable.lift (h : R.Stable ε) (e : R.Calibrated B R.reset 0)
    (r : D.Coordinates a) (b : D.Fair w) : (test e).Stable ε :=
  ⟨h.1,fun n k t z => h.2 n k _ (zero_local e r b t z)⟩

end Desk

end
end Relay.Travel
