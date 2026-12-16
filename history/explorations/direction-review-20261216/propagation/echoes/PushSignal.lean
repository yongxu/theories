import DeformSignal

/-! If a path with timelike total displacement exists in an open
inertial domain, reachability persists near its endpoint. An
obstacle may produce an unattained infimum. It cannot force an
attained earliest reception at a timelike separation. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {A : Ruler (ℝ × V)} {x y : ℝ × V}

theorem interior_path (path : LocalFrame.Joined A.region (A.frame.causal g) x y)
    (i : y ∈ A.region) (d : ‖(y-x).2‖ < (y-x).1) :
    ∀ᶠ w in 𝓝 y, LocalFrame.Joined A.region (A.frame.causal g) x w := by
  obtain ⟨r,n,u⟩ := _root_.Metric.isOpen_iff.mp A.opened _ i
  let Y : W := (x.1 + ‖(y-x).2‖,y.2)
  have k : Future (Y-x) := by simp [Y,Future]
  have c : Continuous (fun a : ℝ => toward a y Y) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have live : ∀ᶠ a : ℝ in 𝓝 0, toward a y Y ∈ _root_.Metric.ball y r := by
    apply c.continuousAt.eventually
    simpa [toward] using _root_.Metric.ball_mem_nhds y n
  obtain ⟨a,⟨p,l⟩,b⟩ := (((deform (A := A) path x Y k).and
    (live.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have pos : 0 < a := b
  have idt : toward a x x = x := by rw [toward,sub_smul,one_smul,sub_add_cancel]
  rw [idt] at p
  let z := toward a y Y
  have small : ‖(y-z).2‖ < (y-z).1 := by
    have sp : (y-z).2 = 0 := by
      simp [z,toward,Y,sub_smul]
    rw [sp,norm_zero]
    change 0 < y.1 - ((1-a)*y.1+a*(x.1+‖(y-x).2‖))
    change ‖(y-x).2‖ < y.1-x.1 at d
    linarith only [mul_lt_mul_of_pos_left d pos]
  have con : ContinuousAt (fun w => w-z) y := continuousAt_id.sub_const _
  filter_upwards [con.snd.norm.eventually_lt con.fst small,
    _root_.Metric.ball_mem_nhds y n] with w m h
  exact p.join (through (A := A) u (convex_ball _ _) l h m.le g)

end
end Radar.Gradiometer
