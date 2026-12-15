import LightData
import OneProbe
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Segment

/-! A proper clock can accelerate. The relation `First` uses only
causal paths, the clock trajectory and the order on its display.
Elapsed times will also use the unit normalization of each clock. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}

structure Clock (F : LocalFrame (ℝ × V) (ℝ × V)) (p : g.Basis3 e a b) where
  duration : Set ℝ
  interval : Convex ℝ duration
  pos : ℝ → W
  vel : ℝ → W
  inside : ∀ t ∈ duration, pos t ∈ F.region
  future : ∀ t ∈ duration, Future (vel t)
  normalized : ∀ t ∈ duration, g.tensor (vel t) (vel t) = 1
  time : ∀ t ∈ duration, HasDerivAt pos (F.vec (pos t) (vel t)) t

variable {p} {A : Ruler (ℝ × V)} {F : LocalFrame (ℝ × V) (ℝ × V)}
  {n : V} {x y : ℝ × V}

def Clock.Free (C : Clock F p) :=
  ∀ t ∈ C.duration, HasDerivAt C.vel (-F.omega p (C.pos t) (C.vel t) (C.vel t)) t

def First (x : W) (C : Clock F p) (t : ℝ) :=
  t ∈ C.duration ∧ LocalFrame.Joined F.region (F.causal g) x (C.pos t) ∧
  ∀ s ∈ C.duration, s < t → ¬ LocalFrame.Joined F.region (F.causal g) x (C.pos s)

theorem First.unique {C : Clock F p} {s : ℝ} (a : First x C s) (b : First x C t) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact (b.2.2 s a.1 h a.2.1).elim
  · exact h
  · exact (a.2.2 t b.1 h b.2.1).elim

def reading (g : Metric V) (n : V) := g.tensor (1,n)

theorem nonnegative (nn : g.dot n n = 1) (d : Future y) : 0 ≤ reading g n y := by
  rw [reading,Metric.tensor_apply,one_mul]
  exact sub_nonneg.mpr ((g.cauchy_unit nn _).trans d)

theorem increases (p : g.Basis3 e a b) (nn : g.dot n n = 1)
    (path : LocalFrame.Joined A.region (A.frame.causal g) x y) :
    reading g n x ≤ reading g n y := by
  haveI := p.finite
  let L := (reading g n).toContinuousLinearMap
  induction path with
  | join a b m t => exact m.trans t
  | segment c d inside regular go =>
    have m (s) (h : s ∈ Icc (0:ℝ) 1) : HasDerivAt (L ∘ c) (L (d s)) s :=
      L.hasFDerivAt.comp_hasDerivAt s (regular _ h)
    have k : MonotoneOn (L ∘ c) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s h =>
        (m _ h).continuousAt.continuousWithinAt)
        (fun s h => (m _ (interior_subset h)).differentiableAt.differentiableWithinAt)
      intro s h
      have a := interior_subset h
      rw [(m s a).deriv]
      exact nonnegative nn ((A.future g (inside _ a) _).mp (go _ a))
    exact k (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

theorem clock_strict (C : Clock A.frame p) (nn : g.dot n n = 1) :
    StrictMonoOn (fun t => reading g n (C.pos t)) C.duration := by
  haveI := p.finite
  let L := (reading g n).toContinuousLinearMap
  have m (s) (h : s ∈ C.duration) : HasDerivAt (fun t => reading g n (C.pos t))
      (A.rate (C.pos s) * reading g n (C.vel s)) s := by
    have r := L.hasFDerivAt.comp_hasDerivAt s (C.time s h)
    rw [A.vec (C.inside s h),map_smul,smul_eq_mul] at r
    exact r
  apply strictMonoOn_of_deriv_pos C.interval (fun s h => (m _ h).continuousAt.continuousWithinAt)
  intro s h
  have i := interior_subset h
  rw [(m _ i).deriv]
  apply mul_pos (A.positive _ (C.inside _ i))
  have u := C.normalized s i
  have f := C.future s i
  change ‖(C.vel s).2‖ ≤ (C.vel s).1 at f
  rw [Metric.tensor_apply,g.square] at u
  rw [reading,Metric.tensor_apply,one_mul]
  exact sub_pos.mpr ((g.cauchy_unit nn _).trans_lt
    (lt_of_le_of_ne f (by intro d; rw [d] at u; nlinarith)))

end
end Radar.Gradiometer
