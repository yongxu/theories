import PhaseState
import AlongRay
import FluxInput
import OneProbe
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Use an interval that actually belongs to a freely falling
clock. The comparison below never assumes that a local solution
extends for an arbitrarily specified duration. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

variable {v : ℝ × V} {c : A.frame.FreeFall p x v} {T : ℝ}

def Runs (c : A.frame.FreeFall p x v) (T : ℝ) :=
  ∀ t ∈ Icc 0 T, c.pos t ∈ A.region ∧
    HasDerivAt c.pos (A.frame.vec (c.pos t) (c.vel t)) t ∧
    HasDerivAt c.vel (-A.frame.omega p (c.pos t) (c.vel t) (c.vel t)) t

theorem short (h : x ∈ A.region) (c : A.frame.FreeFall p x v) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), Runs c T := by
  obtain ⟨l,r,⟨a,b⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((c.inside h).and (c.moves.and c.geodesic))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds b)] with T z
  exact fun _ m => w ⟨a.trans_le m.1,m.2.trans_lt z⟩

theorem fixed_ratio {f : ℝ → ℝ} (h : ∀ t ∈ Icc 0 T, HasDerivAt f 0 t) :
    ∀ t ∈ Icc 0 T, f t = f 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with a|a
  · rw [a]
  have d (y) (i : y ∈ Icc 0 t) : HasDerivAt f 0 y :=
    h _ ⟨i.1,i.2.trans ht.2⟩
  obtain ⟨y,_,m⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) a
    (fun z i => (d z i).continuousAt.continuousWithinAt)
    (fun z i => d z (Ioo_subset_Icc_self i))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp m.symm).resolve_right (sub_pos.mpr a).ne')

theorem future_pos (ee : g.dot e e = 1) (time : g.tensor v v = 1) (live : 0 < v.1) :
    0 < g.tensor (1,e) v := by
  rw [Metric.tensor_apply,one_mul]
  rw [Metric.tensor_apply,g.square] at time
  have p : ‖v.2‖ < v.1 := by nlinarith [norm_nonneg v.2]
  exact sub_pos.mpr ((g.cauchy_unit ee _).trans_lt p)

theorem Runs.proper (r : Runs c T) (time : g.tensor v v = 1) (z : ℝ) (h : z ∈ Icc 0 T) :
    g.tensor (c.vel z) (c.vel z) = 1 := by
  have pair (t) (i : t ∈ Icc 0 T) :
      HasDerivAt (fun y => g.tensor (c.vel y) (c.vel y)) 0 t := by
    have n := (r t i).2.2
    have d := (p.continuousTensor.hasFDerivAt.comp_hasDerivAt t n).clm_apply n
    let w := A.frame.omega p (c.pos t) (c.vel t) (c.vel t)
    have zero : g.tensor (-w) (c.vel t) + g.tensor (c.vel t) (-w) = 0 := by
      simp only [w,map_neg,LinearMap.neg_apply]
      linarith [A.frame.metric p (c.pos t) (c.vel t) (c.vel t) (c.vel t)]
    rw [← zero]
    exact d
  simpa only [c.initial,time] using fixed_ratio pair z h

theorem Runs.future (r : Runs c T) (time : g.tensor v v = 1) (live : 0 < v.1)
    (z : ℝ) (h : z ∈ Icc 0 T) : 0 < (c.vel z).1 := by
  by_contra! m
  have ct : ContinuousOn (fun t => (c.vel t).1) (Icc 0 z) :=
    fun _ i => (r _ ⟨i.1,i.2.trans h.2⟩).2.2.continuousAt.fst.continuousWithinAt
  obtain ⟨w,i,a⟩ := intermediate_value_Icc' h.1 ct (show 0 ∈ Icc (c.vel z).1 (c.vel 0).1 from
    ⟨m,by rw [c.initial];exact live.le⟩)
  have q := r.proper time w ⟨i.1,i.2.trans h.2⟩
  change (c.vel w).1 = 0 at a
  rw [Metric.tensor_apply,a,g.square] at q
  nlinarith

end
end Radar.Radiation
