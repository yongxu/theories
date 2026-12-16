import PhaseState
import FallingMeter

/-! Along a clock the frequency divided by the rate is constant. -/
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

namespace Illuminated
variable (t : Illuminated A p j) (d : A.Gradient g N) (nz : j ≠ 0)
  (w : Runs c T)

abbrev freq (g : Metric V) (e : V) (c : A.frame.FreeFall p x v) (z : ℝ) :=
  g.tensor (1,e) (c.vel z)

include t d nz w

theorem clock (z : ℝ) (h : z ∈ Icc 0 T) :
    HasDerivAt (fun y => A.rate (c.pos y))
      (A.rate (c.pos z)*(N (c.pos z)).1*freq g e c z) z := by
  obtain ⟨a,m,_⟩ := w z h
  have q := (((A.smooth _ a).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z m)
  rw [d.2 _ a,A.vec a,t.aligned d nz a,map_smul g.tensor,LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul] at q
  convert q using 1
  unfold freq
  ring

theorem shift (z : ℝ) (h : z ∈ Icc 0 T) :
    HasDerivAt (freq g e c) ((N (c.pos z)).1*(freq g e c z)^2) z := by
  obtain ⟨a,_,r⟩ := w z h
  rw [d.omega p a,t.aligned d nz a] at r
  haveI := p.finite
  have m := (g.tensor (1,e)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z r
  convert m using 1
  change _ = g.tensor (1,e) _
  have n := (beam_axes p.ee p.ea p.aa).1
  simp only [freq,map_neg,map_sub,map_smul,LinearMap.smul_apply,smul_eq_mul,n]
  ring

theorem steady (z : ℝ) (h : z ∈ Icc 0 T) :
    freq g e c z = (g.tensor (1,e) v/A.rate x) * A.rate (c.pos z) := by
  let f := fun y => freq g e c y / A.rate (c.pos y)
  have q (y) (i : y ∈ Icc 0 T) : HasDerivAt f 0 y := by
    have n := (A.positive _ (w y i).1).ne'
    convert (t.shift d nz w y i).div (t.clock d nz w y i) n using 1
    ring
  have q' := fixed_ratio q z h
  simpa only [f,freq,c.initial,c.start,div_eq_iff (A.positive _ (w z h).1).ne'] using q'

end Illuminated
end
end Radar.Radiation
