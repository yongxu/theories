import MeterRun
import TwoEnds

/-! Compute the evolution needed for the two endpoint argument
and express both endpoint values in terms of electromagnetic
measurements by the same freely falling observer. -/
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
variable (t : Illuminated A p j) (d : A.Gradient g N) (nz : j ≠ 0) (w : Runs c T)
include t d nz w

theorem sample : Sample T (g.tensor (1,e) v / A.rate x) j
    (fun z => A.rate (c.pos z)) (fun z => (N (c.pos z)).1) := by
  refine ⟨fun z h => A.positive _ (w z h).1,?_,?_⟩
  · intro z h
    have q := (A.positive _ (w z h).1).ne'
    have m := (t.clock d nz w z h).inv q
    rw [t.steady d nz w z h] at m
    convert m using 1
    field_simp
  · intro z h
    obtain ⟨a,m,_⟩ := w z h
    have q := ((d.1 _ a).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z m
    have r := (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt z q
    rw [t.phase_rule d nz a,A.vec a,map_smul (g.tensor (1,e)),smul_eq_mul,
      show g.tensor (1,e) (c.vel z) = _ from t.steady d nz w z h] at r
    convert r using 1
    rw [map_smul,smul_eq_mul,show (ContinuousLinearMap.fst ℝ ℝ V) (1,e) = 1 from rfl]
    ring

omit t d nz w in
theorem reading (p : g.Basis3 e a b) (c : A.frame.FreeFall p x v) (z : ℝ) :
    c.stress (light A g (1,e) (0,a)) z =
      A.rate (c.pos z)^4 * (freq g e c z)^2 := by
  haveI := p.finite
  rw [LocalFrame.FreeFall.stress,light_value (beam_axes p.ee p.ea p.aa),
    LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,flux_apply,freq,sq]

theorem later (z : ℝ) (h : z ∈ Icc 0 T) :
    c.stress (light A g (1,e) (0,a)) z =
      (g.tensor (1,e) v / A.rate x)^2 * A.rate (c.pos z)^6 := by
  rw [reading p,t.steady d nz w z h]
  ring

omit t d nz w in
theorem earlier (p : g.Basis3 e a b) (c : A.frame.FreeFall p x v) :
    c.stress (light A g (1,e) (0,a)) 0 =
      (g.tensor (1,e) v)^2 * A.rate x^4 := by
  rw [reading p,freq,c.start,c.initial,mul_comm]

end Illuminated
end
end Radar.Radiation
