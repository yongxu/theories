import IlluminatedLaw
import Flash

/-! Test the radial experiment when the field measured by the two
stations also supplies the whole null part of the gravitational source.
Only nine null contractions of the field equation are used. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

namespace Shell
open Maxwell.Cone
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable [FiniteDimensional ℝ V] {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)} {u v : ℝ × V}

def coeff (A : Ruler (ℝ × V)) (g : Metric V) (F : W → (Op)) (j : ℝ) (x : W) :=
  j * A.rate x^3 * intensity g F x

def offset (A : Ruler (ℝ × V)) (g : Metric V) (F : W → (Op)) (N : W → W) (j : ℝ) (x : W) :=
  Ruler.traceClock g N x - coeff A g F j x

def Balance (A : Ruler (ℝ × V)) (p : g.Basis3 e a b) (F : W → (Op)) (j : ℝ) :=
  (A.frame.patch p).Nine e a b (A.frame.ricci p)
    (fun y => stress g (raised (scale A) F y)) (2*j)

structure Site (A : Ruler (ℝ × V)) (g : Metric V) (F : W → (Op)) (x : W) : Prop where
  mem : x ∈ A.region
  off : x.2 ≠ 0
  light : Outward g (scale A) F x

theorem Site.around (w : Site A g F x) : ∀ᶠ y in 𝓝 x, Site A g F y := by
  have m : ∀ᶠ y in 𝓝 x, y.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually (eventually_ne_nhds w.off)
  filter_upwards [A.opened.mem_nhds w.mem,m,eventually_eventually_nhds.mpr w.light]
    with _ h i z using ⟨h,i,z⟩

theorem hessian (t : Balance A p F j) (d : A.Gradient g N) (w : Site A g F x) (v : W) :
    fderiv ℝ N x v = (coeff A g F j x*g.tensor (ray x) v) • ray x +
      offset A g F N j x • v := by
  have m := (lit_iff.mp w.light.here).2
  refine directional (p := p) d w.mem m.1 (coeff A g F j x) ?_ v
  intro i
  dsimp only
  rw [t x w.mem i]
  dsimp only
  rw [raised,stress_changes,power m,scale, inv_pow (A.rate x) 2,inv_inv]
  unfold coeff intensity
  ring

omit [FiniteDimensional ℝ V] in
theorem line (x u : W) : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)

omit [FiniteDimensional ℝ V] in
theorem at_line {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : W → Y} (h : DifferentiableAt ℝ f x) (u : W) :
    HasDerivAt (fun t : ℝ => f (x+t • u)) (fderiv ℝ f x u) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line x u) (by simp)

end Shell
end
end Radar.Radiation
