import SlabDrift

/-! The frame velocity solves the Lorentz force equation
for every charge-to-mass ratio, on the entire stated duration.
Zero charge gives the geodesic of the original clock. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

variable [FiniteDimensional ℝ V]

theorem correct (z : ℝ) (i : r ∈ slab) :
    HasDerivAt (speed e a s z)
      (length s r ^ 2 •
      (z • (scene p d).field (point e a s z r) (speed e a s z r) -
      (scene p d).Ω (point e a s z r) (speed e a s z r) (speed e a s z r))) r := by
  have j := inside p s z i
  have y := (positive d i).ne'
  have c : factor g K s (point e a s z r) = length s r := by rw [factor,phase p,length]
  convert speed_d d e a z i using 1
  simp only [scene,raised,field,c,LinearMap.smul_apply,(gradient d g K).omega p j,
    unit p d z i,B,rate p d,map_smul g.tensor,smul_eq_mul,polar_apply]
  simp only [speed,map_smul,smul_eq_mul,axis p,sideways p,slope]
  match_scalars <;> field_simp
  ring

theorem position_d (z : ℝ) (i : t ∈ duration s) :
    HasDerivAt (point e a s z ∘ readAt s)
      ((scene p d).frame.vec (point e a s z (readAt s t)) (speed e a s z (readAt s t))) t := by
  have j := (runs d i).1
  change HasDerivAt _ ((model g K d).frame.vec _ _) _
  rw [(model g K d).vec (inside p s z j),rate p d,speed,smul_smul,← sq,inv_pow]
  exact (point_d d e a z _).scomp t (read_d d i)

theorem velocity_d (z : ℝ) (i : t ∈ duration s) :
    HasDerivAt (speed e a s z ∘ readAt s)
      (z • (scene p d).field (point e a s z (readAt s t)) (speed e a s z (readAt s t)) -
        (scene p d).Ω (point e a s z (readAt s t)) (speed e a s z (readAt s t))
          (speed e a s z (readAt s t))) t := by
  have j := (runs d i).1
  have a := (correct p d z j).scomp t (read_d d i)
  rwa [inv_smul_smul₀ (pow_ne_zero _ (positive d j).ne')] at a

def flight (z : ℝ) : (scene p d).Probe 0 O z where
  domain := duration s
  opened := isOpen_Ioo
  connected := isPreconnected_Ioo
  now := (at_zero d).2
  path := point e a s z ∘ readAt s
  speed := speed e a s z ∘ readAt s
  start := by rw [Function.comp_apply,(at_zero d).1,starts]
  initial := by rw [Function.comp_apply,(at_zero d).1,rests]
  moves := by
    refine ⟨fun t i => inside p s z (runs d i).1,fun t i => position_d p d z i,fun t i => ?_⟩
    rw [Pi.zero_apply,zero_add]
    exact velocity_d p d z i

theorem located (z r : ℝ) :
    (flight p d z).path (elapsed s r) = point e a s z r := by
  simp only [flight,Function.comp_apply,read_back d]

theorem before (z : ℝ) {l : ℝ} (i : l ∈ slab) (j : r ∈ slab) (m : l ≤ r) :
    (scene p d).frame.Reaches g (point e a s z l) (point e a s z r) := by
  rw [← located p d z,← located p d z]
  exact (flight p d z).route (compatible p d) g.clock_unit one_pos
    (clock_inside d i) (clock_inside d j) ((grows d).monotone m)

end
end Radar.Radiation.Signal
