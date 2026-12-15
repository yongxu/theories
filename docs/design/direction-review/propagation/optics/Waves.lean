import LightModes

/-! Connect the characteristic equations to derivatives of genuine
plane profiles. One affine profile at one event already tests
both equations. No choice of transverse screen occurs here. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

def wave (g : Metric V) (k : W) (A : (Op)) (h : ℝ → ℝ) (x : W) : (Op) :=
  h (g.tensor k x) • A

theorem phase (g : Metric V) (k x u : W) :
    HasDerivAt (fun t : ℝ => g.tensor k (x+t • u)) (g.tensor k u) 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (g.tensor k u)).const_add (g.tensor k x)

theorem profile {h : ℝ → ℝ} {c : ℝ} (d : HasDerivAt h c (g.tensor k x)) (A : (Op)) :
    Partial (wave g k A h) x (symbol g k (c • A)) := by
  intro u v
  have d' : HasDerivAt h c (g.tensor k (x+(0:ℝ) • u)) := by simpa using d
  have s := d'.comp (0:ℝ) (phase g k x u)
  simpa only [Function.comp_def,wave,LinearMap.smul_apply,symbol,smulRight_apply,
    smul_smul,mul_comm] using s.smul_const (A v)

variable [FiniteDimensional ℝ V]

theorem Mode.scale (t : Mode g k A) (c : ℝ) : Mode g k (c • A) := by
  refine ⟨t.1.scale c,cyclic.mpr ?_,(transverse (t.1.scale c)).mpr ?_⟩
  · intro u v w
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul]
    linear_combination c * cyclic.mp t.2.1 u v w
  · rw [LinearMap.smul_apply,(transverse t.1).mp t.2.2,smul_zero]

theorem Mode.flat (t : Mode g k A) {h : ℝ → ℝ} {c : ℝ}
    (d : HasDerivAt h c (g.tensor k x)) :
    FreeAt g (fun _ => 1) (wave g k A h) x :=
  ⟨zero_lt_one,t.1.scale _,_,flat_data.mpr (profile d A),(t.scale c).2⟩

def beam (g : Metric V) (k : W) (A : (Op)) := wave g k A (fun s => 1+s)

omit [FiniteDimensional ℝ V] in
theorem at_zero (g : Metric V) (k : W) (A : (Op)) : beam g k A 0 = A := by
  simp [beam,wave]

theorem beam_iff : FreeAt g (fun _ => 1) (beam g k A) 0 ↔ Mode g k A := by
  have d := (hasDerivAt_id' (g.tensor k 0)).const_add (1:ℝ)
  constructor
  · intro p
    have e : Skew g A := by simpa only [at_zero] using p.2.1
    have a := ((flat_data.mpr (profile d A)).read (flat_scale _ _) p.2.1).mp p
    exact ⟨e,by simpa only [one_smul] using a⟩
  · intro t
    exact t.flat d

end
end Radar.Maxwell
