import CarriedState
import NearMap

/-! Solve the initial-value problem in a common local chart.
This builds a map matching the event, the actual observer, the
clocks and the covariant two-form. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

variable {y v w : ℝ × V} {c : A.frame.FreeFall p x v} {q : H.frame.FreeFall p y w} {T : ℝ}

namespace BeamMap
variable {U : Ruler (ℝ × V)} {r : ℝ} (L : BeamMap g (1,e) (0,a) v w (r⁻¹^2))
  (maps : MapsTo (L.point x y) U.region H.region)

def chart (L : BeamMap g (1,e) (0,a) v w (r⁻¹^2))
    (maps : MapsTo (L.point x y) U.region H.region) : Overlap U.frame H.frame where
  atPoint := L.point x y
  inside _ h := maps h
  smooth _ _ := by unfold point; fun_prop

variable (pos : 0 < r) (f : ∀ z ∈ U.region, H.rate (L.point x y z) = r * U.rate z)
include f

theorem matrix {z} (h : z ∈ U.region) (u : W) :
    (L.chart maps).matrix z u = L.L u := by
  change H.frame.back (L.point x y z) (fderiv ℝ (L.point x y) z (U.frame.vec z u)) = _
  rw [(L.deriv _).fderiv,U.vec h,H.back (maps h),ContinuousLinearMap.smul_apply,map_smul,
    smul_smul r (U.rate z),← f z h,inv_smul_smul₀ (H.positive _ (maps h)).ne']

include pos in
theorem calibrated : (L.chart maps).Calibrated g := by
  constructor
  · intro z h u
    change U.frame.causal g z u ↔ H.frame.causal g (L.point x y z) (fderiv ℝ (L.point x y) z u)
    rw [U.future g h,H.future g (maps h),(L.deriv _).fderiv,ContinuousLinearMap.smul_apply,
      ← L.preserves u]
    simp only [Future,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,
      abs_of_pos pos,smul_eq_mul,mul_le_mul_iff_right₀ pos]
  intro z h
  rw [Overlap.factor,L.matrix maps f h,L.iso,g.clock_unit]

include pos in
theorem carries : (L.chart maps).SameField g (components g e a U) (components g e a H) := by
  intro z h m n
  rw [L.matrix maps f h,L.matrix maps f h]
  change g.tensor (components g e a H (L.point x y z) _) _ = _
  simp only [components,f z h,LinearMap.smul_apply,map_smul,smul_eq_mul,L.wave]
  have nz := pos.ne'
  field_simp

end BeamMap

theorem local_description (left : Illuminated A p j) (right : Illuminated H p j)
    (nz : j ≠ 0) (r : Session c T) (s : Session q T) (same : SameStart c q) :
    ∃ m : NearMap g A H x y v w, m.carries e a := by
  obtain ⟨L⟩ := compatible r s same.1
  have h : L.point x y x ∈ H.region := by rw [L.at_origin]; exact s.start
  obtain ⟨U,z,i,maps⟩ := inside_ball r.start h (L.deriv _).continuousAt
  have first := A.positive _ r.start
  have second := H.positive _ s.start
  have pos : 0 < multiplier A H x y := div_pos second first
  have t := (z.inherit_test left).evolves (U.gradient p) nz
  have d := L.carried pos (right.evolves (H.gradient p) nz) maps
  have start : state U (U.grad e a b) x =
      (lower (multiplier A H x y) ∘ state H (H.grad e a b) ∘ L.point x y) x := by
    simp only [Function.comp_apply,L.at_origin,state,Ruler.grad,z.rate]
    exact paired_state r.start s.start same.2
  have m := determined U.opened U.connected (smooth_flow g (1,e) j) t d i start
  have f (a) (h : a ∈ U.region) :
      H.rate (L.point x y a) = multiplier A H x y * U.rate a := by
    have n := congrArg Prod.fst (m h)
    simp only [state,Function.comp_apply,lower_apply] at n
    rw [n,mul_inv_cancel_left₀ pos.ne']
  refine ⟨⟨U,z,i,L.chart maps,L.calibrated maps pos f,L.at_origin,?_⟩,L.carries maps pos f⟩
  rw [L.matrix maps f i,L.sends]

end
end Radar.Radiation
