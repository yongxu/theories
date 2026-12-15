import NearMap
import FutureUnit
import RadiationBalance

/-! Conversely, any calibrated local identification of the
geometry suffices. No agreement of field components has to be
assumed for this direction. The Ricci tensor already fixes the
stress of these nonzero solutions. -/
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

variable {U : Ruler (ℝ × V)} {C : Overlap U.frame H.frame}

theorem from_geometry (t : Illuminated A p j) (nz : j ≠ 0) (h : x ∈ A.region) :
    A.frame.ricci p x = (2*j) • light A g (1,e) (0,a) x := by
  haveI := p.finite
  rw [t.curvature nz h,light_value (beam_axes p.ee p.ea p.aa),smul_smul,mul_assoc]

theorem identical (left : Illuminated U p j) (right : Illuminated H p j)
    (nz : j ≠ 0) (d : C.Calibrated g) {z : ℝ × V} (h : z ∈ U.region) (u : W) :
    light H g (1,e) (0,a) (C.atPoint z) (C.matrix z u) (C.matrix z u) =
      light U g (1,e) (0,a) z u u := by
  have t := d.ricci p p h u u
  rw [from_geometry right nz (C.inside _ h),from_geometry left nz h] at t
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero nz) t

theorem observer_same (left : Illuminated U p j) (right : Illuminated H p j)
    (gravity : 0 < j) (d : C.Calibrated g) (h : x ∈ U.region)
    (time : g.tensor v v = 1) (future : 0 < v.1) :
    g.tensor (1,e) v * U.rate x^2 =
      g.tensor (1,e) (C.matrix x v) * H.rate (C.atPoint x)^2 ∧
    mark U e a b x = mark H e a b (C.atPoint x) := by
  obtain ⟨a⟩ := U.frame.free_fall p h v
  let b := d.mapped p a h
  have point := C.inside _ h
  obtain ⟨t,m,n,l⟩ := ((short h a).and ((short point b).and self_mem_nhdsWithin)).exists
  have unit : g.tensor (C.matrix x v) (C.matrix x v) = 1 := (d.iso h v v).trans time
  have pos : 0 < (C.matrix x v).1 := by
    have f := (d.future.test h v).mp (timelike_future time future)
    rw [Metric.tensor_apply,g.square] at unit
    unfold Future at f
    nlinarith [norm_nonneg (C.matrix x v).2]
  have matchAt (z) (i : z ∈ Icc 0 t) : Match a b z :=
    (identical left right gravity.ne' d (m z i).1 (a.vel z)).symm
  exact (endpoints left right gravity ⟨time,future,l,m⟩ ⟨unit,pos,l,n⟩).mp
    ⟨matchAt 0 (left_mem_Icc.mpr (le_of_lt l)),matchAt t (right_mem_Icc.mpr (le_of_lt l))⟩

theorem near_same (left : Illuminated A p j) (right : Illuminated H p j)
    (gravity : 0 < j) (r : Session c T) (m : NearMap g A H x y v w) :
    SameStart c q := by
  have h := observer_same (m.part.inherit_test left) right gravity m.calibrated m.launch
    r.time r.future
  rw [m.velocity,m.atPoint,mark,mark,Ruler.grad,Ruler.grad,m.part.rate] at h
  exact h

end
end Radar.Radiation
