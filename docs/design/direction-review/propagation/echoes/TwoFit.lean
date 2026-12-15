import GlidingClock
import EchoOrder

/-! Any two ordered positive round trips on the central display can
be realized by an inertial pair, even on a single spatial line. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {s u j k : ℝ}

def reflection (e : V) (s j : ℝ) : W := ((s+j)/2,((j-s)/2) • e)

theorem place_inside (i : s ∈ spanTime) (h : j ∈ spanTime) (l : s < j) :
    reflection e s j ∈ (curved p).region := by
  have z := i.1
  have y := h.2
  apply in_ball p _ (show (s+j)/2 ∈ spanTime by constructor <;> linarith)
  rw [norm_smul,size p,Real.norm_eq_abs,abs_of_pos (half_pos (sub_pos.mpr l)),mul_one]
  linarith

include p in
theorem two_event_chord (m : s < u) (n : j < k) :
    let z := reflection e u k - reflection e s j
    Future z ∧ g.tensor z z = (u-s)*(k-j) := by
  let z := reflection e u k - reflection e s j
  have eq : g.tensor z z = (u-s)*(k-j) := by
    simp only [z,reflection,Metric.tensor_apply,Prod.mk_sub_mk,← sub_smul,map_smul,
      LinearMap.smul_apply,smul_eq_mul,p.ee]
    ring
  refine ⟨(g.future_iff z).mpr ⟨?_,?_⟩,eq⟩
  · change 0 ≤ (u+k)/2-(s+j)/2
    linarith
  · change 0 ≤ g.tensor z z
    rw [eq]
    exact mul_nonneg (sub_nonneg.mpr m.le) (sub_nonneg.mpr n.le)

theorem reflection_echo (i : s ∈ spanTime) (h : j ∈ spanTime) (l : s < j)
    {R : Clock (curved p).flat.frame p} (time : t ∈ R.duration)
    (x : R.pos t = reflection e s j) : Echo (waiting p) R s j := by
  have pos := half_pos (sub_pos.mpr l)
  have cv : Convex ℝ (curved p).flat.region := convex_region p
  refine ⟨i,t,first cv ((waiting p).inside _ i) R time p.ee pos ?_,
    first cv (R.inside _ time) (waiting p) h (opposite g p.ee) pos ?_⟩
  · rw [x]
    simp [waiting,inertial,reflection,Prod.mk_sub_mk]
    ring
  · rw [x]
    simp [waiting,inertial,reflection,Prod.mk_sub_mk]
    ring

theorem two_fit (i : s ∈ spanTime) (h : j ∈ spanTime)
    (w : u ∈ spanTime) (l : k ∈ spanTime) (x : s < j) (y : u < k) (m : s < u) (n : j < k) :
    ∃ R : Clock (curved p).flat.frame p, R.Free ∧
      Echo (waiting p) R s j ∧ Echo (waiting p) R u k := by
  let t := √((u-s)*(k-j))
  have z := mul_pos (sub_pos.mpr m) (sub_pos.mpr n)
  have pos : 0 < t := Real.sqrt_pos.mpr z
  have a := place_inside p i h x
  have b := place_inside p w l y
  obtain ⟨d,f⟩ := two_event_chord p m n
  have len := f.trans (Real.sq_sqrt z.le).symm
  let R := glide p (convex_region p) a b pos d len
  obtain ⟨zero,last⟩ := endpoints p (convex_region p) a b pos d len
  exact ⟨R,glide_free p (convex_region p) a b pos d len,
    reflection_echo p i h x (left_mem_Icc.mpr pos.le) zero,
    reflection_echo p w l y (right_mem_Icc.mpr pos.le) last⟩

end
end Radar.Gradiometer
