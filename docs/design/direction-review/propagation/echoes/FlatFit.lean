import GlidingClock
import NoFlatReply

/-! The inequality is sharp even with an inertial center at rest.
Vary the angle at which the next pulse meets the mirror. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d m : ℝ} (i : d ∈ Ioo (0:ℝ) 1) (j : 0 < m) (small : t < 2)
  (ok : m^2 ≤ d * (t-d))

include i j ok in
theorem later : d < t := by
  by_contra! le
  have h := mul_nonpos_of_nonneg_of_nonpos i.1.le (sub_nonpos.mpr le)
  linarith [sq_pos_of_pos j]

include p in
theorem axis {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) :
    ∃ n, g.dot n n = 1 ∧ g.dot e n = s := by
  let b := √(1-s^2)
  have eq : b^2 = 1-s^2 := Real.sq_sqrt (by nlinarith [h.1,h.2])
  refine ⟨s • e + b • a,?_,?_⟩
  · simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      p.ee,p.aa,p.ea,g.sym a e]
    nlinarith
  · simp [p.ee,p.ea]

include i j ok p in
theorem place :
    ∃ n, g.dot n n = 1 ∧
      let z : W := (t/2,(t/2) • n) - (0,d • e)
      Future z ∧ g.tensor z z = m^2 := by
  have dt := later i j ok
  have pd := i.1
  have pt := pd.trans dt
  have c : (m^2+d^2)/(t*d) ∈ Icc (0:ℝ) 1 := by
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  obtain ⟨n,u,v⟩ := axis p c
  let z : W := (t/2,(t/2) • n) - (0,d • e)
  have len : g.tensor z z = m^2 := by
    simp only [z,Metric.tensor_apply,map_sub,map_smul,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,u,p.ee,g.sym n e,v]
    field_simp
    ring
  refine ⟨n,u,(g.future_iff z).mpr ⟨?_,?_⟩,len⟩
  · change 0 ≤ t/2 - 0
    linarith
  · change 0 ≤ g.tensor z z
    rw [len]
    positivity

include i j small ok in
theorem construct_flat :
    ∃ R : Clock (curved p).flat.frame p, R.Free ∧ Tape (waiting p) R d m t := by
  have pd := i.1
  have pt := pd.trans (later i j ok)
  have ht : 0 < t/2 := half_pos pt
  obtain ⟨n,u,v,w⟩ := place p i j ok
  let x : W := (0,d • e)
  let y : W := (t/2,(t/2) • n)
  have z : (0:ℝ) ∈ spanTime := by constructor <;> norm_num
  have s : t/2 ∈ spanTime := by constructor <;> linarith
  have hx : x ∈ (curved p).region := in_ball p (target_norm p i) z
  have hy : y ∈ (curved p).region := by
    apply in_ball p _ s
    have vn : ‖n‖ = 1 := by rw [g.square] at u; nlinarith [norm_nonneg n]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,vn,mul_one]
    linarith
  let R := glide p (convex_region p) hx hy j v w
  let C := waiting p
  have ex : R.pos 0 = x := (endpoints p (convex_region p) hx hy j v w).1
  have ey : R.pos m = y := (endpoints p (convex_region p) hx hy j v w).2
  have beg : -d ∈ spanTime := by constructor <;> linarith [i.2]
  have mid : d ∈ spanTime := by constructor <;> linarith [i.2]
  have done' : t ∈ spanTime := by constructor <;> linarith
  have a : 0 ∈ R.duration := left_mem_Icc.mpr j.le
  have b : m ∈ R.duration := right_mem_Icc.mpr j.le
  have cv : Convex ℝ (curved p).flat.region := convex_region p
  refine ⟨R,glide_free p (convex_region p) hx hy j v w,beg,z,first cv (C.inside _ beg) R a p.ee pd ?_,
    first cv (R.inside _ a) C mid (opposite g p.ee) pd ?_,
    first cv (C.inside _ z) R b u ht ?_,
    first cv (R.inside _ b) C done' (opposite g u) ht ?_⟩
  · rw [ex]
    simp [x,C,waiting,inertial,Prod.mk_sub_mk]
  · rw [ex]
    simp [x,C,waiting,inertial,Prod.mk_sub_mk]
  · rw [ey]
    simp [y,C,waiting,inertial]
  · rw [ey]
    simp [y,C,waiting,inertial,Prod.mk_sub_mk,show t-t/2 = t/2 by ring]

include i j small in
theorem flat_iff :
    (∃ C R : Clock (curved p).flat.frame p, C.Free ∧ R.Free ∧ Tape C R d m t) ↔ m^2 ≤ d*(t-d) := by
  constructor
  · rintro ⟨C,R,f,_,h⟩
    exact h.flat_bound f i.1 j
  · intro s
    obtain ⟨R,h⟩ := construct_flat p i j small s
    exact ⟨waiting p,R,inertial_free p _ _,h⟩

end
end Radar.Gradiometer
