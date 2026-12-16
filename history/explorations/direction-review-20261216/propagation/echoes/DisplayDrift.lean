import FewestPulses

/-! An identical nonlinear drift on both displays reproduces even
the two extra remote gaps while preserving all reading orders.
Both worldlines are inertial in the flat patch. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1)

def drift (d s : ℝ) :=
  (arrival d / d - 1)*s + (2 - arrival d / d)*max (-d) (min d s)

include h

theorem drift_order : StrictMono (drift d) := by
  have pos : 0 < arrival d/d - 1 := sub_pos.mpr ((one_lt_div h.1).mpr (later_than_first h))
  have lt : 0 < 2-arrival d/d := sub_pos.mpr ((div_lt_iff₀ h.1).mpr (sooner h))
  intro x y le
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left le pos)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl le.le)) lt.le)

omit h in
theorem drift_center {s : ℝ} (i : s ∈ Icc (-d) d) : drift d s = s := by
  rw [drift,min_eq_right i.2,max_eq_right i.1]
  ring

theorem drift_end : drift d (-(2*d)) = -(arrival d) ∧ drift d (2*d) = arrival d := by
  have pos := h.1
  constructor
  · rw [drift,min_eq_right (by linarith),max_eq_left (by linarith)]
    field_simp
    ring
  · rw [drift,min_eq_left (by linarith),max_eq_right (by linarith)]
    field_simp
    ring

theorem flat_prior :
    First ((waiting p).pos (-(2*d))) (still p h) (-d) ∧
    First ((still p h).pos (-d)) (waiting p) 0 ∧ -(2*d) ∈ (waiting p).duration := by
  have i : -(2*d) ∈ spanTime := by constructor <;> linarith [h.1,h.2]
  have j : -d ∈ spanTime := by constructor <;> linarith [h.1,h.2]
  have k : (0:ℝ) ∈ spanTime := by constructor <;> norm_num
  have cv : Convex ℝ (curved p).flat.region := convex_region p
  refine ⟨first cv ((waiting p).inside _ i) (still p h) j p.ee h.1 ?_,
    first cv ((still p h).inside _ j) (waiting p) k (opposite g p.ee) h.1 ?_,i⟩
  all_goals simp [waiting,still,inertial,Prod.mk_sub_mk,two_mul]

/-- All nine readings on the two clocks at the three exchanges.
No comparison of the two clocks' offsets is required. -/
def Records {F : LocalFrame (ℝ × V) (ℝ × V)} (C R : Clock F p)
    (P : ℝ → ℝ) (d : ℝ) :=
  ∃ s t, s ∈ C.duration ∧
    First (C.pos s) R (-d) ∧ First (R.pos (-d)) C 0 ∧ Log C R d t ∧
    P s = -arrival d ∧ P t = arrival d ∧ P (-d) = -d ∧ P 0 = 0 ∧ P d = d

theorem same_displays :
    ((waiting p).Free ∧ (still p h).Free ∧ StrictMono (drift d) ∧
      Records p (waiting p) (still p h) (drift d) d) ∧
    Records p (falling p 0) (falling p (mirror d)) id d := by
  obtain ⟨i,j,k⟩ := flat_prior p h
  have z := h.1
  refine ⟨⟨inertial_free p _ _,inertial_free p _ _,drift_order h,?_⟩,?_⟩
  · exact ⟨-(2*d),2*d,k,i,j,flat_record p h,(drift_end h).1,(drift_end h).2,
      drift_center ⟨le_rfl,by linarith⟩,drift_center ⟨by linarith,z.le⟩,
      drift_center ⟨by linarith,le_rfl⟩⟩
  · obtain ⟨a,b,c⟩ := prior_at p h
    exact ⟨-arrival d,arrival d,a,b,c,curved_record p h,rfl,rfl,rfl,rfl,rfl⟩

end
end Radar.Gradiometer
