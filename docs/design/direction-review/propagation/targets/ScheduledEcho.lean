import RepresentingEvents
import FewestPulses

/-! The operational timing obstruction and its converse warning.
Within one and the same medium a chosen schedule can realize the
full curved exchange at all scales in the limiting sense. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
open Radar Radar.Gradiometer
namespace Medium
variable {g : Radar.Metric V} {e b l : V} {p : g.Basis3 e b l}
  {A : Ruler (ℝ × V)} {x y : ℝ × V} {C R : Clock A.frame p} {r s t u : ℝ}
  {M : Medium L P} {a : G →+ V} {N : ℕ → ℕ}

namespace Representation
variable (U : Representation M a N)

theorem echo_iff (cv : Convex ℝ A.region) :
    M.Reply N (U.row C) (U.row R) s t ↔ Echo C R s t := by
  constructor
  · rintro ⟨i,r,m,k⟩
    have v := (U.first_iff (C := R) cv (C.inside _ i)).mp m
    exact ⟨i,r,v,(U.first_iff (C := C) cv (R.inside _ v.1)).mp k⟩
  · rintro ⟨i,r,m,k⟩
    exact ⟨i,r,(U.first_iff (C := R) cv (C.inside _ i)).mpr m,
      (U.first_iff (C := C) cv (R.inside _ m.1)).mpr k⟩

def Recorded (C R : Stations G) (s r j : ℝ) :=
  s ∈ C.window ∧ M.Earliest N (C.visit s) R r ∧ M.Earliest N (R.visit r) C j

theorem recorded_iff (cv : Convex ℝ A.region) :
    Recorded (M := M) (N := N) (U.row C) (U.row R) s r t ↔
      s ∈ C.duration ∧ First (C.pos s) R r ∧ First (R.pos r) C t := by
  constructor
  · rintro ⟨i,m,k⟩
    have v := (U.first_iff (C := R) cv (C.inside _ i)).mp m
    exact ⟨i,v,(U.first_iff (C := C) cv (R.inside _ v.1)).mp k⟩
  · rintro ⟨i,m,k⟩
    exact ⟨i,(U.first_iff (C := R) cv (C.inside _ i)).mpr m,
      (U.first_iff (C := C) cv (R.inside _ m.1)).mpr k⟩

theorem Recorded.reply {C R : Stations G} (h : Recorded (M := M) (N := N) C R s r t) :
    M.Reply N C R s t := ⟨h.1,r,h.2⟩

variable (p) {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1)
include h

theorem programmed :
    let L := U.row (A := Ruler.curved p) (falling p 0)
    let B := U.row (A := Ruler.curved p) (falling p (mirror d))
    M.Waits N L ∧ M.Waits N B ∧
    Recorded (M := M) (N := N) L B (-arrival d) (-d) 0 ∧
    Recorded (M := M) (N := N) L B (-d) 0 d ∧
    Recorded (M := M) (N := N) L B 0 d (arrival d) := by
  obtain ⟨s,u,i,j,k,m⟩ := curved_record p h
  exact ⟨U.keeps _,U.keeps _,(U.recorded_iff (convex_region p)).mpr (prior_at p h),
    (U.recorded_iff (convex_region p)).mpr ⟨s,i,j⟩,
    (U.recorded_iff (convex_region p)).mpr ⟨u,k,m⟩⟩

omit h in
theorem incompatible (sync : M.clock.gauge.Reciprocal) (all : M.AllTargets a)
    (large : Tendsto N atTop atTop) {C R : Stations G} (d : ℝ) (i : d ∈ Ioo (0:ℝ) 1)
    (m : M.Reply N C R (-arrival d) 0) (n : M.Reply N C R (-d) d)
    (k : M.Reply N C R 0 (arrival d)) :
    ¬ (M.AffineRow a N C ∧ M.AffineRow a N R) := by
  rintro ⟨x,y⟩
  have lt := later_than_first i
  have z := i.1
  have r := Reply.no_peak sync all large x y m n k (by linarith) (by linarith)
  simp only [sub_neg_eq_add,sub_zero,zero_add,max_self,← two_mul] at r
  exact (sooner i).not_ge r

end Representation
end Medium
end
end Relay
