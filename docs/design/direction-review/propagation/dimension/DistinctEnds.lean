import BoundaryCuts

/-! Keeping null arrivals while disallowing a test event from
coinciding with its anchor gives the same finite cuts. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V} (g : Metric V)

def Distinct (x y : W) := Flat x y ∧ x ≠ y

omit [NormedSpace ℝ V] in
theorem stamp {x y : ℝ × V} (h : Flat x y) : x.1 ≤ y.1 :=
  sub_nonneg.mp ((norm_nonneg _).trans (show ‖y.2-x.2‖ ≤ y.1-x.1 from h))

omit [NormedSpace ℝ V] in
theorem strict_stamp {x y : ℝ × V} (h : Distinct x y) : x.1 < y.1 := by
  refine (stamp h.1).lt_of_ne fun e => h.2 (Prod.ext e ?_)
  have a : ‖y.2-x.2‖ ≤ y.1-x.1 := h.1
  rw [e,sub_self] at a
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp a)).symm

theorem disjoint (h : Splits Distinct p) {i j} (t : Flat (p i) (p j)) : i = j := by
  obtain ⟨y,r⟩ := (h {j}).1
  have a := (r j).mpr rfl
  have e := (stamp t).trans_lt (strict_stamp a)
  exact (r i).mp ⟨trans t a.1,fun z => e.ne (congrArg Prod.fst z)⟩

theorem distinct_flat (h : Splits Distinct p) : Splits Flat p := by
  intro A
  by_cases f : A.Nonempty
  · obtain ⟨k,j⟩ := f
    obtain ⟨⟨y,r⟩,⟨z,s⟩⟩ := h A
    refine ⟨⟨y,fun i => ⟨fun b => (r _).mp ⟨b,?_⟩,fun b => ((r _).mpr b).1⟩⟩,
      ⟨z,fun i => ⟨fun b => (s _).mp ⟨b,?_⟩,fun b => ((s _).mpr b).1⟩⟩⟩
    · intro e
      have u := (r k).mpr j
      exact u.2 ((congrArg p (disjoint h (show Flat (p k) (p i) by rw [e]; exact u.1))).trans e)
    intro e
    have u := (s k).mpr j
    exact u.2 (e.trans (congrArg p (disjoint h (show Flat (p i) (p k) by rw [← e]; exact u.1))))
  obtain ⟨⟨y,r⟩,⟨z,s⟩⟩ := h univ
  exact ⟨⟨z,fun i => iff_of_false (fun t =>
    (strict_stamp ((s i).mpr trivial)).not_ge (stamp t)) (fun t => f ⟨i,t⟩)⟩,
    ⟨y,fun i => iff_of_false (fun t =>
    (strict_stamp ((r i).mpr trivial)).not_ge (stamp t)) (fun t => f ⟨i,t⟩)⟩⟩

theorem distinct_iff [Finite I] : Splits Distinct p ↔ Splits Flat p := by
  refine ⟨distinct_flat,fun h A => ?_⟩
  obtain ⟨y,z,r⟩ := from_flat h A
  have a (x y : W) (n : lead x y ≠ 0) : Distinct x y ↔ Early x y := by
    have e := ((flat_iff x y).trans (show 0 ≤ lead x y ↔ Early x y from
      ⟨fun b => b.lt_of_ne n.symm,le_of_lt⟩))
    exact ⟨fun d => e.mp d.1,fun t => ⟨e.mpr t,fun q => n (by simp [q,lead])⟩⟩
  exact ⟨⟨y,fun i => (a _ _ (r i).1.1).trans (r i).1.2⟩,
    ⟨z,fun i => (a _ _ (r i).2.1).trans (r i).2.2⟩⟩

end
end Radar.CausalCuts
