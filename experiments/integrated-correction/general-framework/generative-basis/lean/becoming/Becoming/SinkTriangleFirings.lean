import Becoming.OneEndWhateverOrder
import Becoming.PlaceTransitionNets

/-!
# The sink triangle: one end whatever the firing order

An instance of `Becoming.OneEndWhateverOrder` on a place/transition net. In the undirected
triangle with one sink, both legal firings commute whenever both are enabled, and each
firing loses one chip to the sink. The endpoint law therefore applies at every marking,
including the (2,2) example in the question raised by the dynamics crosswalk
(§ Self-organized criticality) and chapter 08 §8.
-/

namespace Becoming
namespace OneEndWhateverOrder

/-- In the undirected triangle with one sink, a live vertex sends one chip to its
neighbour and one to the sink. Only the two live counts need to be stored. -/
def triangleNet : Net Bool Bool :=
  ⟨fun vertex place => if vertex = place then 2 else 0,
   fun vertex place => if vertex = place then 0 else 1⟩

/-- All legal singleton firings. The two inequalities are the enabling test at
the two live places of the net; the sink never fires. -/
def triangleFirings (q : Nat × Nat) : List (Nat × Nat) :=
  let chips : Bool → Nat := fun p => if p then q.2 else q.1
  [false, true].filterMap fun f =>
    if triangleNet.consumes [f] false ≤ q.1 ∧ triangleNet.consumes [f] true ≤ q.2 then
      some (triangleNet.fire [f] chips false, triangleNet.fire [f] chips true)
    else none

/-- The four reachable markings from (2,2), computed on this sink triangle.
Chapter 08 §8 credits Björner, Lovász and Shor (1991) for the wider chip-firing question. -/
theorem triangle_firings_from_two_two :
    triangleFirings (2, 2) = [(0, 3), (3, 0)] ∧
    triangleFirings (0, 3) = [(1, 1)] ∧ triangleFirings (3, 0) = [(1, 1)] ∧
    triangleFirings (1, 1) = [] := by decide

abbrev TriangleStep (x y : Nat × Nat) := y ∈ triangleFirings x

private def guardedCons {α : Type} (p : Prop) [Decidable p] (a : α) (xs : List α) :=
  match (if p then some a else none) with
  | none => xs
  | some b => b :: xs

private theorem mem_guardedCons {α : Type} {p : Prop} [Decidable p] {a z : α} {xs : List α} :
    z ∈ guardedCons p a xs ↔ (p ∧ z = a) ∨ z ∈ xs := by
  unfold guardedCons
  by_cases h : p
  · rw [if_pos h]
    exact ListTests.mem_cons_iff.trans ⟨fun k => k.elim (fun e => .inl ⟨h,e⟩) .inr,
      fun k => k.elim (fun v => .inl v.2) .inr⟩
  · rw [if_neg h]
    exact ⟨Or.inr, fun k => k.elim (fun v => (h v.1).elim) id⟩

private theorem triangle_step_iff (l r : Nat) (q : Nat × Nat) :
    TriangleStep (l,r) q ↔ (2 ≤ l ∧ q = (l-2,r+1)) ∨ (2 ≤ r ∧ q = (l+1,r-2)) := by
  change q ∈ guardedCons (2 ≤ l ∧ 0 ≤ r) (l-2,r+1)
    (guardedCons (0 ≤ l ∧ 2 ≤ r) (l+1,r-2) []) ↔ _
  constructor
  · intro m
    rcases mem_guardedCons.mp m with ⟨h,e⟩ | rest
    · exact .inl ⟨h.1,e⟩
    · rcases mem_guardedCons.mp rest with ⟨h,e⟩ | nil
      · exact .inr ⟨h.2,e⟩
      · exact (ListTests.not_mem_nil nil).elim
  · rintro (⟨h,e⟩ | ⟨h,e⟩)
    · exact mem_guardedCons.mpr (.inl ⟨⟨h,Nat.zero_le _⟩,e⟩)
    · exact mem_guardedCons.mpr (.inr (mem_guardedCons.mpr (.inl ⟨⟨Nat.zero_le _,h⟩,e⟩)))

/-- Each legal firing sends exactly one live chip to the sink. -/
theorem triangle_firing_loses_one {x y} (step : TriangleStep x y) :
    y.1 + y.2 + 1 = x.1 + x.2 := by
  obtain ⟨l,r⟩ := x
  rcases (triangle_step_iff l r y).mp step with ⟨hl,rfl⟩ | ⟨hr,rfl⟩
  · obtain ⟨a,rfl⟩ := exists_add_of_le hl
    exact Nat.add_right_comm a r 2
  · obtain ⟨b,rfl⟩ := exists_add_of_le hr
    exact congrArg Nat.succ (Nat.succ_add l b)

/-- If both vertices can fire, firing the other one next gives (l−1,r−1) in either order. -/
theorem triangle_opposite_firings {l r : Nat} (hl : 2 ≤ l) (hr : 2 ≤ r) :
    TriangleStep (l-2,r+1) (l-1,r-1) ∧ TriangleStep (l+1,r-2) (l-1,r-1) := by
  obtain ⟨a,rfl⟩ := exists_add_of_le hl
  obtain ⟨b,rfl⟩ := exists_add_of_le hr
  exact ⟨(triangle_step_iff _ _ _).mpr (.inr ⟨Nat.le_trans hr (Nat.le_succ _),rfl⟩),
         (triangle_step_iff _ _ _).mpr (.inl ⟨Nat.le_trans hl (Nat.le_succ _),rfl⟩)⟩

/-- At every marking of the sink triangle, all one-firing forks rejoin. -/
theorem triangle_forks_join : LocallyJoinable TriangleStep := by
  intro x y z hy hz
  obtain ⟨l,r⟩ := x
  rcases (triangle_step_iff l r y).mp hy with ⟨hl,rfl⟩ | ⟨hr,rfl⟩
  · rcases (triangle_step_iff l r z).mp hz with ⟨_,rfl⟩ | ⟨hr,rfl⟩
    · exact ⟨_, .refl _, .refl _⟩
    · have d := triangle_opposite_firings hl hr
      exact ⟨_, .of_rel d.1, .of_rel d.2⟩
  · rcases (triangle_step_iff l r z).mp hz with ⟨hl,rfl⟩ | ⟨_,rfl⟩
    · have d := triangle_opposite_firings hl hr
      exact ⟨_, .of_rel d.2, .of_rel d.1⟩
    · exact ⟨_, .refl _, .refl _⟩

/-- Every initial marking of this triangle has a unique reachable stable marking. -/
theorem triangle_has_one_end (x : Nat × Nat) :
    ∃ z, WithinClosure TriangleStep x z ∧ Irreducible TriangleStep z ∧
      ∀ y, WithinClosure TriangleStep x y → Irreducible TriangleStep y → y = z := by
  letI : DecidableRel TriangleStep := fun a b => decideMem b (triangleFirings a)
  exact one_end_of_joinable_forks triangleFirings (fun step => step)
    (terminating_of_rank (fun q => q.1 + q.2) (fun step => Nat.le_of_eq (triangle_firing_loses_one step)))
    triangle_forks_join x

/-- From (2,2), the general endpoint law identifies (1,1) as the unique stable outcome. -/
theorem triangle_irreducible_end_iff (q : Nat × Nat) :
    WithinClosure TriangleStep (2,2) q ∧ Irreducible TriangleStep q ↔ q = (1,1) := by
  obtain ⟨_, _, _, unique⟩ := triangle_has_one_end (2,2)
  obtain ⟨first, left, _, last⟩ := triangle_firings_from_two_two
  have endpoint : WithinClosure TriangleStep (2,2) (1,1) ∧ Irreducible TriangleStep (1,1) := by
    have step₁ : (0,3) ∈ triangleFirings (2,2) := first.symm ▸ List.Mem.head _
    have step₂ : (1,1) ∈ triangleFirings (0,3) := left.symm ▸ List.Mem.head _
    exact ⟨(WithinClosure.of_rel (rel := TriangleStep) step₁).trans (.of_rel step₂),
      fun y => show ¬ y ∈ triangleFirings (1,1) from last.symm ▸ ListTests.not_mem_nil⟩
  exact ⟨fun ⟨path, stop⟩ => (unique q path stop).trans (unique _ endpoint.1 endpoint.2).symm,
    fun eq => eq.symm ▸ endpoint⟩

end OneEndWhateverOrder
end Becoming
