import WhenToUseIt
import WhenKLeaves

/-! The first distance at which a *fresh* birth can be read.
Use the pre-existing incident observation from WhenKLeaves,
applied to the actual live birth records only. No communication
protocol or permission to wait for replies is implied. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {f g : Call H} {m : State H} {n : Nat}

def reach (s : Scene H) (f : Call H) : Nat → State H
  | 0 => pair f
  | n+1 => names (Ties.heard (asScene (net s)) f n)

def atRange (s : Scene H) (f : Call H) (n : Nat) :=
  view (asScene (net s)) (reach s f n)

theorem atRange_eq (s : Scene H) (f : Call H) (n : Nat) :
    atRange s f n = Ties.heard (asScene (net s)) f n := by
  cases n <;> rfl

theorem reach_more (s : Scene H) (f : Call H) (n : Nat) :
    reach s f (n+1) = names (atRange s f n) := by rw [reach,atRange_eq]

theorem still_in_view (a : m ⊆ s.here) : m ⊆ near s m := by
  intro x b
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_inter.mpr ⟨b,a b⟩))))

theorem inside_reach (a : Made s) (h : enabled s.here f.1 f.2) (n : Nat) :
    reach s f n ⊆ s.here := by
  cases n with
  | zero =>
    intro x b
    rcases mem_insert.mp b with rfl|v
    · exact h.1
    · obtain rfl := mem_singleton.mp v;exact h.2.1
  | succ n => rw [reach_more];exact inside a.plain _

theorem reach_grows (a : Made s) (h : enabled s.here f.1 f.2) (n : Nat) :
    reach s f n ⊆ reach s f (n+1) := by
  rw [reach_more]
  exact still_in_view (s := asScene (net s)) (inside_reach a h _)

def among (g : Call H) (m : State H) := g.1 ∈ m ∨ g.2 ∈ m

omit [Group H] [DecidableEq H] in
theorem among_more {r : State H} (u : m ⊆ r) (v : among g m) : among g r :=
  v.imp (fun t => u t) (fun t => u t)

theorem around (a : among g m) :
    child g ∈ near (asScene (net (born s g))) m := by
  refine mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨g,?_,mem_insert_self ..⟩))))
  exact mem_filter.mpr ⟨mem_insert_self g s.parents,a.imp_right Or.inl⟩

theorem too_far (a : ¬among g m) (b : child g ∉ m) :
    view (asScene (net (born s g))) m = view (asScene (net s)) m := by
  have y := not_or.mp (show ¬(g.1 ∈ m ∨ g.2 ∈ m) from a)
  rw [scene_eq]
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · ext x
    simp only [view,asScene,net,bare,born,mem_inter,mem_insert]
    grind
  · ext x
    simp only [view,asScene,net,bare,born,mem_filter,mem_insert]
    grind

theorem same_below (a : Made s) (h : enabled s.here f.1 f.2) (v : child g ∉ s.here)
    (y : ¬ among g (reach s f n)) :
    reach (born s g) f n = reach s f n ∧ atRange (born s g) f n = atRange s f n := by
  have t : reach (born s g) f n = reach s f n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have u : ¬ among g (reach s f n) := fun b => y (among_more (reach_grows a h n) b)
      rw [reach_more,reach_more,atRange,atRange,ih u,too_far u (fun m => v (inside_reach a h n m))]
  refine ⟨t,?_⟩
  rw [atRange,atRange,t];exact too_far y (fun m => v (inside_reach a h _ m))

theorem first_seen (a : Made s) (h : enabled s.here f.1 f.2)
    (u : enabled s.here g.1 g.2) (v : child g ∉ s.here) (n : Nat) :
    child g ∈ reach (act s g) f (n+1) ↔ among g (reach s f n) := by
  have b : Made (born s g) := by
    have m := a.after g; rw [act,if_pos u,if_neg v] at m;exact m
  have r : enabled (born s g).here f.1 f.2 :=
    ⟨mem_insert_of_mem h.1,mem_insert_of_mem h.2.1,h.2.2⟩
  rw [act,if_pos u,if_neg v]
  induction n with
  | zero =>
    rw [reach_more]
    constructor
    · intro t
      by_contra m
      rw [(same_below a h v m).2,← reach_more] at t
      exact v (inside_reach a h 1 t)
    · exact fun t => around (s := s) t
  | succ n ih =>
    by_cases t : among g (reach s f n)
    · exact iff_of_true (reach_grows b r _ (ih.mpr t)) (among_more (reach_grows a h n) t)
    · have d := (same_below a h v t).2
      have z : reach (born s g) f (n+1) = reach s f (n+1) := by rw [reach_more,reach_more,d]
      constructor
      · intro x
        by_contra m
        rw [reach_more,(same_below a h v m).2,← reach_more] at x
        exact v (inside_reach a h _ x)
      · intro x
        rw [reach_more,atRange,z]
        exact around x

end Composite.Ties.Return.Interval
