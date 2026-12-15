import NoDepthHelps

/-! A lost producer cannot always be restored blindly. In this
instance a certificate comes from a different invariant: every
outside operation fixes point 0, hence so does every composition. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {f g : Call H} {n : Nat} {l : Script H}

theorem never_returned (a : Made s) (h : enabled s.here f.1 f.2)
    (v : child g ∉ s.here) (invariant : H → Prop)
    (old : ∀ y ∈ outside s f n, invariant y)
    (closed : ∀ x y, invariant x → invariant y → invariant (x*y))
    (separate : ¬invariant (child g)) (d : Unnoticed f n s l) :
    child g ∉ (sceneAfter s l).here := by
  intro m
  have k := d.derivable a h (fun t => v (inside_reach a h n t)) m
  exact separate (k invariant old (fun _ _ b c _ _ => closed _ _ b c))

theorem old_cut (a : Made s) (b : g ∈ (view s {g.1}).cuts) (u : g.1*g.2 ≠ g.2*g.1)
    (v : child g ∉ s.here) :
    enabled s.here g.1 g.2 ∧ Visible (asScene (net s)) g ∧
    g ∈ (act s g).parents ∧ child g ∈ (act s g).here ∧
    g ∉ (act s g).cuts ∧ change (net s) g = net (act s g) := by
  have k := a.1.2.1 _ (mem_filter.mp b).1
  have e : enabled s.here g.1 g.2 := ⟨k.1,k.2,u⟩
  have x : Visible (asScene (net s)) g := fun _ t => (v t).elim
  refine ⟨e,x,?_,?_,?_,a.same_change x⟩ <;>
    simp only [act,if_pos e,if_neg v,born,mem_insert_self,notMem_erase,not_false_eq_true]

end Composite.Ties.Return.Interval

namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval
variable {n : Nat} {l : Script G}

theorem separated_made : Made separated := actual_break.1.2.2 ▸ losing_made.after extra

theorem own_witness_still_missing (u : Unnoticed ask n separated l) :
    A ∉ (sceneAfter separated l).here := by
  have t : child extra = A := rfl
  rw [← t]
  apply never_returned separated_made at_the_break.2.2.2.2.1 (by decide)
    (fun z => z 0 = 0) _ _ (by decide) u
  · rw [outside_after];decide
  · intro x y a b
    change x (y 0) = 0
    rw [b,a]

theorem may_reconnect (u : Unnoticed ask n separated l)
    (d : extra ∈ (view (sceneAfter separated l) {X}).cuts) :
    let s := sceneAfter separated l
    enabled s.here X U ∧ Visible (asScene (net s)) extra ∧
    extra ∈ (act s extra).parents ∧ A ∈ (act s extra).here ∧
    extra ∉ (act s extra).cuts ∧ change (net s) extra = net (act s extra) :=
  old_cut (g := extra) (separated_made.path _) d (by decide) (own_witness_still_missing u)

end Composite.Ties.Return.Gap
