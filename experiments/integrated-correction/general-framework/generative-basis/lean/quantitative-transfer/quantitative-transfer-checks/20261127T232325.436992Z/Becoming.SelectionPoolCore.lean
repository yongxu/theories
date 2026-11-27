import Becoming.Selection

/-!
# Selection pool core: lifting a member's separation to the pool (`Becoming.SelectionPoolCore`)

AI-written (Explanatory Compression Wave 4 / ECW4, 28 November 2026). Pure `Init` + `Becoming`
core module (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`).

Houses `Becoming.Web.member_separates_all` factored out of `Becoming.SelectionPool` above
`Becoming.Selection`, so `Becoming.UnifiedDrawdown` can invoke member-to-pool separation without
pulling `Becoming.SelectionPool` or modifying `Becoming.Selection`'s receipt-bound bytes. No
ethical predicate, ranking or axiom occurs.
-/

namespace Becoming

variable {F C : Type}

namespace Web

variable {W : Web F C} {obs : F → C → Prop} {group : F → Prop} {g : F}
  {l l' : Nat → C → Nat} {t : Nat}

/-- **A member's separation is the pool's.** Where a member couples two histories apart up to `t`,
its equivalence-block, a selection through its own coupling, is a selection through the pooled
coupling that holds at the first and fails at the second. -/
theorem member_separates_all (member : group g) (differ : ¬ W.AlikeThroughUpTo obs g l l' t) :
    ∃ select, W.SelectsThrough obs g t select ∧ W.SelectsThroughAll obs group t select ∧
      select l ∧ ¬ select l' :=
  ⟨W.ClassThrough obs g l t, class_selects, SelectsThrough.all member class_selects,
   fun s _ => AlikeThrough.refl s, differ⟩

end Web

end Becoming
