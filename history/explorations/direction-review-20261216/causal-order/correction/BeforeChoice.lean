import Aftercare
import ResponseTiming

/-!
# BeforeChoice: Separation of Admissible Readings Before an Exclusive Commitment

Under `aftercare` with `Exclusive H act` and a unique `good` action at each state, any rule
that is `Robust` under pointwise-total uncertain readings `R` must separate the admissible
readings of any offered `act` event `d` across states where `good · d` changes (without
assuming exogenous steps, waiting, or direct visibility of `good`):
- `Robust.before_choice`: if `d` is offered at `x` and `y` with unspent `repair`, and
  `¬(good x d ↔ good y d)`, then `NoCommon R x y d`.
- `Robust.no_lagged_change`: under one-step lagged observation `lagged I C`, any single step
  `D.step x y` preserving the offer of `d` and unspent `repair` cannot change `good · d`,
  because `lagged I C y d` still admits the prior reading `observation I C x d`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S} {H : Presentation D E}
  {act repair : E → Prop} {good fixed : S → E → Prop}

/-- Under `aftercare` with `Exclusive H act` and unique `good` action, a `Robust` rule under
pointwise-total readings `R` cannot tolerate a shared reading of an offered `act` event `d`
across two `repair`-unspent states where `good · d` differs. -/
theorem Robust.before_choice {R : S → E → O → Prop} {rule : O → Prop}
    (run : Robust H (aftercare H act repair good fixed) R rule)
    (total : ∀ x d, ∃ o, R x d o) (ex : Exclusive H act)
    (unique : ∀ z d e, good z d → good z e → d = e)
    {x y : S} {d : E} (ox : Offer H act x d) (oy : Offer H act y d)
    (nx : Unspent H repair x) (ny : Unspent H repair y)
    (change : ¬(good x d ↔ good y d)) : NoCommon R x y d := by
  intro o hRx hRy
  have hchoice : ∀ z e, ∃ w, R z e w ∧ ((z = x ∨ z = y) → e = d → w = o) := by
    intro z e
    by_cases h : (z = x ∨ z = y) ∧ e = d
    · rcases h with ⟨hz | hz, rfl⟩
      · subst hz
        exact ⟨o, hRx, fun _ _ => rfl⟩
      · subst hz
        exact ⟨o, hRy, fun _ _ => rfl⟩
    · rcases total z e with ⟨w, hRw⟩
      exact ⟨w, hRw, fun hz he => False.elim (h ⟨hz, he⟩)⟩
  let p : S → E → O := fun z e => Classical.choose (hchoice z e)
  have hp : Samples R p := fun z e => (Classical.choose_spec (hchoice z e)).1
  have hpx : p x d = o := (Classical.choose_spec (hchoice x d)).2 (Or.inl rfl) rfl
  have hpy : p y d = o := (Classical.choose_spec (hchoice y d)).2 (Or.inr rfl) rfl
  have hfree : ∀ z e, ¬(act e ∨ repair e) →
      decideOn (aftercare H act repair good fixed) rule p z e :=
    fun _ _ h => Or.inl h
  have hgx : decideOn (aftercare H act repair good fixed) rule p x d ↔ good x d :=
    aftercare_at_offer (run p hp) hfree ex unique ox nx
  have hgy : decideOn (aftercare H act repair good fixed) rule p y d ↔ good y d :=
    aftercare_at_offer (run p hp) hfree ex unique oy ny
  rw [decideOn, hpx] at hgx
  rw [decideOn, hpy] at hgy
  exact change (hgx.symm.trans hgy)

/-- Under one-step lagged observation `lagged I C`, a `Robust` rule for `aftercare` (with
`Exclusive H act` and unique `good` action) cannot survive a single step `D.step x y` that
flips `good · d` while `d` remains offered and `repair` remains unspent, since `lagged I C y d`
still admits `observation I C x d`. Does not assume `step` is exogenous, waiting, or direct
access to `good`. -/
theorem Robust.no_lagged_change {I : Feed H} {C : E → E → Prop}
    {rule : Report.{u} × (Report.{u} → Prop) → Prop}
    (run : Robust H (aftercare H act repair good fixed) (lagged I C) rule)
    (ex : Exclusive H act) (unique : ∀ z d e, good z d → good z e → d = e)
    {x y : S} {d : E} (step : D.step x y)
    (ox : Offer H act x d) (oy : Offer H act y d)
    (nx : Unspent H repair x) (ny : Unspent H repair y) : good x d ↔ good y d :=
  Classical.byContradiction fun hchange =>
    run.before_choice (lagged_total I C) ex unique ox oy nx ny hchange
      (observation I C x d) (Or.inl rfl) (Or.inr ⟨x, step, ox.2, rfl⟩)

end Intrinsic.Repair
