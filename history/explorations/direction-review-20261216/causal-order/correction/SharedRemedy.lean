import ServedWindow
import FirstResponse

/-!
# SharedRemedy: Causal Input Necessity Without Reserve Supply or Success Assumptions

Removes all supply (`readyR`, `readyK`) and causal-structure (`Reserve`) assumptions: from
reactive `aftercare` service with a sole repair event `r` and mutually exclusive commitments `act`
alone, any reachable unsettled state forces `r` to be available and admitted (`Reacts.must_repair`),
so any reachable state where `r` has already occurred must be `Settled` (`Reacts.exhausted`).
Consequently, at any reachable state where a committed action `d` is currently bad, remains bad
across `r`, and downstream access `access H k` is shut, `r` must be an immediate causal input to
`k` and actually reopen `Available H k` (`Reacts.reopen`). Also provides `access_blocked` and
`available_before` for reasoning about causal prerequisites and prior availability.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System Receipt

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- At any reachable unsettled state under `aftercare` with sole repair `r` and exclusive `act`,
the controller must find `r` available and admit it. -/
theorem Reacts.must_repair {act : E → Prop} {r : E} {good fixed gate : S → E → Prop}
    (run : Reacts H (aftercare H act (fun e => e = r) good fixed) gate)
    (ex : Exclusive H act) {x : S} (reach : (gated H gate).Reach D.root x)
    (fail : ¬Settled H act good fixed x) :
    Available H r x ∧ gate x r := by
  rcases run.move reach (Or.inr fail) with ⟨e, y, hadd, hno, hge⟩
  have hor : act e ∨ e = r := Classical.byContradiction hno
  rcases hor with he | rfl
  · exact False.elim (fail fun d hd hxd => False.elim (Offer.empty ex ⟨he, y, hadd⟩ d hxd hd))
  · exact ⟨⟨y, hadd⟩, hge⟩

/-- Once the sole repair `r` has already occurred at a reachable state, `Settled` must hold. -/
theorem Reacts.exhausted {act : E → Prop} {r : E} {good fixed gate : S → E → Prop}
    (run : Reacts H (aftercare H act (fun e => e = r) good fixed) gate)
    (ex : Exclusive H act) {x : S} (reach : (gated H gate).Reach D.root x)
    (spent : H.seen x r) : Settled H act good fixed x := by
  apply Classical.byContradiction
  intro fail
  rcases (run.must_repair ex reach fail).1 with ⟨_, hadd⟩
  exact hadd.2.1 spent

/-- At a reachable state where a committed `act` event `d` is currently bad, remains bad across
`r`, and downstream access to `k` is closed, any reactive `aftercare` controller with sole repair
`r` must admit `r`, `r` must be an immediate causal input to `k`, and taking `r` reopens
immediate availability of `k`. -/
theorem Reacts.reopen {act : E → Prop} {r k d : E} {good gate : S → E → Prop}
    (run : Reacts H (aftercare H act (fun e => e = r) good (access H k)) gate)
    (ex : Exclusive H act) {x : S} (reach : (gated H gate).Reach D.root x)
    (hd : act d) (seen : H.seen x d) (bad : ¬good x d)
    (stable : ∀ y, AddsOne H r x y → ¬good y d) (shut : ¬access H k x d) :
    (immediate H).input r k ∧ gate x r ∧ ∃ y, AddsOne H r x y ∧ Available H k y := by
  have fail : ¬Settled H act good (access H k) x := fun hset =>
    (hset d hd seen).elim bad shut
  rcases run.must_repair ex reach fail with ⟨⟨y, hadd⟩, hgr⟩
  have hadd : AddsOne H r x y := hadd
  have hy : (gated H gate).Reach D.root y := Reach.tail reach ⟨r, hadd, hgr⟩
  have hsety : Settled H act good (access H k) y := run.exhausted ex hy hadd.2.2
  have hyd : H.seen y d := (hadd.seen d).mpr (Or.inl seen)
  have haccy : access H k y d := (hsety d hd hyd).resolve_left (stable y hadd)
  have havk : Available H k y := by
    rcases haccy with hyk | havk
    · rcases (hadd.seen k).mp hyk with hxk | rfl
      · exact False.elim (shut (Or.inl hxk))
      · exact False.elim (shut (Or.inr ⟨y, hadd⟩))
    · exact havk
  exact ⟨(new_offer_iff hadd havk).mp (fun hav => shut (Or.inr hav)), hgr, y, hadd, havk⟩

/-- If a causal predecessor `r` of `k` has not yet occurred at `x`, then `access H k` cannot hold
at `x`. -/
theorem access_blocked {r k d : E} {x : S} (miss : ¬H.seen x r)
    (paid : H.net.prec r k) : ¬access H k x d := by
  rintro (hxk | hav)
  · exact miss (H.down x paid hxk)
  · exact miss (((H.next_iff x k).mp hav).1.2 r paid)

/-- If `r` is available after a `p`-step from `x` to `y`, and also available at some state `z`
where `p` has not occurred, then `r` was already available at `x`. -/
theorem available_before {p r : E} {x y z : S} (arr : AddsOne H p x y)
    (here : Available H r y) (there : Available H r z) (absent : ¬H.seen z p) :
    Available H r x := by
  apply Classical.byContradiction
  intro hna
  exact absent (((H.next_iff z r).mp there).1.2 p ((new_offer_iff arr here).mp hna).1)

end Intrinsic.Repair
