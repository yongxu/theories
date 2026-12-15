import LongCommitment

/-!
# OneRecovery: Single-Shot Recovery under Irreversible History

Given an externally verifiable outcome predicate `G : S → Prop` (not a controller input) and an
exclusive recovery class `repair : E → Prop` (`Exclusive H repair`, assumed only in the theorems),
all non-`repair` events remain free and optional:
- `recovery repair G` reuses `Mandate` / `Reacts` directly: any reachable state where `G` fails
  requires recovery even if no further optional arrivals occur, while `repair` is forbidden when
  `G` already holds. Neither the existence nor the effectiveness of a remedy is assumed.
- `Unspent H repair x` records that no `repair` event has occurred in `x` (distinct from `G x`,
  where no recovery is currently needed).
- `outcome H G x d` aligns pre-recovery admissibility (`¬H.seen x d → ¬G x`) with post-recovery
  satisfaction (`H.seen x d → G x`).
- `recovery_iff` reduces `Reacts H (recovery repair G) gate` to `(Sound ∧ Honored) ∧ Responds`.
- `recovery_local_iff` reduces local-feedback realizability to `Responds` for the canonical
  maximal gate `secure I C repair (outcome H G)`.
- `lasting_outcome_iff` unpacks `Lasting H (outcome H G)` for any `G`: `G` fails at the offer
  and holds at every physical continuation after the `repair` step.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Reactive mandate for single-shot recovery toward an external outcome `G`:
non-`repair` events are free and optional, service is required whenever `G` fails, and a `repair`
step is allowed only when `G` currently fails. -/
def recovery (repair : E → Prop) (G : S → Prop) : Mandate S E where
  free := fun d => ¬repair d
  optional := fun d => ¬repair d
  external := fun _ h => h
  need := fun x => ¬G x
  allow := fun x d _ => repair d → ¬G x

/-- Commitment evaluation tying `repair` to `G`: before `d` occurs, `G` must fail; once `d` has
occurred, `G` must hold. -/
def outcome (H : Presentation D E) (G : S → Prop) (x : S) (d : E) : Prop :=
  (H.seen x d → G x) ∧ (¬H.seen x d → ¬G x)

/-- No `repair` event has occurred in state `x`. -/
def Unspent (H : Presentation D E) (repair : E → Prop) (x : S) : Prop :=
  ∀ d, H.seen x d → ¬repair d

/-- At every unspent state where `G` fails, `gate` admits at least one offered `repair` event. -/
def Responds (H : Presentation D E) (repair : E → Prop) (G : S → Prop)
    (gate : S → E → Prop) : Prop :=
  ∀ x, Unspent H repair x → ¬G x → ∃ d, Offer H repair x d ∧ gate x d

variable {H : Presentation D E} {repair : E → Prop} {G : S → Prop} {gate : S → E → Prop}
    {x : S} {d : E}

/-- Under `Exclusive H repair` and free non-`repair` events, reactive control of `recovery repair G`
is equivalent to `Sound`, `Honored` for `outcome H G`, and `Responds`. -/
theorem recovery_iff (ex : Exclusive H repair) (free : ∀ z d, ¬repair d → gate z d) :
    Reacts H (recovery repair G) gate ↔
      (Sound H repair (outcome H G) gate ∧ Honored H repair (outcome H G) gate) ∧
        Responds H repair G gate := by
  constructor
  · intro r
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx d hd hav hg
      rcases hav with ⟨y, hadd⟩
      exact ⟨fun hxd => False.elim (hadd.2.1 hxd), fun _ => r.safe x hx d y hadd hg hd⟩
    · intro x hx d hd hxd
      have hgx : G x := Classical.byContradiction fun hng => by
        rcases r.move hx hng with ⟨e, y, hadd, hno, _⟩
        have he : repair e := Classical.byContradiction hno
        exact Offer.empty ex ⟨he, y, hadd⟩ d hxd hd
      exact ⟨fun _ => hgx, fun hnxd => False.elim (hnxd hxd)⟩
    · intro x hun hng
      have hx : (gated H gate).Reach D.root x := reach_of_no_act free hun
      rcases r.move hx hng with ⟨d, y, hadd, hno, hg⟩
      exact ⟨d, ⟨Classical.byContradiction hno, y, hadd⟩, hg⟩
  · rintro ⟨⟨hsound, hhon⟩, hresp⟩
    refine ⟨?_, ?_⟩
    · intro x hx d y hadd hg hd
      exact (hsound x hx d hd ⟨y, hadd⟩ hg).2 hadd.2.1
    · intro x hx
      by_cases hng : ¬G x
      · have hun : Unspent H repair x := fun d hxd hd =>
          hng ((hhon x hx d hd hxd).1 hxd)
        rcases hresp x hun hng with ⟨d, ⟨hd, y, hadd⟩, hg⟩
        refine Sure.more ⟨y, d, hadd, hg, fun hnr => hnr hd⟩ fun t ht => ?_
        rcases ht with ⟨e, hadd', hge, hno'⟩
        have he : repair e := Classical.byContradiction hno'
        have htReach : (gated H gate).Reach D.root t := Reach.tail hx ⟨e, hadd', hge⟩
        have hgt : G t := (hhon t htReach e he hadd'.2.2).1 hadd'.2.2
        exact Sure.hit fun hnt => hnt hgt
      · exact Sure.hit hng

/-- Existence of an anonymous local-feedback controller for `recovery repair G` coincides with
`Responds` for the maximal safe-and-honored local gate `secure I C repair (outcome H G)`. -/
theorem recovery_local_iff (I : Feed H) (C : E → E → Prop) (G : S → Prop)
    (ex : Exclusive H repair) :
    (∃ gate, Feedback I C (fun d => ¬repair d) gate ∧ Reacts H (recovery repair G) gate) ↔
      Responds H repair G (secure I C repair (outcome H G)) := by
  constructor
  · rintro ⟨gate, hfb, hreact⟩
    have hfree : ∀ z d, ¬repair d → gate z d := by
      rcases feedback_iff.mp hfb with ⟨_, hrule⟩
      exact fun z d hnd => (hrule z d).mpr (Or.inl hnd)
    rcases (recovery_iff ex hfree).mp hreact with ⟨⟨hsound, hhon⟩, hresp⟩
    have hle : ∀ x d, gate x d → secure I C repair (outcome H G) x d :=
      durable_le_secure ex hfb hsound hhon
    intro x hun hng
    rcases hresp x hun hng with ⟨d, hod, hgd⟩
    exact ⟨d, hod, hle x d hgd⟩
  · intro hresp
    refine ⟨secure I C repair (outcome H G), secure_feedback I C repair (outcome H G),
      (recovery_iff ex fun _ _ hnr => Or.inl hnr).mpr ⟨secure_safe I C (outcome H G) ex, hresp⟩⟩

/-- For any offered `repair` event `d` at `x` and any external predicate `G`, `Lasting H (outcome H G)`
holds iff `G` currently fails at `x` and holds across every physical continuation after `d`. -/
theorem lasting_outcome_iff (o : Offer H repair x d) :
    Lasting H (outcome H G) x d ↔ ¬G x ∧ ∀ y, AddsOne H d x y → ∀ z, D.Reach y z → G z := by
  rcases o.2 with ⟨_, _, hnxd, _⟩
  constructor
  · rintro ⟨hnow, hfut⟩
    refine ⟨hnow.2 hnxd, fun y hadd z hyz => ?_⟩
    have hzd : H.seen z d := (H.reach_iff y z).mp hyz d hadd.2.2
    exact (hfut y hadd z hyz).1 hzd
  · rintro ⟨hng, hfut⟩
    refine ⟨⟨fun hxd => False.elim (hnxd hxd), fun _ => hng⟩, fun y hadd z hyz => ?_⟩
    have hzd : H.seen z d := (H.reach_iff y z).mp hyz d hadd.2.2
    exact ⟨fun _ => hfut y hadd z hyz, fun hnzd => False.elim (hnzd hzd)⟩

end Intrinsic.Repair
