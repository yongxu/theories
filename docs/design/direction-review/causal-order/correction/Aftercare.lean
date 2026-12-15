import OneRecovery
import PairedActions

/-!
# Aftercare: Joint Choice and Post-Hoc Recovery Under One Anonymous Controller

One anonymous local-feedback controller governs both an initial action class `act` and a
post-hoc recovery class `repair`, without assuming that any remedy exists or succeeds,
and without stage notifications or access to the external specifications `good` and `fixed`:
- `Settled H act good fixed x` holds when every `act` event already seen at `x` is either
  currently `good` or `fixed`.
- `aftercare H act repair good fixed` leaves all other events free and optional, requires
  service whenever either a `good` `act` is offered or `Settled` fails, allows `act` only
  when `good`, and allows `repair` only when `¬Settled` (preventing premature treatment).
- `Joint` combines anonymous local feedback over `(I, C)` with reactive control of `aftercare`.
- `aftercare_at_offer` shows that any reactive controller for `aftercare` admitting all
  non-controlled events admits an offered `act` event `d` (with unspent `repair` and unique
  `good` choice) iff `good x d`.
- `Joint.free`, `Joint.clean`, and `Joint.at_offer` specialize these facts to `Joint`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Every `act` event already seen at state `x` is either currently `good` or `fixed`. -/
def Settled (H : Presentation D E) (act : E → Prop) (good fixed : S → E → Prop) (x : S) : Prop :=
  ∀ d, act d → H.seen x d → good x d ∨ fixed x d

/-- Reactive mandate governing both `act` and `repair` under a single dynamic rule:
all other events are free and optional, service is needed whenever a `good` `act` is offered
or `Settled` fails, `act` is allowed only when `good`, and `repair` is allowed only when
`Settled` fails. -/
def aftercare (H : Presentation D E) (act repair : E → Prop) (good fixed : S → E → Prop) :
    Mandate S E where
  free := fun e => ¬(act e ∨ repair e)
  optional := fun e => ¬(act e ∨ repair e)
  external := fun _ h => h
  need := fun x => (∃ d, Offer H act x d ∧ good x d) ∨ ¬Settled H act good fixed x
  allow := fun x d _ => (act d → good x d) ∧ (repair d → ¬Settled H act good fixed x)

variable {H : Presentation D E}

/-- Anonymous local-feedback controller jointly realizing `aftercare`. -/
def Joint (I : Feed H) (C : E → E → Prop) (act repair : E → Prop) (good fixed : S → E → Prop)
    (gate : S → E → Prop) : Prop :=
  Feedback I C (fun e => ¬(act e ∨ repair e)) gate ∧
    Reacts H (aftercare H act repair good fixed) gate

variable {I : Feed H} {C : E → E → Prop} {act repair : E → Prop} {good fixed : S → E → Prop}
  {gate : S → E → Prop}

/-- Any event outside `act ∪ repair` is always admitted by a `Joint` controller. -/
theorem Joint.free (run : Joint I C act repair good fixed gate) (x : S) (e : E)
    (h : ¬act e) (n : ¬repair e) : gate x e := by
  rcases feedback_iff.mp run.1 with ⟨_, hrule⟩
  exact (hrule x e).mpr (Or.inl fun hor => hor.elim h n)

/-- Any state with neither `act` nor `repair` events seen so far is reachable under `gate`. -/
theorem Joint.clean (run : Joint I C act repair good fixed gate) {x : S}
    (noAct : Unspent H act x) (noFix : Unspent H repair x) :
    (gated H gate).Reach D.root x :=
  reach_of_no_act (act := fun d => act d ∨ repair d)
    (fun z d h => run.free z d (fun ha => h (Or.inl ha)) (fun hr => h (Or.inr hr)))
    (fun d hxd hd => hd.elim (noAct d hxd) (noFix d hxd))

/-- Under `Exclusive H act` and uniqueness of `good`, any reactive controller for `aftercare`
that admits all events outside `act ∪ repair` admits an offered `act` event `d` (at a state
with unspent `repair`) iff `good x d`. -/
theorem aftercare_at_offer (run : Reacts H (aftercare H act repair good fixed) gate)
    (free : ∀ x d, ¬(act d ∨ repair d) → gate x d)
    (ex : Exclusive H act) (unique : ∀ z d e, good z d → good z e → d = e)
    {x : S} {d : E} (o : Offer H act x d) (noFix : Unspent H repair x) :
    gate x d ↔ good x d := by
  have noAct : Unspent H act x := Offer.empty ex o
  have hx : (gated H gate).Reach D.root x :=
    reach_of_no_act (act := fun e => act e ∨ repair e) free
      (fun e hxe he => he.elim (noAct e hxe) (noFix e hxe))
  have hset : Settled H act good fixed x := fun c hc hxc => False.elim (noAct c hxc hc)
  constructor
  · intro hgd
    rcases o.2 with ⟨y, hadd⟩
    exact (run.safe x hx d y hadd hgd).1 o.1
  · intro hgood
    rcases run.move hx (Or.inl ⟨d, o, hgood⟩) with ⟨e, y, hadd, hno, hge⟩
    have hor : act e ∨ repair e := Classical.byContradiction hno
    have hsafe := run.safe x hx e y hadd hge
    have he : act e := hor.elim id fun hrep => False.elim (hsafe.2 hrep hset)
    have hge_good : good x e := hsafe.1 he
    exact unique x e d hge_good hgood ▸ hge

/-- Under `Exclusive H act` and uniqueness of `good`, at any offered `act` event `d` where
no `repair` has occurred, `gate` admits `d` iff `good x d`. -/
theorem Joint.at_offer (run : Joint I C act repair good fixed gate) (ex : Exclusive H act)
    (unique : ∀ z d e, good z d → good z e → d = e)
    {x : S} {d : E} (o : Offer H act x d) (noFix : Unspent H repair x) :
    gate x d ↔ good x d :=
  aftercare_at_offer run.2
    (fun z e h => run.free z e (fun ha => h (Or.inl ha)) (fun hr => h (Or.inr hr)))
    ex unique o noFix

end Intrinsic.Repair
