import Aftercare
import UncertainRead
import Indispensable

/-!
# ServiceWindow: Unified Physical and Informational Basis for Aftercare

Foundational definitions and gated-reachability lemmas for a single controller governing an
exclusive commitment class `act` and a single-shot recovery class `repair` under uncertain
readings `R : S → E → O → Prop` without stage labels:
- `Prior` characterizes pre-repair states reachable via a chosen `good` commitment (or before any
  commitment occurs).
- `SafeHere`, `Acceptable`, and `Coverage` express the closed-form safety and service conditions
  across readings.
- `prior_of_empty`, `has_commitment`, `no_more_choices`, `Prior.reachable`, and `after_reachable`
  establish the basic reachability and post-exhaustion closure properties.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S}

/-- Pre-repair state: no `repair` event has occurred, and any `act` event already seen entered
through a `good` and `pick`-selected transition leading to `x`. -/
def Prior (H : Presentation D E) (act repair : E → Prop) (good pick : S → E → Prop) (x : S) : Prop :=
  Unspent H repair x ∧ ∀ c, act c → H.seen x c →
    ∃ z t, AddsOne H c z t ∧ good z c ∧ pick z c ∧ D.Reach t x

/-- Step `(x, d)` is safe under `aftercare` and the commitment selection `pick`: an `act` step
must be `good` and `pick`-selected, while a `repair` step must occur only when `¬Settled` and
must permanently settle every continuation. -/
def SafeHere (H : Presentation D E) (act repair : E → Prop) (good fixed pick : S → E → Prop)
    (x : S) (d : E) : Prop :=
  (act d → good x d ∧ pick x d) ∧
  (repair d → ¬Settled H act good fixed x ∧
    ∀ t, AddsOne H d x t → ∀ z, D.Reach t z → Settled H act good fixed z)

/-- Reading `o` is acceptable when every available `act ∨ repair` step from a `Prior` state that
can produce `o` satisfies `SafeHere`. -/
def Acceptable (H : Presentation D E) (act repair : E → Prop) (good fixed pick : S → E → Prop)
    (R : S → E → O → Prop) (o : O) : Prop :=
  ∀ y f, Prior H act repair good pick y → (act f ∨ repair f) → Available H f y →
    R y f o → SafeHere H act repair good fixed pick y f

/-- Every `Prior` state needing `aftercare` service has an available `act ∨ repair` step whose
possible readings are all `Acceptable`. -/
def Coverage (H : Presentation D E) (act repair : E → Prop) (good fixed pick : S → E → Prop)
    (R : S → E → O → Prop) : Prop :=
  ∀ x, Prior H act repair good pick x → (aftercare H act repair good fixed).need x →
    ∃ d, (act d ∨ repair d) ∧ Available H d x ∧
      ∀ o, R x d o → Acceptable H act repair good fixed pick R o

/-- The reading-choice problem associated with `aftercare` on `Prior` states. -/
def assignments (H : Presentation D E) (act repair : E → Prop) (good fixed pick : S → E → Prop)
    (R : S → E → O → Prop) : Choices S E O where
  due := fun x => Prior H act repair good pick x ∧ (aftercare H act repair good fixed).need x
  live := fun x d => Prior H act repair good pick x ∧ (act d ∨ repair d) ∧ Available H d x
  emit := R
  clean := Acceptable H act repair good fixed pick R

/-- `Coverage` is equivalent to `Acceptable` serving `assignments`. -/
theorem coverage_iff_serves {H : Presentation D E} {act repair : E → Prop}
    {good fixed pick : S → E → Prop} {R : S → E → O → Prop} :
    Coverage H act repair good fixed pick R ↔
      (assignments H act repair good fixed pick R).serves (Acceptable H act repair good fixed pick R) := by
  constructor
  · rintro h x ⟨hpx, hnx⟩
    rcases h x hpx hnx with ⟨d, hd, hav, hacc⟩
    exact ⟨d, ⟨hpx, hd, hav⟩, hacc⟩
  · intro h x hpx hnx
    rcases h x ⟨hpx, hnx⟩ with ⟨d, ⟨_, hd, hav⟩, hacc⟩
    exact ⟨d, hd, hav, hacc⟩

variable {H : Presentation D E} {act repair : E → Prop} {good fixed pick : S → E → Prop}

/-- Any state with neither `act` nor `repair` events seen is in `Prior`. -/
theorem prior_of_empty {x : S} (ha : Unspent H act x) (hr : Unspent H repair x) :
    Prior H act repair good pick x :=
  ⟨hr, fun c hc hxc => False.elim (ha c hxc hc)⟩

/-- Any unsettled state already contains at least one seen `act` event. -/
theorem has_commitment {x : S} (h : ¬Settled H act good fixed x) :
    ∃ d, act d ∧ H.seen x d :=
  Classical.byContradiction fun hno =>
    h fun d hd hxd => False.elim (hno ⟨d, hd, hxd⟩)

/-- Once both an exclusive `act` event and an exclusive `repair` event have been seen at `x`,
no available step at `x` belongs to `act ∨ repair`. -/
theorem no_more_choices (ex : Exclusive H act) (once : Exclusive H repair) {x : S}
    (a : ∃ c, act c ∧ H.seen x c) (r : ∃ d, repair d ∧ H.seen x d)
    {f : E} (av : Available H f x) : ¬(act f ∨ repair f) := by
  rintro (hf | hf)
  · rcases a with ⟨c, hc, hxc⟩
    exact Offer.empty ex ⟨hf, av⟩ c hxc hc
  · rcases r with ⟨d, hd, hxd⟩
    exact Offer.empty once ⟨hf, av⟩ d hxd hd

/-- Lift gated reachability along a physical segment `D.Reach t x` when every intermediate step
along the segment is admitted by `gate`. -/
private theorem reach_segment {gate : S → E → Prop} {t x : S}
    (ht : (gated H gate).Reach D.root t) (htx : D.Reach t x)
    (hstep : ∀ y e, D.Reach t y → ∀ z, AddsOne H e y z → D.Reach z x → gate y e) :
    (gated H gate).Reach D.root x := by
  have aux : ∀ {u : S}, D.Reach t u → D.Reach u x → (gated H gate).Reach D.root u := by
    intro u htu
    induction htu with
    | refl =>
      intro _
      exact ht
    | @tail y z hty hyz ih =>
      intro hzx
      rcases (H.step_iff y z).mp hyz with ⟨e, hnye, hseen⟩
      have hze : H.seen z e := (hseen e).mpr (Or.inr rfl)
      have hadd : AddsOne H e y z := ⟨hyz, hnye, hze⟩
      exact Reach.tail (ih ((Reach.ofStep hyz).trans hzx)) ⟨e, hadd, hstep y e hty z hadd hzx⟩
  exact aux htx (Reach.refl x)

/-- Every `Prior` state is reachable under any `gate` that admits all non-`(act ∨ repair)` events
and admits `good`, `pick`-selected `act` offers when `repair` is unspent. -/
theorem Prior.reachable {gate : S → E → Prop} {x : S}
    (pr : Prior H act repair good pick x) (ex : Exclusive H act)
    (free : ∀ y d, ¬(act d ∨ repair d) → gate y d)
    (hpick : ∀ y d, Unspent H repair y → Offer H act y d → good y d → pick y d → gate y d) :
    (gated H gate).Reach D.root x := by
  by_cases hact : ∃ c, act c ∧ H.seen x c
  · rcases hact with ⟨c, hc, hxc⟩
    rcases pr.2 c hc hxc with ⟨z, t, hadd, hgood, hpick_z, htx⟩
    have ho : Offer H act z c := ⟨hc, t, hadd⟩
    have hnoAct_z : Unspent H act z := Offer.empty ex ho
    have hzx : D.Reach z x := (Reach.ofStep hadd.1).trans htx
    have hnoRep_z : Unspent H repair z := fun d hzd => pr.1 d ((H.reach_iff z x).mp hzx d hzd)
    have hz : (gated H gate).Reach D.root z :=
      reach_of_no_act (act := fun d => act d ∨ repair d) free
        (fun d hzd hd => hd.elim (hnoAct_z d hzd) (hnoRep_z d hzd))
    have ht : (gated H gate).Reach D.root t :=
      Reach.tail hz ⟨c, hadd, hpick z c hnoRep_z ho hgood hpick_z⟩
    refine reach_segment ht htx fun y e hty w hadd' hwx => free y e ?_
    rintro (he | he)
    · exact Offer.empty ex ⟨he, w, hadd'⟩ c ((H.reach_iff t y).mp hty c hadd.2.2) hc
    · exact pr.1 e ((H.reach_iff w x).mp hwx e hadd'.2.2) he
  · exact reach_of_no_act (act := fun d => act d ∨ repair d) free
      (fun d hxd hd => hd.elim (fun ha => hact ⟨d, ha, hxd⟩) (pr.1 d hxd))

/-- Once a gated-reachable state `x` has seen both an exclusive `act` and an exclusive `repair`,
every physical continuation `z` of `x` remains gated-reachable whenever free events are admitted. -/
theorem after_reachable {gate : S → E → Prop} {x z : S}
    (ex : Exclusive H act) (once : Exclusive H repair)
    (free : ∀ y d, ¬(act d ∨ repair d) → gate y d)
    (a : ∃ c, act c ∧ H.seen x c) (r : ∃ d, repair d ∧ H.seen x d)
    (hx : (gated H gate).Reach D.root x) (hz : D.Reach x z) :
    (gated H gate).Reach D.root z := by
  refine reach_segment hx hz fun y e hxy w hadd _ => free y e ?_
  rcases a with ⟨c, hc, hxc⟩
  rcases r with ⟨d, hd, hxd⟩
  exact no_more_choices ex once
    ⟨c, hc, (H.reach_iff x y).mp hxy c hxc⟩
    ⟨d, hd, (H.reach_iff x y).mp hxy d hxd⟩
    ⟨w, hadd⟩

end Intrinsic.Repair
