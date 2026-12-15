import PledgeGoals
import InterventionCriterion

/-!
# PledgeAwake: Demand-Triggered Pledges without a Preset Root Obligation

Removes the preset root obligation from the pledge expansion: service is needed only after at least
one historical `.past` event has occurred (`Begun` / `Started`), and `pay : Bool` distinguishes
immediate delivery availability (`pay = false`, clearing `Pending`) from genuine fulfillment across
all physical continuations (`pay = true`, clearing `Undone`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System Intrinsic.Repair.Receipt.Intervention

universe u

variable {S I : Type u} {D : System S} {A : Type}

/-- Intervention class consisting of pledge claims. -/
def IsClaim : Node I A → Prop
  | .claim _ => True
  | _ => False

/-- At least one historical event of `H` has already occurred at state `x`. -/
def Begun (H : Presentation D I) (x : S) : Prop :=
  ∃ i, H.seen x i

/-- At least one historical `.past` event has occurred in cut `z`. -/
def Started {H : Presentation D I} {C : A → I → Prop} (z : Cut H C) : Prop :=
  ∃ i, z.val (.past i)

/-- Demand-triggered pledge mandate: `.past` arrivals are free and optional, service is needed only
once `Started z` holds (`Undone z` if `pay = true`, `Pending z` if `pay = false`), and claiming `a`
is allowed only once started (with immediate `.deliver a` availability when `pay = false`). -/
def awake (H : Presentation D I) (C : A → I → Prop) (pay : Bool) : Mandate (Cut H C) (Node I A) where
  free := Outside
  optional := Outside
  external := fun _ h => h
  need := fun z => Started z ∧ (if pay then Undone z else Pending z)
  allow := fun z d t => match d with
    | .claim a => Started z ∧ (pay = false → Available (model H C) (.deliver a) t)
    | _ => True

/-- Local fitness condition for claiming `a` at state `x`: `H` has already begun at `x`, and `a`
covers `x` (when `pay = false`) or every physically reachable continuation `y` of `x` (when
`pay = true`). -/
def FitsAt (H : Presentation D I) (C : A → I → Prop) (pay : Bool) (x : S) (a : A) : Prop :=
  Begun H x ∧ ∀ y, D.Reach x y → (pay = true ∨ y = x) → Covers H C a y

/-- Menu family passing all non-claim events and admitting at most the claim specified by `p`. -/
def offer (p : Option A) : Node I A → Prop
  | .claim a => p = some a
  | _ => True

variable {H : Presentation D I} {C : A → I → Prop} {pay : Bool}

private theorem need_false {z : Cut H C} :
    (awake H C false).need z ↔ Started z ∧ Pending z :=
  ⟨fun ⟨hs, hp⟩ => ⟨hs, Eq.mp (if_neg (fun h : false = true => nomatch h)) hp⟩,
   fun ⟨hs, hp⟩ => ⟨hs, Eq.mpr (if_neg (fun h : false = true => nomatch h)) hp⟩⟩

private theorem need_true {z : Cut H C} :
    (awake H C true).need z ↔ Started z ∧ Undone z :=
  ⟨fun ⟨hs, hu⟩ => ⟨hs, Eq.mp (if_pos (Eq.refl true)) hu⟩,
   fun ⟨hs, hu⟩ => ⟨hs, Eq.mpr (if_pos (Eq.refl true)) hu⟩⟩

private theorem started_mono {z w : Cut H C} (hz : Started z) (r : (world H C).Reach z w) :
    Started w := by
  rcases hz with ⟨i, hi⟩
  exact ⟨i, ((model H C).reach_iff z w).mp r (.past i) hi⟩

private theorem reach_committed {x y : S} {a : A} (hxy : D.Reach x y) :
    (world H C).Reach (committed H C x a) (committed H C y a) := by
  apply ((model H C).reach_iff (committed H C x a) (committed H C y a)).mpr
  intro e he
  cases e with
  | past i => exact (H.reach_iff x y).mp hxy i he
  | claim _ => exact he
  | deliver _ => exact False.elim he

private theorem committed_of_reach_undone {x : S} {a : A} {z : Cut H C}
    (r : (world H C).Reach (committed H C x a) z) (hu : Undone z) :
    ∃ y, D.Reach x y ∧ z = committed H C y a := by
  have hca : z.val (.claim a) := ((model H C).reach_iff _ _).mp r (.claim a) rfl
  rcases committed_of_not_pending (fun hp => hp a hca) hu with ⟨y, b, rfl⟩
  have hab : a = b := hca
  cases hab
  refine ⟨y, (H.reach_iff x y).mpr ?_, rfl⟩
  intro i hi
  exact ((model H C).reach_iff _ _).mp r (.past i) hi

private theorem need_waiting {x : S} :
    (awake H C pay).need (waiting H C x) ↔ Begun H x := by
  cases pay with
  | false =>
    exact ⟨fun h => (need_false.mp h).1, fun hb => need_false.mpr ⟨hb, fun _ h => h⟩⟩
  | true =>
    exact ⟨fun h => (need_true.mp h).1, fun hb => need_true.mpr ⟨hb, fun _ h => h⟩⟩

/-- Claims are mutually exclusive and, while unspent, the optional events of `awake` are exactly
the non-claim events. -/
theorem single_awake (H : Presentation D I) (C : A → I → Prop) (pay : Bool) :
    Single (model H C) IsClaim (awake H C pay) :=
  { ex := by
      intro z e f he hf hze hzf
      cases e with
      | past _ => exact False.elim he
      | deliver _ => exact False.elim he
      | claim a =>
        cases f with
        | past _ => exact False.elim hf
        | deliver _ => exact False.elim hf
        | claim b => exact congrArg Node.claim (z.property.2.2.1 a b hze hzf)
    wait := by
      intro _ hun d _ hadd
      cases d with
      | past _ => exact ⟨fun _ h => h, fun _ => trivial⟩
      | claim _ => exact ⟨False.elim, fun h => h trivial⟩
      | deliver a => exact False.elim (hun (.claim a) (deliver_requires hadd) trivial) }

/-- Every `offer` menu passes all non-claim events. -/
theorem pass_offer : Pass (@IsClaim I A) offer := by
  intro _ d hd
  cases d with
  | past _ => trivial
  | claim _ => exact False.elim (hd trivial)
  | deliver _ => trivial

/-- Claiming `a` at `waiting H C x` is accepted by `awake H C pay` iff `FitsAt H C pay x a`. -/
theorem accepts_claim {x : S} {a : A} :
    Accept (model H C) IsClaim (awake H C pay) (waiting H C x) (.claim a) ↔
      FitsAt H C pay x a := by
  constructor
  · intro hacc
    rcases hacc (committed H C x a) (claim_step H C x a) with ⟨hallow, hafter⟩
    refine ⟨hallow.1, fun y hxy hcond => ?_⟩
    cases pay with
    | false =>
      rcases hcond with hfalse | rfl
      · cases hfalse
      · exact delivery_iff.mp (hallow.2 rfl)
    | true =>
      have hr : (world H C).Reach (committed H C x a) (committed H C y a) := reach_committed hxy
      have hsure := (hafter trivial (committed H C y a) hr).2
      cases hsure with
      | hit hnot =>
        exact False.elim (hnot (need_true.mpr ⟨started_mono (show Started (committed H C x a) from hallow.1) hr, fun _ h => h⟩))
      | more hstep _ =>
        rcases hstep with ⟨w, d, hadd, _, hno⟩
        cases d with
        | past _ => exact False.elim (hno trivial)
        | claim _ => exact False.elim (claim_requires hadd a rfl)
        | deliver b =>
          have hba : b = a := deliver_requires hadd
          cases hba
          exact delivery_iff.mp ⟨w, hadd⟩
  · rintro ⟨hbegun, hcov⟩ t hadd
    have ht : t = committed H C x a := same_add hadd (claim_step H C x a)
    cases ht
    refine ⟨⟨hbegun, fun _ => delivery_iff.mpr (hcov x (Reach.refl x) (Or.inr rfl))⟩, ?_⟩
    intro _ z hrz
    refine ⟨?_, ?_⟩
    · intro d _ hdw
      cases d with
      | past _ => trivial
      | deliver _ => trivial
      | claim _ =>
        have hca : z.val (.claim a) := ((model H C).reach_iff _ _).mp hrz (.claim a) rfl
        exact False.elim (claim_requires hdw a hca)
    · cases pay with
      | false =>
        have hca : z.val (.claim a) := ((model H C).reach_iff _ _).mp hrz (.claim a) rfl
        exact Sure.hit fun hneed => (need_false.mp hneed).2 a hca
      | true =>
        by_cases hu : Undone z
        · rcases committed_of_reach_undone hrz hu with ⟨y, hxy, rfl⟩
          have hok : Covers H C a y := hcov y hxy (Or.inl rfl)
          refine Sure.more ⟨finished H C y a hok, .deliver a, deliver_step hok, trivial, fun h => h⟩ ?_
          intro _ hw
          rcases hw with ⟨d, hdw, _, hno⟩
          cases d with
          | past _ => exact False.elim (hno trivial)
          | claim _ => exact False.elim (claim_requires hdw a rfl)
          | deliver b => exact Sure.hit fun hneed => (need_true.mp hneed).2 b hdw.2.2
        · exact Sure.hit fun hneed => hu (need_true.mp hneed).2

/-- For any menu passing all non-claim events, `WorksAt` at `waiting H C x` reduces to admitting
only fitting claims and admitting some claim once `H` has begun at `x`. -/
theorem works_waiting {x : S} {m : Node I A → Prop} (pass : ∀ d, ¬IsClaim d → m d) :
    WorksAt (model H C) IsClaim (awake H C pay) (waiting H C x) m ↔
      (∀ a, m (.claim a) → FitsAt H C pay x a) ∧ (Begun H x → ∃ a, m (.claim a)) := by
  constructor
  · rintro ⟨_, hacc, hneed⟩
    refine ⟨fun a hma => accepts_claim.mp (hacc (.claim a) hma), fun hbegun => ?_⟩
    rcases hneed (need_waiting.mpr hbegun) with ⟨d, ⟨hd, _⟩, hmd⟩
    cases d with
    | past _ => exact False.elim hd
    | deliver _ => exact False.elim hd
    | claim a => exact ⟨a, hmd⟩
  · rintro ⟨hfit, hsome⟩
    refine ⟨?_, ?_, ?_⟩
    · intro d _ hfree
      apply pass d
      cases d with
      | past _ => exact fun h => h
      | claim _ => exact False.elim hfree
      | deliver _ => exact False.elim hfree
    · intro d hmd
      cases d with
      | past _ => exact fun _ _ => ⟨trivial, False.elim⟩
      | deliver _ => exact fun _ _ => ⟨trivial, False.elim⟩
      | claim a => exact accepts_claim.mpr (hfit a hmd)
    · intro hneed
      rcases hsome (need_waiting.mp hneed) with ⟨a, hma⟩
      exact ⟨.claim a, ⟨trivial, committed H C x a, claim_step H C x a⟩, hma⟩

end Intrinsic.Repair.Receipt.Pledge
