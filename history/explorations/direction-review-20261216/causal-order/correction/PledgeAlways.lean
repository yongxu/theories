import PledgeGoals
import FinitePolicy

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I M : Type u} {D : System S} {A : Type} {H : Presentation D I} {C : A → I → Prop}

private theorem choose_outside (a : A) {d : Node I A} (hd : Outside d) : choose a d := by
  cases d with
  | past _ => trivial
  | claim _ => exact False.elim hd
  | deliver _ => exact False.elim hd

private theorem only_claim {a : A} {z : Cut H C}
    (hz : (gated (model H C) (fun _ d => choose a d)).Reach (world H C).root z) :
    ∀ b, z.val (.claim b) → b = a := by
  induction hz with
  | refl =>
    intro _ h
    exact False.elim h
  | tail _ hstep ih =>
    rcases hstep with ⟨e, hadd, hch⟩
    intro b hb
    rcases (hadd.seen (.claim b)).mp hb with hprev | heq
    · exact ih b hprev
    · cases heq
      exact hch

private theorem sure_committed {a : A} (all : ∀ i, C a i) (s : S) :
    Sure (active (model H C) (complete H C) (fun _ d => choose a d))
      (fun z => ¬Undone z) (committed H C s a) := by
  have ok : Covers H C a s := fun i _ => all i
  refine Sure.more ⟨finished H C s a ok, .deliver a, deliver_step ok, trivial, False.elim⟩ ?_
  rintro _ ⟨e, hadd, _, hno⟩
  cases e with
  | past _ => exact False.elim (hno trivial)
  | claim _ => exact False.elim (claim_requires hadd a rfl)
  | deliver b => exact Sure.hit fun hu => hu b hadd.2.2

/-- If pledge `a` is compatible with every historical event, the one-state controller always
choosing `a` serves `openNow` under any routing `r`. -/
theorem always_open {a : A} (all : ∀ i, C a i) (r : Node I A → Option M) :
    Serves (model H C) (openNow H C) (fixedMenus choose) r
      (fun (_ : M) (v : PUnit.{u+1}) => v) ⟨⟩ (fun _ => a) := by
  refine Executes.serves (goal := fun _ d => choose a d)
    (fun _ _ _ _ => Iff.rfl) ?_ (fun _ _ hd => choose_outside a hd)
  refine
    { safe := ?_
      progress := ?_ }
  · intro _ _ e _ hadd hch
    cases e with
    | past _ => trivial
    | deliver _ => trivial
    | claim b =>
      cases hch
      rcases waiting_of_pending (claim_requires hadd) with ⟨s, rfl⟩
      rw [same_add hadd (claim_step H C s a)]
      exact delivery_iff.mpr (fun i _ => all i)
  · intro x _
    by_cases hp : Pending x
    · rcases waiting_of_pending hp with ⟨s, rfl⟩
      refine Sure.more ⟨committed H C s a, .claim a, claim_step H C s a, rfl, False.elim⟩ ?_
      rintro _ ⟨e, hadd, _, hno⟩
      cases e with
      | past _ => exact False.elim (hno trivial)
      | claim b => exact Sure.hit fun hpy => hpy b hadd.2.2
      | deliver _ => exact False.elim (deliver_requires hadd)
    · exact Sure.hit hp

/-- If pledge `a` is compatible with every historical event, the one-state controller always
choosing `a` serves `complete` under any routing `r`. -/
theorem always_deliver {a : A} (all : ∀ i, C a i) (r : Node I A → Option M) :
    Serves (model H C) (complete H C) (fixedMenus choose) r
      (fun (_ : M) (v : PUnit.{u+1}) => v) ⟨⟩ (fun _ => a) := by
  refine Executes.serves (goal := fun _ d => choose a d)
    (fun _ _ _ _ => Iff.rfl) ?_ (fun _ _ hd => choose_outside a hd)
  refine
    { safe := fun _ _ _ _ _ _ => trivial
      progress := ?_ }
  · intro x hx
    by_cases hu : Undone x
    · by_cases hp : Pending x
      · rcases waiting_of_pending hp with ⟨s, rfl⟩
        refine Sure.more ⟨committed H C s a, .claim a, claim_step H C s a, rfl, False.elim⟩ ?_
        rintro _ ⟨e, hadd, hch, hno⟩
        cases e with
        | past _ => exact False.elim (hno trivial)
        | claim b =>
          cases hch
          rw [same_add hadd (claim_step H C s a)]
          exact sure_committed all s
        | deliver _ => exact False.elim (deliver_requires hadd)
      · rcases committed_of_not_pending hp hu with ⟨s, b, rfl⟩
        have hba : b = a := only_claim hx b rfl
        cases hba
        exact sure_committed all s
    · exact Sure.hit hu

/-- Under `Uniform C`, `openNow` admits finite-state live service under any routing `r`. -/
theorem finite_open (uC : Uniform C) (r : Node I A → Option M) :
    FiniteService (model H C) (openNow H C) (fixedMenus choose) r := by
  rcases uC with ⟨a, all⟩
  exact ⟨PUnit.{u+1}, fun _ v => v, ⟨⟩, fun _ => a,
    ⟨[⟨⟩], fun x _ => by cases x; exact List.Mem.head _⟩,
    always_open all r⟩

/-- Under `Uniform C`, `complete` admits finite-state live service under any routing `r`. -/
theorem finite_complete (uC : Uniform C) (r : Node I A → Option M) :
    FiniteService (model H C) (complete H C) (fixedMenus choose) r := by
  rcases uC with ⟨a, all⟩
  exact ⟨PUnit.{u+1}, fun _ v => v, ⟨⟩, fun _ => a,
    ⟨[⟨⟩], fun x _ => by cases x; exact List.Mem.head _⟩,
    always_deliver all r⟩

end Intrinsic.Repair.Receipt.Pledge
