import Inheritance

/-! The space of questions need not already be a list.
    A reference receipt may certify a right to act, an admissible record,
    or one of several acceptable, privacy-respecting accounts. A new
    judgment may be any total use of such a receipt after the experiment.
    If a judgment requires more action, account for that in the relation
    on the terminal state, not by assuming a free continuation. -/
set_option autoImplicit false
namespace Participation.Unasked
open GeneralInquiry Generative Dao.Core.Observation
variable {S A O E R M : Type} {n : Nat}

/-- Reuse a policy, including its branch structure and stopping time. -/
def translate (f : E → R) : {k : Nat} → Plan A E O k → Plan A R O k
  | _, .unavailable => .unavailable
  | _, .stop e => .stop (f e)
  | _, .probe a next => .probe a fun o => translate f (next o)

variable (P : Process S A) (safe : S → A → S → Prop)
    (see : S → A → S → O) (receipt : S → E → Prop) (B : S → Prop)
    (message : S → M)

/-- The premise holds at actual terminal states, after any time/money
    spent obtaining the evidence. It cannot restore an expired power. -/
def Use (accept : S → R → Prop) :=
  ∃ f : E → R, ∀ s e, receipt s e → accept s (f e)

theorem applyUse {accept : S → R → Prop} {f : E → R}
    (implements : ∀ s e, receipt s e → accept s (f e))
    {p : Plan A E O n} {s : S} (ok : Works P safe see receipt p s) :
    Works P safe see accept (translate f p) s := by
  induction p generalizing s with
  | unavailable => exact False.elim ok
  | stop e => exact implements s e ok
  | probe a next ih =>
    exact ⟨ok.1,fun t step => ⟨(ok.2 t step).1,ih _ ((ok.2 t step).2)⟩⟩

def CanDo (goal : S → R → Prop) (limit : Nat) :=
  Response.Shared B message
    (fun s (p : Plan A R O limit) => Works P safe see goal p s)

/-- This class is allowed to include the right to ask for the record
    itself. Otherwise the reverse implication need not hold. No assumption
    of finite states, finite possible requests or a deterministic law. -/
theorem unasked (limit : Nat) :
    CanDo P safe see B message receipt limit ↔
    ∀ (Y : Type) (goal : S → Y → Prop), Use receipt goal →
      CanDo P safe see B message goal limit := by
  constructor
  · rintro ⟨plan,yes⟩ Y goal ⟨f,legal⟩
    exact ⟨fun w => translate f (plan w),fun s h =>
      applyUse P safe see receipt legal (yes s h)⟩
  · intro all
    exact all E receipt ⟨id,fun _ _ h => h⟩

/-- Monotonicity in the actual source set, needed when an overlooked
    affected party or a new possible history enters. -/
theorem restrict {B' : S → Prop} (inc : ∀ s, B s → B' s)
    (goal : S → R → Prop) (limit : Nat)
    (wide : CanDo P safe see B' message goal limit) :
    CanDo P safe see B message goal limit := by
  obtain ⟨p,h⟩ := wide
  exact ⟨p,fun s b => h s (inc s b)⟩

/-- Every binary question about a three-valued item is answerable
    with one equality check, but a copy of the item cannot be returned.
    The check may be chosen AFTER seeing the binary question. -/
def binary (q : Fin 3 → Bool) :=
  ∃ a : Fin 3, ∃ y z : Bool, ∀ i : Fin 3, (if i = a then y else z) = q i

theorem everyBit (q : Fin 3 → Bool) : binary q := by
  have all : ∀ x y z : Bool, ∃ a : Fin 3, ∃ b c : Bool, ∀ i : Fin 3,
      (if i = a then b else c) = (if i = 0 then x else if i = 1 then y else z) := by decide
  obtain ⟨a,b,c,h⟩ := all (q 0) (q 1) (q 2)
  refine ⟨a,b,c,fun i => (h i).trans ?_⟩
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := (show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) i
  rcases cases3 with rfl|rfl|rfl <;> simp

theorem notRecord :
    ¬ ∃ a b c : Fin 3, ∀ i : Fin 3, (if i = a then b else c) = i := by decide

/-- There is no prediction of all extensions from a merged record.
    Exhibiting one compatible *new* yes/no stake is enough. -/
theorem freshSplit {s t : S} (bs : B s) (bt : B t) (h : message s = message t)
    (different : s ≠ t) :
    ∃ concern : S → Prop, ¬ Response.Shared B message
      (fun u (answer : Bool) => answer = true ↔ concern u) := by
  refine ⟨(· = s),?_⟩
  exact Response.conflict bs bt h (fun _ a b => different (b.mp (a.mpr rfl)).symm)

/-- The coarsest extra distinctions needed when a new use of the
    record is admitted. Compare partitions by their equality tests.
    No requirement to reconstruct a hidden state, only the licensed view. -/
theorem leastRepair {D Z : Type} (old : S → M) (view : S → D) (proposed : S → Z) :
    (∀ s t, proposed s = proposed t → (old s,view s) = (old t,view t)) ↔
    (∀ s t, proposed s = proposed t → old s = old t) ∧
    ExactSummary (fun q : D → Prop => fun s => q (view s)) proposed := by
  rw [exactSummaryIffFibers]
  constructor
  · intro h
    refine ⟨fun s t eq => congrArg Prod.fst (h s t eq),fun s t e q => ?_⟩
    have d : view s = view t := congrArg Prod.snd (h s t e)
    exact iff_of_eq (congrArg q d)
  · rintro ⟨orig,all⟩ s t e
    have d : view s = view t := (all s t e (fun x => view s = x)).mp rfl
    rw [orig s t e,d]

open Inquiry

variable {I J K L : Type} [DecidableEq I] [DecidableEq K] [DecidableEq L]
    [DecidableEq O] [DecidableEq M]

/-- At planning time, a single reference menu can protect every
    subsequent use, without enumerating those uses. The initial action
    tree is chosen before the use, as in the finite theorem. -/
theorem protectUnlisted (X : Menu I J K L) (initial : List I)
    (give : I × K → List S) (Y : Menu S A E O) (k depth : Nat)
    (orig : X.covers) (full : Y.covers) :
    preserve X initial give (fun _ : Unit => Y) message k [()] depth ↔
    ∃ p : Plan J K L depth, Delivered X initial p give ∧
    ∀ (Z : Type) (goal : S → Z → Prop), Use (fun s e => Y.accept s e) goal →
      CanDo Y.law (fun s a t => Y.safe s a t) Y.read
        (fun s => s ∈ successors X initial p give) message goal k := by
  rw [preserveIff _ _ _ _ _ _ _ orig (by simp) (fun _ => full)]
  apply exists_congr
  intro p
  rw [concreteIff]
  refine and_congr_right fun _ => ?_
  rw [← unasked]
  exact ⟨fun h => h (),fun h _ => h⟩

end Participation.Unasked
