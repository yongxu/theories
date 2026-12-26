import Dao.Alignment.Theory.InquiryBoundary
import Dao.Core.Kernel.FiniteResponse

set_option genInjectivity false
set_option autoImplicit false

/-!
# Acting without settling which account applies

**Main theorem.** `choiceIff`: A questioning process can reach a row-ready state from a live hypothesis list if and only if the recursive separation criterion holds.

A row describes a possible situation, including any standard we undertake
to respect there. A question may have several possible replies in a row.
An empty list means the experiment is unavailable there. Silence, if
possible, must be an explicit reply. A move must be available in every
remaining row. The final act need only work, not identify the row.

Questions are repeatable, leave the hidden row fixed, and cost one round.
Every listed reply may recur. No independence, frequencies or common
scores are assumed. Consumable experiments need a different process.
-/

namespace Dao.Alignment.ContextualChoice

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Arithmetic (itePos' iteNeg')
open Dao.Core.Kernel.FiniteResponse (findOrRefute decideMember)
open Dao.Alignment.LastChance Dao.Alignment.InquiryBoundary

universe u v w z
variable {H : Type u} {Q : Type v} {R : Type w} {A : Type z}

structure Table (H : Type u) (Q : Type v) (R : Type w) (A : Type z) where
  replies : H → Q → List R
  works : H → A → Prop

variable (T : Table H Q R A)

def Ready (xs : List H) : Prop :=
  ∃ a, ∀ h ∈ xs, T.works h a

def Available (xs : List H) (q : Q) : Prop :=
  ∀ h ∈ xs, ∃ r, r ∈ T.replies h q

def Shared (xs : List H) (q : Q) : Prop :=
  ∃ r, ∀ h ∈ xs, r ∈ T.replies h q

def Inside (ys xs : List H) : Prop := ∀ h ∈ ys, h ∈ xs
def Live (xs : List H) : Prop := ∃ h, h ∈ xs

/-- Every nonempty group without a common act has an available
question with no single reply compatible with the entire group. -/
def Criterion (xs : List H) : Prop :=
  ∀ ys, Inside ys xs → Live ys →
    Ready T ys ∨ ∃ q, Available T ys q ∧ ¬ Shared T ys q

variable [DecidableEq R]
attribute [local instance high] decideMember

def receive (q : Q) (r : R) (xs : List H) : List H :=
  xs.foldr (fun h rest => if r ∈ T.replies h q then h :: rest else rest) []

theorem survivor (q : Q) (r : R) (xs : List H) (h : H) :
    h ∈ receive T q r xs ↔ h ∈ xs ∧ r ∈ T.replies h q := by
  induction xs with
  | nil => exact ⟨(fun m => nomatch m), fun v => nomatch v.1⟩
  | cons k ks ih =>
    change h ∈ (if r ∈ T.replies k q then k :: receive T q r ks else receive T q r ks) ↔ _
    by_cases hr : r ∈ T.replies k q
    · rw [itePos' hr]
      constructor
      · intro m
        cases m with
        | head => exact ⟨.head _, hr⟩
        | tail _ t => exact ⟨.tail _ (ih.mp t).1, (ih.mp t).2⟩
      · rintro ⟨m,e⟩
        cases m with
        | head => exact .head _
        | tail _ t => exact .tail _ (ih.mpr ⟨t,e⟩)
    · rw [iteNeg' hr]
      refine ⟨fun m => ⟨.tail _ (ih.mp m).1, (ih.mp m).2⟩, ?_⟩
      rintro ⟨m,e⟩
      cases m with
      | head => exact False.elim (hr e)
      | tail _ t => exact ih.mpr ⟨t,e⟩

def process : Process (List H) Q where
  step xs q ys := Available T xs q ∧ Live ys ∧ ∃ r, ys = receive T q r xs

/-- Search only one row's replies. Neither rows nor questions require
decidable equality. -/
def sharedTest (xs : List H) (live : Live xs) (q : Q) : Decidable (Shared T xs q) :=
  match xs with
  | [] => False.elim (by obtain ⟨_,m⟩ := live; cases m)
  | h :: hs =>
    letI test (r : R) : Decidable (∀ k ∈ hs, r ∈ T.replies k q) :=
      match findOrRefute (fun k => r ∉ T.replies k q) hs with
      | .inl miss => .isFalse (fun all => miss.property.2 (all _ miss.property.1))
      | .inr yes => .isTrue (fun k m =>
          if e : r ∈ T.replies k q then e else False.elim (yes.down k m e))
    match findOrRefute (fun r => ∀ k ∈ hs, r ∈ T.replies k q) (T.replies h q) with
    | .inl hit => .isTrue ⟨hit.val, by
        intro k m
        cases m with
        | head => exact hit.property.1
        | tail _ t => exact hit.property.2 k t⟩
    | .inr no => .isFalse fun ⟨r,all⟩ =>
        no.down r (all h (.head _)) (fun k m => all k (.tail _ m))

/-- Follow a common reply for as long as it exists. The entire group
survives. A guaranteed resolution must eventually split it or serve it. -/
theorem necessary (xs : List H) (ok : Reaches (process T) (Ready T) xs) :
    Criterion T xs := by
  refine ok (Criterion T) ?_
  intro zs step ys inc live
  cases step with
  | inl ready =>
    obtain ⟨a, good⟩ := ready
    exact .inl ⟨a, fun h m => good h (inc h m)⟩
  | inr ask =>
    obtain ⟨q, ⟨_, allowed, _⟩, next⟩ := ask
    cases sharedTest T ys live q with
    | isFalse no => exact .inr ⟨q, fun h m => allowed h (inc h m), no⟩
    | isTrue yes =>
      obtain ⟨r, all⟩ := yes
      have keep : Inside ys (receive T q r zs) :=
        fun h m => (survivor T q r zs h).mpr ⟨inc h m, all h m⟩
      obtain ⟨b, mb⟩ := live
      exact next _ ⟨allowed, ⟨b, keep b mb⟩, r, rfl⟩ ys keep ⟨b, mb⟩

private theorem count (q : Q) (r : R) (xs : List H) :
    (receive T q r xs).length ≤ xs.length ∧
    ((receive T q r xs).length = xs.length → ∀ h ∈ xs, r ∈ T.replies h q) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl 0, fun _ _ m => nomatch m⟩
  | cons k ks ih =>
    have unfoldStep : receive T q r (k :: ks) =
        if r ∈ T.replies k q then k :: receive T q r ks else receive T q r ks := rfl
    rw [unfoldStep]
    by_cases hr : r ∈ T.replies k q
    · rw [itePos' hr]
      refine ⟨Nat.succ_le_succ ih.1, ?_⟩
      intro eq h m
      cases m with
      | head => exact hr
      | tail _ t => exact ih.2 (Nat.succ.inj eq) h t
    · rw [iteNeg' hr]
      exact ⟨Nat.le.step ih.1, fun eq => False.elim (Nat.ne_of_lt (Nat.lt_succ_of_le ih.1) eq)⟩

theorem shrinks {q : Q} {xs : List H} (split : ¬ Shared T xs q) (r : R) :
    (receive T q r xs).length < xs.length :=
  Nat.lt_of_le_of_ne (count T q r xs).1 (fun eq => split ⟨r,(count T q r xs).2 eq⟩)

private theorem bySize (xs : List H) (test : Criterion T xs) (n : Nat) :
    ∀ ys, Inside ys xs → Live ys → ys.length ≤ n + 1 → within (process T) (Ready T) n ys := by
  induction n with
  | zero =>
    intro ys sub live bound
    cases test ys sub live with
    | inl done => exact done
    | inr ask =>
      obtain ⟨q,allow,no⟩ := ask
      obtain ⟨h,m⟩ := live
      obtain ⟨r,hr⟩ := allow h m
      have short := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (shrinks T no r) bound)
      have mem := (survivor T q r ys h).mpr ⟨m,hr⟩
      cases e : receive T q r ys with
      | nil => rw [e] at mem; cases mem
      | cons _ _ => rw [e] at short; exact False.elim (Nat.not_succ_le_zero _ short)
  | succ n ih =>
    intro ys sub live bound
    cases test ys sub live with
    | inl done => exact .inl done
    | inr ask =>
      obtain ⟨q,allow,no⟩ := ask
      obtain ⟨h,m⟩ := live
      obtain ⟨r,hr⟩ := allow h m
      refine .inr ⟨q, ⟨_, allow, ⟨h, (survivor T q r ys h).mpr ⟨m,hr⟩⟩, r, rfl⟩, ?_⟩
      rintro _ ⟨_, present, s, rfl⟩
      exact ih _ (fun k mk => sub k ((survivor T q s ys k).mp mk).1) present
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (shrinks T no s) bound))

theorem bounded (xs : List H) (live : Live xs) (test : Criterion T xs) :
    within (process T) (Ready T) (xs.length - 1) xs := by
  apply bySize T xs test _ xs (fun _ h => h) live
  cases xs.length with
  | zero => exact Nat.zero_le _
  | succ _ => exact Nat.le_refl _

theorem choiceIff (xs : List H) (live : Live xs) :
    Reaches (process T) (Ready T) xs ↔ Criterion T xs :=
  ⟨necessary T xs, fun test => reachesOfWithin (bounded T xs live test)⟩

/-- Even unboundedly many questions cannot relax the final requirement
if each available question has a possible reply shared by the group. -/
theorem sharedIff (xs : List H) (live : Live xs)
    (overlap : ∀ q, Available T xs q → Shared T xs q) :
    Reaches (process T) (Ready T) xs ↔ Ready T xs := by
  constructor
  · intro ok
    cases necessary T xs ok xs (fun _ h => h) live with
    | inl ready => exact ready
    | inr ask =>
      obtain ⟨q, legal, no⟩ := ask
      exact False.elim (no (overlap q legal))
  · exact fun ready => reachesOfWithin (n := 0) ready

/-! ## Three ways to teach the next lesson

One format is unusable. A learner can demonstrate any one they can use.
The transfer to the next exercise is an explicit assumption. No one
demonstration identifies which other format would fail.
-/

namespace Lesson

inductive Format where
  | diagram | words | symbols
  deriving DecidableEq

open Format

def rows := [diagram, words, symbols]

def showOne : Format → List (Option Format)
  | diagram => [some words, some symbols]
  | words => [some symbols, some diagram]
  | symbols => [some diagram, some words]

def replies (mayDecline : Bool) (h : Format) (_ : Unit) :=
  if mayDecline then none :: showOne h else showOne h

def teach (mayDecline : Bool) : Table Format Unit (Option Format) Format :=
  ⟨replies mayDecline, fun h a => a ≠ h⟩

theorem allRows (h : Format) : h ∈ rows := by cases h <;> decide

theorem noFixedChoice (b : Bool) : ¬ Ready (teach b) rows := by
  rintro ⟨a, works⟩
  exact works a (allRows a) rfl

private theorem usable {h a : Format} (ok : some a ∈ showOne h) : a ≠ h := by
  intro e
  subst a
  cases h <;> revert ok <;> decide

private theorem noBlank (h : Format) : none ∉ showOne h := by cases h <;> decide

theorem oneSuffices : within (process (teach false)) (Ready (teach false)) 1 rows := by
  have legal : Available (teach false) rows () := by
    intro h _
    cases h with
    | diagram => exact ⟨some words, .head _⟩
    | words => exact ⟨some symbols, .head _⟩
    | symbols => exact ⟨some diagram, .head _⟩
  refine .inr ⟨(), ⟨_, legal, ⟨diagram, (survivor _ () (some words) rows diagram).mpr
    ⟨allRows _, .head _⟩⟩, some words, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨h,m⟩, r, rfl⟩
  cases r with
  | none => exact False.elim (noBlank h ((survivor _ _ _ _ _).mp m).2)
  | some a =>
    exact ⟨a, fun k mk => usable ((survivor (teach false) () (some a) rows k).mp mk).2⟩

/-- Allowing the very same demonstrations but requiring identification
makes a guarantee impossible. Both remaining rows can keep using symbols. -/
def identify : Table Format Unit (Option Format) Format :=
  ⟨replies false, fun h a => a = h⟩

theorem identityUnresolved : ¬ Reaches (process identify) (Ready identify) rows := by
  intro ok
  have inc : Inside [diagram,words] rows := by
    intro h _
    exact allRows h
  cases necessary identify rows ok _ inc ⟨diagram, .head _⟩ with
  | inl h =>
    obtain ⟨a,ha⟩ := h
    have e : diagram = words := (ha diagram (.head _)).symm.trans (ha words (.tail _ (.head _)))
    cases e
  | inr h =>
    obtain ⟨q,_,no⟩ := h
    apply no
    refine ⟨some symbols, ?_⟩
    intro k m
    cases m with
    | head => exact .tail _ (.head _)
    | tail _ mt =>
      cases mt with
      | head => exact .head _
      | tail _ rest => nomatch rest

theorem silenceChangesGuarantee :
    ¬ Reaches (process (teach true)) (Ready (teach true)) rows := by
  intro ok
  exact noFixedChoice true ((sharedIff (teach true) rows ⟨diagram, allRows _⟩
    (fun _ _ => ⟨none, fun _ _ => .head _⟩)).mp ok)

/-- Even perfect reports about a fixed past are insufficient if any
format might fail next, regardless of that past. -/
theorem noTransfer (past : Q → List R) :
    let next : Table Format Q R Format :=
      ⟨fun _ => past, fun h a => a ≠ h⟩
    ¬ Reaches (process next) (Ready next) rows := by
  intro next ok
  apply noFixedChoice false
  refine (sharedIff next rows ⟨diagram, allRows _⟩ ?_).mp ok
  intro q allow
  obtain ⟨r, hr⟩ := allow diagram (allRows _)
  exact ⟨r, fun _ _ => hr⟩

end Lesson

end Dao.Alignment.ContextualChoice
