import Dao.Alignment.Theory.Discernment

set_option genInjectivity false
set_option autoImplicit false

/-!
# Can every proper subfamily be easy while the whole family is impossible?

**Main theorem.** `decidesIff`: Because querying consumes the original, an adaptive policy decides whether it was `none` on a subfamily if and only if at least one candidate is excluded.

The target is one bit about the original, whether it was `none`. Question
`i` answers yes only on `some j` with `j ≠ i`. Asking replaces the original
by that answer. Later questions return a blank, but the policy and judge
retain the entire record. Take `I = Fin (n + 1)` for n + 2 candidates.
-/

namespace Dao.Alignment.OneShotInquiry

open Dao.Alignment.Theory.DistinctionGenesis (AdaptivePolicy runObsTrace)
open Dao.Alignment.Discernment (fixed afterActIff Blind)

universe u
variable {I : Type u}

abbrev State (I : Type u) := Option I ⊕ Bool

def read : State I → Bool
  | .inl _ => false
  | .inr b => b

variable [DecidableEq I]

def step : State I → I → State I
  | .inl none, _ => .inr false
  | .inl (some j), i => .inr (if j = i then false else true)
  | .inr _, _ => .inr false

def trace (π : AdaptivePolicy I Bool) (x : Option I) : List Bool :=
  runObsTrace step read π (.inl x)

def DecidesOn (C : Option I → Prop) (π : AdaptivePolicy I Bool)
    (judge : List Bool → Bool) : Prop :=
  ∀ x, C x → judge (trace π x) = x.isNone

/-- The first question determines which rival merges with `none`.
Their readings already agreed before this action. -/
theorem missed [Nonempty I] (π : AdaptivePolicy I Bool) :
    ∃ i, trace π none = trace π (some i) := by
  cases π with
  | stop =>
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i, rfl⟩
  | act i k =>
    refine ⟨i, (afterActIff step read (.inl none) (.inl (some i)) i).mpr ⟨rfl, ?_⟩ k⟩
    change Blind step read (.inr false) (.inr (if i = i then false else true))
    rw [if_pos rfl]
    exact fun _ => Iff.rfl

/-- Skip the initial blank and test for a negative first answer. -/
def saysNone : List Bool → Bool
  | [] => false
  | _ :: rest =>
    match rest with
    | [] => false
    | b :: _ => !b

theorem excluding (i : I) (x : Option I) (h : x ≠ some i) :
    saysNone (trace (fixed [i]) x) = x.isNone := by
  cases x with
  | none => rfl
  | some j =>
    change Bool.not (if j = i then false else true) = false
    rw [if_neg (fun e => h (congrArg some e))]
    rfl

/-- The excluded candidate is known when planning. If it is `none`,
even the answer to the single question can be ignored. -/
theorem oneQuestion [Nonempty I] (C : Option I → Prop) (missing : ∃ x, ¬ C x) :
    ∃ (i : I) (judge : List Bool → Bool), DecidesOn C (fixed [i]) judge := by
  obtain ⟨_ | i, h⟩ := missing
  · obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨i, fun _ => false, ?_⟩
    rintro (_ | j) hx
    · exact (h hx).elim
    · rfl
  · exact ⟨i, saysNone, fun x hx => excluding i x (fun e => h (e ▸ hx))⟩

/-- Even without decidable membership, a correct adaptive procedure
exhibits an excluded candidate by its verdict on the common record. -/
theorem decidesIff [Nonempty I] (C : Option I → Prop) :
    (∃ π judge, DecidesOn C π judge) ↔ ∃ x, ¬ C x := by
  constructor
  · rintro ⟨π, judge, correct⟩
    obtain ⟨i, same⟩ := missed π
    cases verdict : judge (trace π none) with
    | false => exact ⟨none, fun h => Bool.noConfusion (verdict.symm.trans (correct none h))⟩
    | true =>
      refine ⟨some i, fun h => ?_⟩
      exact Bool.noConfusion (verdict.symm.trans ((congrArg judge same).trans (correct _ h)))
  · intro missing
    obtain ⟨i, judge, correct⟩ := oneQuestion C missing
    exact ⟨fixed [i], judge, correct⟩

/-- Both runs start from the same original value. This requires two
copies or an exact reset. Each possible mark triggers at least one yes. -/
theorem twoOriginals (i j : I) (h : i ≠ j) (x : Option I) :
    (saysNone (trace (fixed [i]) x) && saysNone (trace (fixed [j]) x)) = x.isNone := by
  cases x with
  | none => rfl
  | some k =>
    by_cases e : k = i
    · subst k
      rw [excluding j (some i) (fun eq => h (Option.some.inj eq))]
      cases saysNone (trace (fixed [i]) (some i)) <;> rfl
    · rw [excluding i (some k) (fun eq => e (Option.some.inj eq))]
      rfl

end Dao.Alignment.OneShotInquiry
