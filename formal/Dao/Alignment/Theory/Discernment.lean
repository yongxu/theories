import Dao.Alignment.Theory.DistinctionGenesis

set_option genInjectivity false

/-!
# Which experiments remain possible after acting?

A total deterministic step and a reading at each state. Two possible states
are compared after a common history. A policy may branch on every new reading.
The whole record counts, including readings before a later merger of states.

**Main theorem.** `preservesIff`: suppose equality of readings is decidable. The following are
equivalent. (1) No action makes two distinguishable states indistinguishable while they still read
alike. (2) For every finite list of distinguishable pairs and after every action sequence, one
further sequence gives different records on every pair in the list.
`blindByIffAdaptive`: within the same budget, adaptive policies separate no more pairs than fixed
sequences. `incompatible`: in a small example, either of two alternatives can be told from silence,
but no single policy tells both.
-/

namespace Dao.Alignment.Discernment

open Dao.Core.Kernel.Continuation
open Dao.Alignment.Theory.DistinctionGenesis

universe u v w
variable {S : Type u} {A : Type v} {O : Type w}
  (step : S → A → S) (obs : S → O)

/-- All terminal readings agree through a budget of n actions, including zero. -/
def BlindBy (n : Nat) (x y : S) : Prop :=
  ∀ word : List A, word.length ≤ n → obs (word.foldl step x) = obs (word.foldl step y)

def Blind (x y : S) : Prop :=
  Same step (fun o s => obs s = o) x y

/-- A predetermined sequence in the original policy language. -/
def fixed : List A → AdaptivePolicy A O
  | [] => .stop
  | a :: w => .act a fun _ => fixed w

abbrev record (w : List A) := runObsTrace step obs (fixed w)

private theorem firstReading {x y : S} (w : List A)
    (h : record step obs w x = record step obs w y) : obs x = obs y := by
  cases w <;> exact (List.cons.inj h).1

private theorem recordFacts (w : List A) (x y : S) :
    (record step obs w x).length = w.length + 1 ∧
    (record step obs w x = record step obs w y →
      obs (w.foldl step x) = obs (w.foldl step y)) := by
  induction w generalizing x y with
  | nil => exact ⟨rfl, firstReading step obs []⟩
  | cons a w ih =>
    have h := ih (step x a) (step y a)
    exact ⟨congrArg Nat.succ h.1, fun e => h.2 (List.cons.inj e).2⟩

/-- Unroll just the branch taken from x. Every rival that matches its
readings under the fixed actions follows that same branch adaptively. -/
theorem unroll (π : AdaptivePolicy A O) (x : S) :
    ∃ w : List A, (runObsTrace step obs π x).length = w.length + 1 ∧
      ∀ y, record step obs w x = record step obs w y →
        runObsTrace step obs π x = runObsTrace step obs π y := by
  induction π generalizing x with
  | stop => exact ⟨[], rfl, fun _ e => e⟩
  | act a k ih =>
    obtain ⟨w, len, agree⟩ := ih (obs (step x a)) (step x a)
    refine ⟨a :: w, congrArg Nat.succ len, ?_⟩
    intro y h
    have tail : record step obs w (step x a) = record step obs w (step y a) :=
      (List.cons.inj h).2
    have next := firstReading step obs w tail
    have rest := agree (step y a) tail
    change obs x :: runObsTrace step obs (k (obs (step x a))) (step x a) =
      obs y :: runObsTrace step obs (k (obs (step y a))) (step y a)
    rw [← next, rest, firstReading step obs (a :: w) h]

private theorem consEq {a b : O} {x y : List O} (h : a = b) (t : x = y) :
    a :: x = b :: y := congr (congrArg List.cons h) t

private theorem wordAgree (w : List A) (x y : S)
    (h : BlindBy step obs w.length x y) : record step obs w x = record step obs w y := by
  induction w generalizing x y with
  | nil => exact congrArg (fun o => [o]) (h [] (Nat.zero_le _))
  | cons a w ih =>
    exact consEq (h [] (Nat.zero_le _))
      (ih (step x a) (step y a) (fun v hv => h (a :: v) (Nat.succ_le_succ hv)))

/-- A bound on the first run suffices. If the second run were to take a
different branch, a reading would already have differed. -/
theorem blindByIffAdaptive (n : Nat) (x y : S) :
    BlindBy step obs n x y ↔ ∀ π : AdaptivePolicy A O,
      (runObsTrace step obs π x).length ≤ n + 1 →
        runObsTrace step obs π x = runObsTrace step obs π y := by
  constructor
  · intro h π bound
    obtain ⟨w, len, agree⟩ := unroll step obs π x
    rw [len] at bound
    exact agree y (wordAgree step obs w x y
      (fun v hv => h v (Nat.le_trans hv (Nat.le_of_succ_le_succ bound))))
  · intro h w hw
    have e := recordFacts step obs w x y
    exact e.2 (h (fixed w) (Nat.le_trans (Nat.le_of_eq e.1) (Nat.succ_le_succ hw)))

theorem blindIffAdaptive (x y : S) :
    Blind step obs x y ↔ ∀ π : AdaptivePolicy A O,
      runObsTrace step obs π x = runObsTrace step obs π y := by
  constructor
  · intro h π
    apply (blindByIffAdaptive step obs (runObsTrace step obs π x).length x y).mp _
      π (Nat.le_succ _)
    intro w _
    exact (h (w, obs (w.foldl step y))).mpr rfl
  · rintro h ⟨w, o⟩
    have e := (recordFacts step obs w x y).2 (h (fixed w))
    exact ⟨fun hx => e.symm.trans hx, fun hy => e.trans hy⟩

/-- If we commit to a first action, having the same complete record for
every continuation requires both agreement now and blindness afterwards.
Blindness of the successors alone cannot erase a previous observation. -/
theorem afterActIff (x y : S) (a : A) :
    (∀ k : O → AdaptivePolicy A O,
      runObsTrace step obs (.act a k) x = runObsTrace step obs (.act a k) y) ↔
      obs x = obs y ∧ Blind step obs (step x a) (step y a) := by
  constructor
  · intro h
    exact ⟨(List.cons.inj (h (fun _ => .stop))).1,
      (blindIffAdaptive step obs _ _).mpr (fun π => (List.cons.inj (h (fun _ => π))).2)⟩
  · rintro ⟨now, h⟩ k
    have next : obs (step x a) = obs (step y a) := (sameNow h _).mpr rfl
    have tail := (blindIffAdaptive step obs _ _).mp h (k (obs (step x a)))
    change obs x :: runObsTrace step obs (k (obs (step x a))) (step x a) =
      obs y :: runObsTrace step obs (k (obs (step y a))) (step y a)
    rw [← next, now, tail]

/-- Positive witnesses, without inferring existence from a negated universal. -/
def Distinguishable (x y : S) : Prop :=
  ∃ π : AdaptivePolicy A O, runObsTrace step obs π x ≠ runObsTrace step obs π y

/-- Once a difference is recorded, the rest of the experiment may destroy
it in the physical states without destroying it in the record. -/
private theorem recordPrefix {x y : S} (w v : List A)
    (h : record step obs (w ++ v) x = record step obs (w ++ v) y) :
    record step obs w x = record step obs w y := by
  induction w generalizing x y with
  | nil => exact congrArg (fun o => [o]) (firstReading step obs v h)
  | cons a w ih =>
    exact consEq (firstReading step obs ((a :: w) ++ v) h)
      (ih (List.cons.inj h).2)

/-- Only pairs whose readings have not already separated need protection. -/
def Preserves : Prop :=
  ∀ x y a, obs x = obs y → Distinguishable step obs x y →
    Distinguishable step obs (step x a) (step y a)

private theorem extend [DecidableEq O] (keep : Preserves step obs)
    (x y : S) (d : Distinguishable step obs x y) (w : List A) :
    ∃ v : List A, record step obs (w ++ v) x ≠ record step obs (w ++ v) y := by
  induction w generalizing x y with
  | nil =>
    obtain ⟨π, split⟩ := d
    obtain ⟨v, _, agree⟩ := unroll step obs π x
    exact ⟨v, fun h => split (agree y h)⟩
  | cons a w ih =>
    by_cases now : obs x = obs y
    · obtain ⟨v, split⟩ := ih _ _ (keep x y a now d)
      exact ⟨v, fun h => split (List.cons.inj h).2⟩
    · exact ⟨[], fun h => now (firstReading step obs ((a :: w) ++ []) h)⟩

/-- One-step preservation is exact for a common experiment *after every
prefix*. There is no reset, no bound on the suffix, and no knowledge of
the actual pair when running it. Finiteness applies to the list of pairs,
not to the space of states, readings, or actions. -/
theorem preservesIff [DecidableEq O] :
    Preserves step obs ↔
      ∀ pairs : List (S × S), (∀ p ∈ pairs, Distinguishable step obs p.1 p.2) →
        ∀ w : List A, ∃ v : List A, ∀ p ∈ pairs,
          record step obs (w ++ v) p.1 ≠ record step obs (w ++ v) p.2 := by
  constructor
  · intro keep pairs
    induction pairs with
    | nil => exact fun _ _ => ⟨[], fun _ h => nomatch h⟩
    | cons p ps ih =>
      intro ready w
      obtain ⟨u, apart⟩ := extend step obs keep p.1 p.2 (ready p (.head _)) w
      obtain ⟨v, rest⟩ := ih (fun t ht => ready t (.tail _ ht)) (w ++ u)
      refine ⟨u ++ v, ?_⟩
      rw [← Dao.Core.Kernel.Arithmetic.appendAssoc]
      intro t ht
      cases ht with
      | head => exact fun h => apart (recordPrefix step obs (w ++ u) v h)
      | tail _ ht => exact rest t ht
  · intro all x y a now d
    have ready : ∀ p ∈ [(x, y)], Distinguishable step obs p.1 p.2 := by
      intro p hp
      cases hp with
      | head => exact d
      | tail _ h => nomatch h
    obtain ⟨v, apart⟩ := all [(x, y)] ready [a]
    exact ⟨fixed v, fun h => apart (x, y) (.head _) (consEq now h)⟩

/-! A last fee can test either of two routes, with at most one working.
After paying, only the receipt remains visible. This isolates the budget
assumption, without modelling earlier payments or the meaning of a reply. -/
namespace LastFee

abbrev State := Option Bool ⊕ Bool

def pay : State → Bool → State
  | .inl none, _ => .inr false
  | .inl (some live), route => .inr (live == route)
  | .inr received, _ => .inr received

def read : State → Bool
  | .inl _ => false
  | .inr received => received

/-- Both alternatives can be told apart from silence, but no adaptive
experiment can tell *both* apart from silence without a fresh fee. -/
theorem incompatible :
    let x : State := .inl none
    let y : State := .inl (some false)
    let z : State := .inl (some true)
    Distinguishable pay read x y ∧ Distinguishable pay read x z ∧
      ∀ π, runObsTrace pay read π x = runObsTrace pay read π y ∨
           runObsTrace pay read π x = runObsTrace pay read π z := by
  refine ⟨⟨fixed [false], ?_⟩, ⟨fixed [true], ?_⟩, ?_⟩
  · intro h
    exact Bool.noConfusion (firstReading pay read [] (List.cons.inj h).2)
  · intro h
    exact Bool.noConfusion (firstReading pay read [] (List.cons.inj h).2)
  · intro π
    cases π with
    | stop => exact .inl rfl
    | act a _ =>
      cases a with
      | false => exact .inr rfl
      | true => exact .inl rfl

end LastFee
end Dao.Alignment.Discernment
