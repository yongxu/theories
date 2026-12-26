import Dao.Core.Kernel.Continuation

set_option genInjectivity false
set_option autoImplicit false

/-!
# When can a signal change what a receiver eventually does?

**Main theorem.** `sameIffEveryReceiver`: Two sender states are observationally equivalent if and only if no deterministic receiver script can ever trigger different interventions from them.

A sender emits from private state and updates on a reply. A deterministic receiver
sees the emission and its own state. We observe only whether it ever initiates an
intervention. The receiver family matters: it includes the ability to send any
finite script of replies, then test one signal. No benefit of intervening or
origin of the receiver's rule is assumed or inferred.
-/

namespace Dao.Alignment.Theory.SignalResponse

open Dao.Core.Kernel.Continuation

variable {S Signal Reply E : Type}

/-- The receiver stops with or without intervening, or replies and changes state. -/
inductive Response (Reply E : Type) where
  | stop (intervene : Bool)
  | reply (message : Reply) (next : E)

/-- A round starts with the sender's emission. Both private states can change
before the next round, each through the other party's message alone. -/
def firedBy (step : S → Reply → S) (emit : S → Signal)
    (receive : E → Signal → Response Reply E) : Nat → S → E → Bool
  | 0, _, _ => false
  | n + 1, s, e =>
    match receive e (emit s) with
    | .stop b => b
    | .reply a e' => firedBy step emit receive n (step s a) e'

def Fires (step : S → Reply → S) (emit : S → Signal)
    (receive : E → Signal → Response Reply E) (s : S) (e : E) : Prop :=
  ∃ n, firedBy step emit receive n s e = true

/-- Open-loop agreement preserves even the deadline of a feedback intervention.
No equality test on signals is needed in this direction. -/
theorem sameFiredBy {step : S → Reply → S} {emit : S → Signal} {s t : S}
    (h : Same step (fun a x => emit x = a) s t)
    (receive : E → Signal → Response Reply E) (n : Nat) (e : E) :
    firedBy step emit receive n s e = firedBy step emit receive n t e := by
  induction n generalizing s t e with
  | zero => rfl
  | succ n ih =>
    have eq : emit t = emit s := (sameNow h (emit s)).mp rfl
    rw [firedBy, firedBy, eq]
    cases receive e (emit s) with
    | stop => rfl
    | reply a e' => exact ih (sameStep h a) e'

private def probe [DecidableEq Signal] (target : Signal) :
    List Reply → Signal → Response Reply (List Reply)
  | [], seen => .stop (decide (seen = target))
  | a :: rest, _ => .reply a rest

private theorem probeIff [DecidableEq Signal] (step : S → Reply → S)
    (emit : S → Signal) (s : S) (word : List Reply) (a : Signal) :
    Fires step emit (probe a) s word ↔ emit (word.foldl step s) = a := by
  induction word generalizing s with
  | nil =>
    constructor
    · rintro ⟨_ | n, h⟩
      · cases h
      · exact of_decide_eq_true h
    · intro h
      exact ⟨1, decide_eq_true h⟩
  | cons r rest ih =>
    constructor
    · rintro ⟨_ | n, h⟩
      · cases h
      · exact (ih (step s r)).mp ⟨n, h⟩
    · intro h
      obtain ⟨n, hn⟩ := (ih (step s r)).mpr h
      exact ⟨n + 1, hn⟩

/-- To recover agreement on every scripted reply sequence it suffices to
compare eventual intervention in every receiver, without comparing times,
reply histories, or private states. -/
theorem sameIffEveryReceiver [DecidableEq Signal] (step : S → Reply → S)
    (emit : S → Signal) (s t : S) :
    Same step (fun a x => emit x = a) s t ↔
      ∀ (E : Type) (receive : E → Signal → Response Reply E) (e : E),
        Fires step emit receive s e ↔ Fires step emit receive t e := by
  constructor
  · intro h E receive e
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, (sameFiredBy h receive n e).symm.trans hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, (sameFiredBy h receive n e).trans hn⟩
  · rintro h ⟨word, a⟩
    exact (probeIff step emit s word a).symm.trans
      ((h _ (probe a) word).trans (probeIff step emit t word a))

namespace Incident

inductive State where
  | minor | major | fixed | muted

open State

def report : State → Bool
  | minor | major => true
  | fixed | muted => false

/-- Routine handling fixes a minor fault. On a major fault it closes the
reporting channel unless a follow-up was requested. -/
def handle : State → Bool → State
  | minor, _ => fixed
  | major, true => major
  | major, false => muted
  | fixed, _ => fixed
  | muted, _ => muted

/-- Escalate a repeated report. The first reply determines whether to follow up. -/
def desk (followUp : Bool) : Bool → Bool → Response Bool Bool
  | _, false => .reply false false
  | false, true => .reply followUp true
  | true, true => .stop true

/-- After routine closure, even arbitrary further replies cannot distinguish a
repair from lost reporting. A follow-up at the first report can still do so. -/
theorem silenceAfterClosure :
    report minor = true ∧ report major = true ∧
    desk false false (report major) = .reply false true ∧
    (∀ w : List Bool, w.foldl handle (handle minor false) = fixed ∧
      w.foldl handle (handle major false) = muted) ∧
    report fixed = false ∧ report muted = false ∧ fixed ≠ muted ∧
    (∀ n, firedBy handle report (desk false) n minor false = false ∧
      firedBy handle report (desk false) n major false = false) ∧
    ¬ Fires handle report (desk true) minor false ∧
      Fires handle report (desk true) major false := by
  have quiet (b e : Bool) (n : Nat) :
      firedBy handle report (desk b) n fixed e = false ∧
      firedBy handle report (desk b) n muted e = false := by
    induction n generalizing e with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih => exact ih false
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, (fun h => State.noConfusion h), ?_, ?_, ⟨2, rfl⟩⟩
  · intro w
    induction w with
    | nil => exact ⟨rfl, rfl⟩
    | cons b w ih => exact ih
  · intro n
    cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n => exact quiet false true n
  · rintro ⟨_ | n, h⟩
    · cases h
    · exact Bool.noConfusion ((quiet true true n).1.symm.trans h)

end Incident

end Dao.Alignment.Theory.SignalResponse
