/- STATUS 2026-12-21: RETRACTED as a general identifiability result; kept as a checked
finite example.
What is proved: two hand-picked rules (4-state `phased`, 3-state `marked`) agree on every
old-wire reading after 010 (`oldWire`). After reversal, 000 separates them
(`threeZeros`). One extra old-wire 0 defeats every two-trial adaptive test
(`adaptiveTwo`). `repair` relearns for `phased` (`relearn`), and `marked` never recovers
job 0 (`noReturn`).
Mathematical kernel: exhaustive cases on a 2-bit summary of the extra run. The noisy-record
KL formula in the learning-to-change paper is not formalized here.
Idea worth keeping: probing after a shift can separate rules that no passive record before
it can. Its general form belongs to Dao.Analysis.Decision (FutureEvidence, Blackwell).
See docs/design/REDISCOVERING-CONCEPTS.zh.md#change.
-/
import Dao.Alignment.Quarantined.SwitchCapacity
import Dao.Alignment.Quarantined.HiddenWiring

set_option genInjectivity false
set_option autoImplicit false

/-!
# What can an observer learn about a change of wiring?

**Main theorem.** `oldWire`: In this finite two-rule example, both rules produce the same old-wire readings after training on 010 and any extra old-wire run.

Compare the four-state `phased` rule with a three-state rule that marks
successful contacts and never retracts a 1. After training on 010 we
allow any finite run on the original wiring. The observer may see both
output tables during this run. After reversal the observer can choose
jobs but hears only the score of each one.

For fixed initial wiring, two bits determine the four private states
of each rule after the extra run. They record whether the run contains
each kind of job. We prove this by induction before computing the scores
on the reversed wiring.
-/

namespace Dao.Alignment.Theory.ChangeEvidence

open Dao.Alignment.Quarantined.SwitchCapacity (Rule State phased)
open HiddenWiring (tool)

inductive Mark where
  | fresh | ready | written

def marked : Rule Mark where
  initial := .fresh
  out s := match s with
    | .fresh => false
    | .ready => false
    | .written => true
  update s used ok :=
    if used then match s with
    | .fresh => if ok then .ready else .fresh
    | .ready => if ok then .ready else .written
    | .written => .written
    else s
  blank := rfl
  idle _ _ := rfl
  success s used := by cases s <;> cases used <;> rfl

variable {S : Type}

/-- Retain the actual state across the switch. `extra` excludes training. -/
def old (r : Rule S) (w : Bool) (extra : List Bool) : State S :=
  extra.foldl (r.step w) (r.trained w)

def score (r : Rule S) (w : Bool) (s : State S) (x : Bool) : Bool :=
  tool w (r.tables s) x == x

/-! ## Why only four histories matter -/

private def Same (s t : State S) : Prop :=
  (∀ i, s.1 i = t.1 i) ∧ ∀ j, s.2 j = t.2 j

private theorem trans {s t u : State S} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨fun i => (a.1 i).trans (b.1 i), fun j => (a.2 j).trans (b.2 j)⟩

private theorem sameTool (r : Rule S) (w x : Bool) {s t : State S} (h : Same s t) :
    tool w (r.tables s) x = tool w (r.tables t) x := by
  change r.out (s.2 (r.out (s.1 x) ^^ w)) = r.out (t.2 (r.out (t.1 x) ^^ w))
  rw [h.1 x, h.2]

private theorem sameStep (r : Rule S) (w x : Bool) {s t : State S} (h : Same s t) :
    Same (r.step w s x) (r.step w t x) := by
  change Same (r.settle s x (r.out (s.1 x) ^^ w) (tool w (r.tables s) x == x))
    (r.settle t x (r.out (t.1 x) ^^ w) (tool w (r.tables t) x == x))
  rw [h.1 x, sameTool r w x h]
  constructor
  · intro i
    dsimp only [Rule.settle]
    rw [h.1 i]
  · intro j
    dsimp only [Rule.settle]
    rw [h.2 j]

/-- In an ordinary successful round only the two cells *used* can keep
their second bits. Job 0 uses sender 0 and receiver !w, job 1 the others. -/
private def four (w zero one : Bool) : State (Bool × Bool) :=
  (fun i => if i then (false, !zero) else (true, false),
   fun j => if j == w then (true, !zero) else (false, !one))

/-- Successful contacts accumulate marks in the two remaining fresh cells. -/
private def three (w zero one : Bool) : State Mark :=
  (fun i => if i then (if one then .ready else .fresh) else .written,
   fun j => if j == w then .written else if zero then .ready else .fresh)

private theorem history (r : Rule S) (w : Bool) (pattern : Bool → Bool → State S)
    (start : Same (r.trained w) (pattern false false))
    (next : ∀ z o x, Same (r.step w (pattern z o) x)
      (pattern (z || (x == false)) (o || (x == true))))
    (extra : List Bool) :
    Same (old r w extra) (pattern (extra.contains false) (extra.contains true)) := by
  have go (xs : List Bool) (s : State S) (z o : Bool) (h : Same s (pattern z o)) :
      Same (xs.foldl (r.step w) s)
        (pattern (z || xs.contains false) (o || xs.contains true)) := by
    induction xs generalizing s z o with
    | nil => cases z <;> cases o <;> exact h
    | cons x xs ih =>
      have tail := ih _ _ _ (trans (sameStep r w x h) (next z o x))
      have push (a b : Bool) : ((a || (x == b)) || xs.contains b) =
          (a || (x :: xs).contains b) := by
        cases a <;> cases b <;> cases x <;> rfl
      rw [push, push] at tail
      exact tail
  exact go extra _ false false start

private theorem shapes (w : Bool) (extra : List Bool) :
    Same (old phased w extra) (four w (extra.contains false) (extra.contains true)) ∧
    Same (old marked w extra) (three w (extra.contains false) (extra.contains true)) := by
  constructor
  · apply history phased w (four w) _ _ extra
    · cases w <;> exact ⟨fun i => by cases i <;> rfl, fun j => by cases j <;> rfl⟩
    · intro z o x
      cases w <;> cases z <;> cases o <;> cases x <;>
        exact ⟨fun i => by cases i <;> rfl, fun j => by cases j <;> rfl⟩
  · apply history marked w (three w) _ _ extra
    · cases w <;> exact ⟨fun i => by cases i <;> rfl, fun j => by cases j <;> rfl⟩
    · intro z o x
      cases w <;> cases z <;> cases o <;> cases x <;>
        exact ⟨fun i => by cases i <;> rfl, fun j => by cases j <;> rfl⟩

/-! ## The original wiring -/

structure Reading where
  sender : Bool × Bool
  receiver : Bool × Bool
  sent : Bool
  used : Bool
  ok : Bool

def read (r : Rule S) (w : Bool) (s : State S) (x : Bool) : Reading :=
  let p := r.tables s
  ⟨(p.1 false, p.1 true), (p.2 false, p.2 true), p.1 x, tool w p x, score r w s x⟩

def opening (r : Rule S) (w : Bool) : List Reading :=
  let s := r.step w r.start false
  [read r w r.start false, read r w s true, read r w (r.step w s true) false]

theorem sameOpening (w : Bool) : opening phased w = opening marked w := by
  cases w <;> rfl

private theorem sameRead (r : Rule S) (w x : Bool) {s t : State S} (h : Same s t) :
    read r w s x = read r w t x := by
  unfold read score
  dsimp only
  rw [sameTool r w x h]
  unfold Rule.tables
  dsimp only
  rw [h.1 false, h.1 true, h.2 false, h.2 true, h.1 x]

/-- At every prefix after 010, including the empty one, both rules
present the same two tables, send the same tray and serve either job. -/
theorem oldWire (w : Bool) (extra : List Bool) (x : Bool) :
    let answer : Reading := ⟨(true, false), (!w, w), !x, x, true⟩
    read phased w (old phased w extra) x = answer ∧
    read marked w (old marked w extra) x = answer := by
  obtain ⟨a, b⟩ := shapes w extra
  rw [sameRead phased w x a, sameRead marked w x b]
  cases w <;> cases x <;> cases extra.contains false <;> cases extra.contains true <;>
    exact ⟨rfl, rfl⟩

/-! ## Scores after reversal -/

def scores (r : Rule S) (w : Bool) (s : State S) : List Bool → List Bool
  | [] => []
  | x :: xs => score r w s x :: scores r w (r.step w s x) xs

def probe (r : Rule S) (w : Bool) (extra jobs : List Bool) : List Bool :=
  scores r (!w) (old r w extra) jobs

private theorem sameScores (r : Rule S) (w : Bool) (jobs : List Bool)
    {s t : State S} (h : Same s t) : scores r w s jobs = scores r w t jobs := by
  induction jobs generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    unfold scores score
    rw [sameTool r w x h, ih (sameStep r w x h)]

/-- First trial always fails. Changing the job on the second trial
always fails too. The remaining factors give the full four-row table. -/
theorem twoScores (w : Bool) (extra : List Bool) (x y : Bool) :
    let z := extra.contains false
    let o := extra.contains true
    probe phased w extra [x, y] = [false, (x == y) && (!z || (x && !o))] ∧
    probe marked w extra [x, y] = [false, (x == y) && x && (z || o)] := by
  obtain ⟨a, b⟩ := shapes w extra
  unfold probe
  rw [sameScores phased (!w) _ a, sameScores marked (!w) _ b]
  cases w <;> cases extra.contains false <;> cases extra.contains true <;>
    cases x <;> cases y <;> exact ⟨rfl, rfl⟩

/-- A single fixed experiment works without knowing either the original
wiring or the length and contents of the intervening successful run. -/
theorem threeZeros (w : Bool) (extra : List Bool) :
    probe phased w extra [false, false, false] = [false, !(extra.contains false), true] ∧
    probe marked w extra [false, false, false] = [false, false, false] := by
  obtain ⟨a, b⟩ := shapes w extra
  unfold probe
  rw [sameScores phased (!w) _ a, sameScores marked (!w) _ b]
  cases w <;> cases extra.contains false <;> cases extra.contains true <;> exact ⟨rfl, rfl⟩

/-- Stop after hearing the first score or choose any second job from it.
The first job and continuation can already be tailored to the entire
old-wire run. A second job starts from the state left by the first. -/
def adaptive (r : Rule S) (w : Bool) (extra : List Bool) (x : Bool)
    (next : Bool → Option Bool) : List Bool :=
  let s := old r w extra
  let first := score r (!w) s x
  first :: scores r (!w) (r.step (!w) s x) (next first).toList

/-- In particular a single extra 0 suffices to defeat every such test. -/
theorem adaptiveTwo (w : Bool) (extra : List Bool)
    (z : extra.contains false = true) (o : extra.contains true = false)
    (x : Bool) (next : Bool → Option Bool) :
    adaptive phased w extra x next = adaptive marked w extra x next := by
  have a : score phased (!w) (old phased w extra) x = false :=
    congrArg (fun xs => xs.headD false) (twoScores w extra x false).1
  have b : score marked (!w) (old marked w extra) x = false :=
    congrArg (fun xs => xs.headD false) (twoScores w extra x false).2
  unfold adaptive
  dsimp only
  rw [a, b]
  cases next false with
  | none => rfl
  | some y =>
    obtain ⟨left, right⟩ := twoScores w extra x y
    have h : probe phased w extra [x, y] = probe marked w extra [x, y] := by
      rw [left, right, z, o]
      cases x <;> cases y <;> rfl
    exact congrArg (List.cons false) (congrArg List.tail h)

private theorem repeatHit (r : Rule S) (w : Bool) (s : State S) (x : Bool)
    (ok : score r w s x = true) (n : Nat) :
    scores r w s (List.replicate n x) = List.replicate n true := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have again : score r w (r.step w s x) x = true := by
      change score r w (r.settle s x (r.out (s.1 x) ^^ w) (score r w s x)) x = true
      rw [ok]
      unfold score HiddenWiring.tool
      dsimp only [Rule.tables, Rule.settle]
      rw [r.success, r.success]
      exact ok
    rw [List.replicate_succ, List.replicate_succ, scores, ok, ih _ again]

private theorem onward (r : Rule S) (w : Bool) (s : State S)
    (h : scores r w s [true, true] = [false, true]) (n : Nat) :
    scores r w s (true :: List.replicate n true) = false :: List.replicate n true := by
  have a : score r w s true = false := congrArg (fun xs => xs.headD false) h
  have b : score r w (r.step w s true) true = true :=
    congrArg (fun xs => xs.tail.headD false) h
  rw [scores, a, repeatHit r w _ true b]

/-- If the observer cannot choose jobs, repeated 1's can conceal the
difference for arbitrarily long. Each rule misses once, then succeeds. -/
theorem passiveOnes (w : Bool) (n : Nat) :
    let jobs := true :: List.replicate n true
    let log := false :: List.replicate n true
    probe phased w [false] jobs = log ∧ probe marked w [false] jobs = log :=
  ⟨onward phased (!w) _ (twoScores w [false] true true).1 n,
   onward marked (!w) _ (twoScores w [false] true true).2 n⟩

/-! ## Do these histories also leave an opportunity to relearn? -/

private theorem sameRun (r : Rule S) (w : Bool) (jobs : List Bool)
    {s t : State S} (h : Same s t) :
    Same (jobs.foldl (r.step w) s) (jobs.foldl (r.step w) t) := by
  induction jobs generalizing s t with
  | nil => exact h
  | cons x xs ih => exact ih (sameStep r w x h)

/-- The diagnostic 000 need not consume the opportunity to recover.
A common continuation works even if the original wiring and all old
jobs were unknown. The workers need not be able to request this run. -/
def repair : List Bool :=
  [false, false, false, true, false, true, true, true, false, false]

theorem relearn (w : Bool) (extra : List Bool) :
    HiddenWiring.Perfect (!w) (phased.tables
      (repair.foldl (phased.step (!w)) (old phased w extra))) := by
  intro x
  have h := sameRun phased (!w) repair (shapes w extra).1
  rw [sameTool phased (!w) x h]
  cases w <;> cases extra.contains false <;> cases extra.contains true <;> cases x <;> rfl

/-- In the three-state rule the two cells on job 0's new route have
already committed to 1. Neither can ever change again. -/
theorem noReturn (w : Bool) (extra jobs : List Bool) :
    score marked (!w) (jobs.foldl (marked.step (!w)) (old marked w extra)) false = false := by
  have keep (s : Mark) (used ok : Bool) (h : s = .written) :
      marked.update s used ok = .written := by
    rw [h]
    cases used <;> rfl
  have stuck (s : State Mark) (a : s.1 false = .written) (b : s.2 w = .written) :
      score marked (!w) (jobs.foldl (marked.step (!w)) s) false = false := by
    induction jobs generalizing s with
    | nil =>
      change (marked.out (s.2 (marked.out (s.1 false) ^^ !w)) == false) = false
      rw [a, show (marked.out .written ^^ !w) = w by cases w <;> rfl, b]
      rfl
    | cons x xs ih =>
      exact ih (marked.step (!w) s x) (keep _ _ _ a) (keep _ _ _ b)
  have h := (shapes w extra).2
  apply stuck _ (h.1 false)
  rw [h.2 w]
  cases w <;> rfl

end Dao.Alignment.Theory.ChangeEvidence
