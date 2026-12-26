/- STATUS 2026-12-21: RETRACTED as evidence; kept as a checked finite example.
What is proved: suppose two workers have the same rule and initial memory, and see their
entries only relative to the current contact. Then reaching both jobs needs at least
three misses (`atLeastThree`). `alternate` and `tableOnly` attain this (`threeSuffice`,
`tableOnlySuffices`). With different roles a single miss suffices (`differentRoles`).
Mathematical kernel: while both tables are blank the two workers get identical arguments,
so their first edits coincide. From opposite bijections any single edit per worker leaves
a constant table.
Fragility: locked to 2-entry tables (the DE-11 pattern). This is not a general lower
bound for symmetric learners.
See docs/design/REDISCOVERING-CONCEPTS.zh.md#change.
-/
import Dao.Alignment.Theory.TrayLearning

set_option genInjectivity false
set_option autoImplicit false

/-!
# How many failures before two workers can handle both jobs?

**Main theorem.** `atLeastThree`: Any symmetric rule without input names requires at least three failures before achieving correct service on both jobs.

Use the ordinary delivery and fixed tools of `TrayLearning`. Neither
worker has a rest period here. Both can still identify the entry used
this round when the score arrives. They get no input name to store.

A rule sees its own memory, the output at the used entry, the output
at the other entry, and the common score. It can change its memory even
on success. Only a failure permits a table change, at most one entry.
Memory can thus include a clock and the full history of scores and
outputs. Once the entries differ, outputs can also reveal past inputs.

The lower bound assumes the same deterministic rule and initial memory.
No comparison between an input name and an output name is available.
Two rules attain the bound. One uses only its actual output, the score,
one bit, and access to the entry just used. The other has no extra
memory but reads and can edit the entry it did not use. Both still have
their two table entries and the current contact.
-/

namespace Dao.Alignment.Theory.SharedSwitch

open Dao.Alignment.Theory.TrayLearning

inductive Edit where
  | stay | used | other

def edit (w : Worker) (x : Bool) : Edit → Worker
  | .stay => w
  | .used => w.flip x
  | .other => w.flip (!x)

/-- Entries are presented relative to this contact. Exchanging the two
input labels preserves the ordered pair of outputs and the relative edit. -/
abbrev Rule (M : Type) := M → Bool → Bool → Bool → M × Edit

structure State (M : Type) where
  pair : Pair
  left : M
  right : M
  misses : Nat

variable {M : Type}

def start (m : M) : State M := ⟨blank false false, m, m, 0⟩

def response (f : Rule M) (m : M) (w : Worker) (x ok : Bool) : M × Edit :=
  f m (w.pick x) (w.pick (!x)) ok

def exchange (w : Worker) : Worker := ⟨w.one, w.zero, w.ready⟩

/-- Switching the input names preserves memory and the relative decision.
If the edit is made, it changes the same physical entry. -/
theorem renameInput (f : Rule M) (m : M) (w : Worker) (x ok : Bool) :
    let a := response f m w x ok
    let b := response f m (exchange w) (!x) ok
    b = a ∧ edit (exchange w) (!x) b.2 = exchange (edit w x a.2) := by
  have h (c : Edit) : edit (exchange w) (!x) c = exchange (edit w x c) := by
    cases c <;> cases x <;> rfl
  cases x <;> exact ⟨rfl, h _⟩

private def settle (s : State M) (x ok : Bool) (a b : M × Edit) : State M :=
  if ok then ⟨s.pair, a.1, b.1, s.misses⟩
  else ⟨(edit s.pair.1 x a.2, edit s.pair.2 (s.pair.1.pick x) b.2),
    a.1, b.1, s.misses + 1⟩

/-- The observer counts misses. Neither worker is given the count or
the other worker's outputs, table or memory. `Worker.ready` is unused. -/
def play (f g : Rule M) (s : State M) (x : Bool) : State M :=
  let a := s.pair.1
  let b := s.pair.2
  let t := a.pick x
  let ok := success false s.pair x
  settle s x ok (response f s.left a x ok) (response g s.right b t ok)

private theorem run {P : State M → Prop} {s : State M} {f : Rule M}
    (closed : ∀ r x, P r → P (play f f r x))
    (jobs : List Bool) (h : P s) : P (jobs.foldl (play f f) s) := by
  induction jobs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih (closed _ x h)

/-! ## Necessity -/

private def reversed (d : Bool) : Pair :=
  (⟨d, !d, false⟩, ⟨!d, d, false⟩)

/-- From opposite conventions, doing nothing leaves both jobs wrong.
Any edit makes at least one table constant. -/
private theorem stillWrong (d x : Bool) (a b : Edit) :
    ¬ Perfect false (edit (reversed d).1 x a,
      edit (reversed d).2 ((reversed d).1.pick x) b) := by
  intro h
  cases d <;> cases x <;> cases a <;> cases b <;>
    first | exact Bool.noConfusion (h false) | exact Bool.noConfusion (h true)

private inductive Bound : State M → Prop
  | waiting (m : M) (n : Nat) : Bound ⟨blank false false, m, m, n⟩
  | first (d : Bool) (u v : M) (n : Nat) : Bound ⟨reversed d, u, v, n + 1⟩
  | second (p : Pair) (u v : M) (n : Nat) (bad : ¬ Perfect false p) :
      Bound ⟨p, u, v, n + 2⟩
  | enough (p : Pair) (u v : M) (n : Nat) : Bound ⟨p, u, v, n + 3⟩

/-- While both tables are blank, the rule arguments coincide on every
round, even when the two physical inputs differ. Hence the first edits
must both be of the used entries or both of the other entries. -/
private theorem nextBound (f : Rule M) (s : State M) (x : Bool) (h : Bound s) :
    Bound (play f f s x) := by
  cases h with
  | waiting m n =>
    cases x with
    | false => exact .waiting _ _
    | true =>
      change Bound (settle _ true false (f m false false false) (f m false false false))
      cases f m false false false with
      | mk u c =>
        cases c with
        | stay => exact .waiting _ _
        | used => exact .first false _ _ _
        | other => exact .first true _ _ _
  | first d u v n =>
    cases d <;> cases x <;> exact .second _ _ _ _ (stillWrong _ _ _ _)
  | second p u v n bad =>
    dsimp only [play, settle]
    split
    · exact .second _ _ _ _ bad
    · exact .enough _ _ _ _
  | enough p u v n =>
    dsimp only [play, settle]
    split <;> exact .enough _ _ _ _

theorem atLeastThree (f : Rule M) (m : M) (jobs : List Bool) :
    let s := jobs.foldl (play f f) (start m)
    Perfect false s.pair → 3 ≤ s.misses := by
  have h : ∀ s : State M, Bound s → Perfect false s.pair → 3 ≤ s.misses := by
    intro s b ok
    cases b with
    | waiting => exact Bool.noConfusion (ok true)
    | first d => cases d <;> exact Bool.noConfusion (ok true)
    | second _ _ _ _ bad => exact False.elim (bad ok)
    | enough _ _ _ n => exact Nat.le_add_left 3 n
  exact h _ (run (nextBound f) jobs (.waiting m 0))

/-! ## Sufficiency -/

/-- The target starts at the default output and alternates on every
miss, including misses on which this worker does nothing. -/
def alternate : Rule Bool := fun target out _ ok =>
  if ok then (target, .stay)
  else (!target, if out == target then .used else .stay)

/-- Renaming the outputs also renames the target bit. The choice of
entry is unchanged. Input names never enter the rule. -/
theorem renameOutput (target out other ok : Bool) :
    alternate (!target) (!out) (!other) ok =
      (!(alternate target out other ok).1, (alternate target out other ok).2) := by
  cases target <;> cases out <;> cases ok <;> rfl

/-- With no memory beyond the table, treat output 0 specially. On a
miss with that output, flip the used entry if the other output is also
0, otherwise flip the other entry. This rule respects input renaming
but gives different responses to 00 and 11. -/
def tableOnly : Rule Unit := fun _ out other ok =>
  ((), if ok || out then .stay else if other then .other else .used)

private def halfway (x : Bool) : Pair :=
  (⟨false, !x, false⟩, ⟨x, false, false⟩)

private def matched (x : Bool) : Pair :=
  (⟨x, !x, false⟩, ⟨x, !x, false⟩)

private inductive Phase (even odd : M) : State M → Prop
  | zero : Phase even odd (start even)
  | one : Phase even odd ⟨reversed false, odd, odd, 1⟩
  | two (x : Bool) : Phase even odd ⟨halfway x, even, even, 2⟩
  | three (x : Bool) : Phase even odd ⟨matched x, odd, odd, 3⟩

/-- On miss two, exactly one worker outputs the new target. That worker
returns to a constant table and fixes its other entry on miss three. -/
private theorem nextPhase (s : State Bool) (x : Bool) (h : Phase false true s) :
    Phase false true (play alternate alternate s x) := by
  cases h with
  | zero => cases x <;> first | exact .zero | exact .one
  | one => cases x <;> first | exact .two false | exact .two true
  | two y =>
    cases y <;> cases x <;>
      first | exact .two false | exact .two true | exact .three false | exact .three true
  | three y => cases y <;> cases x <;> first | exact .three false | exact .three true

/-- On the second miss the worker who output 0 clears the unused entry.
That same worker can now repair its constant table on the next miss. -/
private theorem nextTablePhase (s : State Unit) (x : Bool) (h : Phase () () s) :
    Phase () () (play tableOnly tableOnly s x) := by
  cases h with
  | zero => cases x <;> first | exact .zero | exact .one
  | one => cases x <;> first | exact .two true | exact .two false
  | two y =>
    cases y <;> cases x <;>
      first | exact .two false | exact .two true | exact .three false | exact .three true
  | three y => cases y <;> cases x <;> first | exact .three false | exact .three true

private theorem phaseResult {even odd : M} {s : State M} (phase : Phase even odd s) :
    s.misses ≤ 3 ∧ (Perfect false s.pair ↔ s.misses = 3) := by
  cases phase with
  | zero => exact ⟨Nat.zero_le _, fun ok => Bool.noConfusion (ok true),
      fun e => Nat.noConfusion e⟩
  | one => exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun ok => Bool.noConfusion (ok true),
      fun e => Nat.noConfusion (Nat.succ.inj e)⟩
  | two y =>
    cases y <;> refine ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)), ?_,
      fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e))⟩
    · exact fun ok => Bool.noConfusion (ok true)
    · exact fun ok => Bool.noConfusion (ok false)
  | three y => exact ⟨Nat.le_refl 3, fun _ => rfl, fun _ x => by cases y <;> cases x <;> rfl⟩

/-- Every ordinary stream has at most three misses. Exactly three are
needed for perfection. A stream may omit the job still handled wrongly. -/
theorem threeSuffice (jobs : List Bool) :
    let s := jobs.foldl (play alternate alternate) (start false)
    s.misses ≤ 3 ∧ (Perfect false s.pair ↔ s.misses = 3) := by
  exact phaseResult (run nextPhase jobs .zero)

/-- Reading and writing the other entry makes the same bound attainable
with no auxiliary memory. -/
theorem tableOnlySuffices (jobs : List Bool) :
    let s := jobs.foldl (play tableOnly tableOnly) (start ())
    s.misses ≤ 3 ∧ (Perfect false s.pair ↔ s.misses = 3) := by
  exact phaseResult (run nextTablePhase jobs .zero)

/-- With the same first three jobs, 010, one more 1 is needed. -/
theorem on010 :
    let s := [false, true, false].foldl (play alternate alternate) (start false)
    s.misses = 2 ∧ success false s.pair true = false ∧
      Perfect false (play alternate alternate s true).pair := by
  exact ⟨rfl, rfl, fun x => by cases x <;> rfl⟩

/-- The two rules disagree after 010. Here job 0 is still wrong. -/
theorem tableOnlyOn010 :
    let s := [false, true, false].foldl (play tableOnly tableOnly) (start ())
    s.misses = 2 ∧ success false s.pair false = false ∧
      Perfect false (play tableOnly tableOnly s false).pair := by
  exact ⟨rfl, rfl, fun x => by cases x <;> rfl⟩

/-- With different roles, a single miss suffices. The sender flips the
used entry and the receiver flips the other one. -/
theorem differentRoles :
    let f : Rule Unit := fun _ _ _ _ => ((), .used)
    let g : Rule Unit := fun _ _ _ _ => ((), .other)
    let s := play f g (start ()) true
    s.misses = 1 ∧ Perfect false s.pair := by
  exact ⟨rfl, fun x => by cases x <;> rfl⟩

end Dao.Alignment.Theory.SharedSwitch
