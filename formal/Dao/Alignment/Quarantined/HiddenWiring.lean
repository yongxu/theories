/- STATUS 2026-12-21: RETRACTED as evidence; kept as a checked finite example.
What is proved: a central editor sees everything except the received tray and the wiring.
If it may change only one cell per worker per miss, it cannot guarantee both wirings
perfect after 010 (`noBlind010`, via `separated`, `noThird`). Two ways out are
`knownWiring` and `doubleEditSuffices`.
Mathematical kernel: the two bijections Bool to Bool differ in both entries.
Fragility: locked to 2-entry tables and the 010 script, one of several per-boundary
micro-controls (the DE-11 pattern). Other modules still import `Tables`, `tool`,
`Perfect` and `OneEach` from here as definitions only.
See docs/design/REDISCOVERING-CONCEPTS.zh.md#change.
-/
import Dao.Alignment.Theory.TrayLearning

set_option genInjectivity false
set_option autoImplicit false

/-!
# When does the identity of the received tray matter?

**Main theorem.** `noBlind010`: Without seeing the wiring, no one-edit-at-a-time editor achieves correct service on both jobs for both wirings after 010.

Keep the two lookup tables of `TrayLearning`, dropping the rest requirement.
The wiring is fixed throughout an episode. A worker can use the actual tray
for lookup. At correction time the central editor sees the job, both tables,
the tray sent, the tool used and the score for every round. The tray received
and the wiring are omitted. The editor can infer them when the record allows.

The target after the last correction is correct service on *both* next jobs.
-/

namespace Dao.Alignment.Theory.HiddenWiring

abbrev Tables := (Bool → Bool) × (Bool → Bool)

def tool (w : Bool) (p : Tables) (x : Bool) : Bool := p.2 (p.1 x ^^ w)

def Perfect (w : Bool) (p : Tables) : Prop := ∀ x, tool w p x = x

/-- Each two-entry table must keep at least one cell, possibly both. -/
def OneEach (p q : Tables) : Prop :=
  (∃ x, q.1 x = p.1 x) ∧ ∃ y, q.2 y = p.2 y

def blank : Tables :=
  let p := TrayLearning.blank false false
  (p.1.pick, p.2.pick)

/-- For a fixed job, every miss uses the same tool. Thus there is just one
candidate replacement `q` given a common record before the job. -/
def after (w : Bool) (p : Tables) (x : Bool) (q : Tables) : Tables :=
  if tool w p x == x then p else q

/-- Correct service on both jobs forces a unique physical tray for each
tool. The two jobs already use trays with different readings. -/
private theorem unique {w : Bool} {p : Tables} (h : Perfect w p)
    {u v : Bool} (same : p.2 u = p.2 v) : u = v := by
  have diff : p.2 (p.1 false ^^ w) ≠ p.2 (p.1 true ^^ w) :=
    fun e => Bool.noConfusion ((h false).symm.trans (e.trans (h true)))
  revert diff
  cases p.1 false ^^ w <;> cases p.1 true ^^ w <;> cases u <;> cases v <;> intro diff <;>
    first | rfl | exact absurd rfl diff | exact absurd same diff | exact absurd same.symm diff

/-- Any two solutions for opposite wirings differ in *both* entries of at
least one table. If the sender keeps job `x`, the two deliveries for `x`
exhaust the two physical trays. A shared receiver cell would have to read
`x` in both solutions, identifying these two distinct deliveries. -/
theorem separated {p q : Tables} (a : Perfect false p) (b : Perfect true q) :
    ¬ OneEach p q := by
  rintro ⟨⟨x, s⟩, ⟨y, t⟩⟩
  have cover : y = (p.1 x ^^ false) ∨ y = (q.1 x ^^ true) := by
    rw [s]
    cases y <;> cases p.1 x <;> first | exact .inl rfl | exact .inr rfl
  have used : p.2 y = x := by
    cases cover with
    | inl e =>
      rw [e]
      exact a x
    | inr e =>
      rw [← t, e]
      exact b x
  have left := unique a ((a x).trans used.symm)
  have right := unique b ((t.trans used).trans (b x).symm)
  have e := left.trans right
  rw [s] at e
  revert e
  cases p.1 x <;> intro e <;> cases e

/-- Even granting an arbitrary common pair before the final job and an
arbitrary correction on failure, one cell per worker cannot suffice.
The last job can be either bit. -/
theorem noThird (p q : Tables) (x : Bool) (budget : OneEach p q) :
    ¬ ∀ w, Perfect w (after w p x q) := by
  intro h
  apply separated (h false) (h true)
  obtain ⟨⟨i, a⟩, ⟨j, b⟩⟩ := budget
  unfold after
  cases tool false p x == x <;> cases tool true p x == x <;>
    first
    | exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    | exact ⟨⟨i, a⟩, ⟨j, b⟩⟩
    | exact ⟨⟨i, a.symm⟩, ⟨j, b.symm⟩⟩

structure Report where
  tables : Tables
  job : Bool
  sent : Bool
  used : Bool
  ok : Bool

def report (w : Bool) (p : Tables) (x : Bool) : Report :=
  ⟨p, x, p.1 x, tool w p x, tool w p x == x⟩

/-- The most recent report is supplied separately. The rest are in reverse
order, so the editor can also count rounds. -/
abbrev Editor := Report → List Report → Tables

def OneAtTime (edit : Editor) : Prop :=
  ∀ r rs, r.ok = false → OneEach r.tables (edit r rs)

def step (edit : Editor) (w : Bool) (s : Tables × List Report) (x : Bool) :
    Tables × List Report :=
  let r := report w s.1 x
  (if r.ok then s.1 else edit r s.2, r :: s.2)

def run (edit : Editor) (w : Bool) (jobs : List Bool) : Tables :=
  (jobs.foldl (step edit w) (blank, [])).1

private theorem onMiss (edit : Editor) (w : Bool) (p : Tables) (rs : List Report) (x : Bool) :
    (step edit w (p, rs) x).1 =
      after w p x (edit ⟨p, x, p.1 x, !x, false⟩ rs) := by
  unfold step report after
  dsimp only
  cases x
  · cases tool w p false <;> rfl
  · cases tool w p true <;> rfl

/-- On 01 the first job succeeds and the second fails under either wiring.
Both tools and both sent trays are 0. The two prefixes therefore reduce to
the same reports and the same next tables for *every* editor. -/
theorem noBlind010 (edit : Editor) (budget : OneAtTime edit) :
    ¬ ∀ w, Perfect w (run edit w [false, true, false]) := by
  let first := report false blank false
  let second := report false blank true
  let rs := [second, first]
  let p := edit second [first]
  let miss : Report := ⟨p, false, p.1 false, true, false⟩
  intro h
  apply noThird p (edit miss rs) false (budget miss rs rfl)
  intro w
  have common : [false, true].foldl (step edit w) (blank, []) = (p, rs) := by
    cases w <;> rfl
  have good := h w
  change Perfect w (step edit w ([false, true].foldl (step edit w) (blank, [])) false).1 at good
  rw [common, onMiss] at good
  exact good

/-- Fill cell 1 at the sender and the physical tray corresponding to 1 at
the receiver. Each worker can change at most one cell. -/
def informed (w : Bool) : Editor := fun r _ =>
  (fun x => if x then true else r.tables.1 x,
   fun y => if y == !w then true else r.tables.2 y)

theorem knownWiring (w : Bool) :
    OneAtTime (informed w) ∧ Perfect w (run (informed w) w [false, true]) := by
  constructor
  · intro r rs _
    refine ⟨⟨false, rfl⟩, ⟨w, ?_⟩⟩
    cases w <;> rfl
  · intro x
    cases w <;> cases x <;> rfl

/-- Assume straight wiring on the first miss. If round three fails,
invert only the receiver's table. -/
def doubleEdit : Editor := fun r rs =>
  if rs.length = 2 then (r.tables.1, fun y => !r.tables.2 y) else informed false r rs

theorem doubleEditSuffices :
    (∀ r rs, r.ok = false → OneEach r.tables (doubleEdit r rs) ∨
      rs.length = 2 ∧ (doubleEdit r rs).1 = r.tables.1) ∧
    ∀ w, Perfect w (run doubleEdit w [false, true, false]) := by
  constructor
  · intro r rs miss
    unfold doubleEdit
    by_cases e : rs.length = 2
    · rw [if_pos e]
      exact .inr ⟨e, rfl⟩
    · rw [if_neg e]
      exact .inl ((knownWiring false).1 r rs miss)
  · intro w x
    cases w <;> cases x <;> rfl

end Dao.Alignment.Theory.HiddenWiring
