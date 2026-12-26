import Dao.Core.Kernel.Continuation

set_option genInjectivity false
set_option autoImplicit false

/-!
# How two initially constant tables acquire a use for a tray

**Main theorem.** `perfectIffOpening`: From a blank pair of constant tables, perfect service on the initial wiring is achieved exactly on openings of the form `true :: a :: rest` with `b = !a`.

Local rule from `empirical/synthetic/signal-formation/formation.py`. The sender
sees the job and the receiver sees the tray. Each can already distinguish two
inputs, remember two actions and flip a used entry on failure. They share the
same success bit. Only the observer tests the pair on both possible jobs.
-/

namespace Dao.Alignment.Theory.TrayLearning

structure Worker where
  zero : Bool
  one : Bool
  ready : Bool

abbrev Pair := Worker × Worker

def Worker.pick (w : Worker) (x : Bool) : Bool := if x then w.one else w.zero

def Worker.flip (w : Worker) (x : Bool) : Worker :=
  ⟨if x then w.zero else !w.zero, if x then !w.one else w.one, false⟩

def Worker.after (w : Worker) (seen success : Bool) : Worker :=
  if success || !w.ready then { w with ready := true } else w.flip seen

def tool (p : Pair) (x : Bool) : Bool := p.2.pick (p.1.pick x)

def success (swap : Bool) (p : Pair) (x : Bool) : Bool :=
  tool p x == (x ^^ swap)

/-- A single delivery. The tray actually seen can be varied independently
of the job and sender, as in the constant-tray control. -/
def stepSeeing (swap : Bool) (p : Pair) (x tray : Bool) : Pair :=
  let ok := p.2.pick tray == (x ^^ swap)
  (p.1.after x ok, p.2.after tray ok)

def step (swap : Bool) (p : Pair) (x : Bool) : Pair :=
  stepSeeing swap p x (p.1.pick x)

private theorem localStep (swap : Bool) (p : Pair) (x : Bool) :
    step swap p x =
    (p.1.after x (success swap p x), p.2.after (p.1.pick x) (success swap p x)) := rfl

def Perfect (swap : Bool) (p : Pair) : Prop := ∀ x, tool p x = (x ^^ swap)

def Locked (swap : Bool) (p : Pair) : Prop := p.1.ready = p.2.ready ∧ ¬ Perfect swap p

private theorem flipped (w : Worker) (x : Bool) :
    (w.flip x).pick x = !w.pick x := by
  cases x <;> rfl

/-- With only two trays, distinguishing two jobs forces each tool to have
a unique tray. -/
private theorem uniqueTray (g : Bool → Bool) (u v t : Bool)
    (different : g u ≠ g v) (same : g t = g u) : t = u := by
  cases u <;> cases v <;> cases t <;>
    first | rfl | exact False.elim (different rfl) | exact False.elim (different same.symm)

/-- On a joint flip the old tray now gives the right tool for this job, but
the sender has abandoned it. This rules out a first perfect match. -/
private theorem jointFlip {swap : Bool} {p : Pair} {x : Bool}
    (miss : success swap p x = false) :
    ¬ Perfect swap (p.1.flip x, p.2.flip (p.1.pick x)) := by
  let a := p.1.flip x
  let b := p.2.flip (p.1.pick x)
  intro h
  have right : b.pick (p.1.pick x) = (x ^^ swap) := by
    rw [flipped]
    change (!tool p x) = (x ^^ swap)
    unfold success at miss
    revert miss
    cases tool p x <;> cases x ^^ swap <;> intro miss <;> first | rfl | cases miss
  have distinct : b.pick (a.pick x) ≠ b.pick (a.pick (!x)) := by
    intro eq
    have e := (h x).symm.trans (eq.trans (h (!x)))
    cases x <;> cases swap <;> cases e
  have e := uniqueTray b.pick _ _ _ distinct (right.trans (h x).symm)
  change p.1.pick x = (p.1.flip x).pick x at e
  rw [flipped] at e
  revert e
  cases p.1.pick x <;> intro e <;> cases e

/-- Any synchronized, imperfect tables stay imperfect on every continuation,
even tables unreachable from the blank start. The environment is held fixed. -/
theorem lockedForever (swap : Bool) (p : Pair) (jobs : List Bool) (h : Locked swap p) :
    Locked swap (jobs.foldl (step swap) p) := by
  induction jobs generalizing p with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    rw [localStep]
    unfold Worker.after
    rw [h.1]
    cases miss : success swap p x <;> cases p.2.ready
    · exact ⟨rfl, h.2⟩
    · exact ⟨rfl, jointFlip miss⟩
    · exact ⟨rfl, h.2⟩
    · exact ⟨rfl, h.2⟩

private theorem hit {swap : Bool} {p : Pair} (h : Perfect swap p) (x : Bool) :
    success swap p x = true := by
  unfold success
  rw [h x]
  cases x ^^ swap <;> rfl

theorem perfectStays (swap : Bool) (p : Pair) (jobs : List Bool) (h : Perfect swap p) :
    Perfect swap (jobs.foldl (step swap) p) := by
  induction jobs generalizing p with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    rw [localStep, hit h x]
    exact h

def blank (a b : Bool) : Pair := (⟨false, false, a⟩, ⟨false, false, b⟩)

/-- Sender initially ready gives both tables 01, receiver ready gives both 10. -/
def learned (a : Bool) : Pair := (⟨!a, a, a⟩, ⟨!a, a, !a⟩)

theorem firstMatch (a : Bool) :
    [true, a].foldl (step false) (blank a (!a)) = learned a ∧
    Perfect false (learned a) := by
  cases a <;> exact ⟨rfl, fun x => by cases x <;> rfl⟩

theorem firstRound (a b x : Bool) : ¬ Perfect false (step false (blank a b) x) := by
  intro h
  cases a <;> cases b <;> cases x <;>
    first | exact Bool.noConfusion (h false) | exact Bool.noConfusion (h true)

private theorem twoRounds (a b x y : Bool) :
    (b = !a ∧ x = true ∧ y = a) ∨ Locked false (step false (step false (blank a b) x) y) := by
  cases a <;> cases b <;> cases x <;> cases y <;>
    first
    | exact .inl ⟨rfl, rfl, rfl⟩
    | exact .inr ⟨rfl, fun h => Bool.noConfusion (h false)⟩
    | exact .inr ⟨rfl, fun h => Bool.noConfusion (h true)⟩

/-- Exactly two possible openings, including the order of the jobs. A blank
pair that misses its opening cannot learn later, regardless of future jobs. -/
theorem perfectIffOpening (a b : Bool) (jobs : List Bool) :
    Perfect false (jobs.foldl (step false) (blank a b)) ↔
      b = !a ∧ ∃ rest, jobs = true :: a :: rest := by
  constructor
  · intro h
    match jobs with
    | [] => exact Bool.noConfusion (h true)
    | [x] => exact False.elim (firstRound a b x h)
    | x :: y :: rest =>
      cases twoRounds a b x y with
      | inl good =>
        obtain ⟨e, rfl, rfl⟩ := good
        exact ⟨e, rest, rfl⟩
      | inr bad => exact False.elim ((lockedForever false _ rest bad).2 h)
  · rintro ⟨rfl, rest, rfl⟩
    apply perfectStays false _ rest
    change Perfect false ([true, a].foldl (step false) (blank a (!a)))
    rw [(firstMatch a).1]
    exact (firstMatch a).2

/-- On the second job of 11, delivering the old tray instead has no effect
on the tool used now. It changes which entry gets corrected. With ordinary
delivery resumed, the two resulting pairs disagree on *both* possible jobs. -/
theorem firstUse :
    let start := blank true false
    let p := step false start true
    let old := start.1.pick true
    let new := p.1.pick true
    old ≠ new ∧ p.2.pick old = p.2.pick new ∧ success false p true = false ∧
      Perfect false (step false p true) ∧
      ∀ x, success false (stepSeeing false p true old) x = false := by
  exact ⟨fun h => Bool.noConfusion h, rfl, rfl, (firstMatch true).2, fun x => by cases x <;> rfl⟩

/-- The two successful conventions are incompatible on each job. -/
theorem crossed (a x : Bool) :
    success false ((learned a).1, (learned (!a)).2) x = false := by
  cases a <;> cases x <;> rfl

/-- On an immediate swap, 0100 after 11 and 0110 after 10 suffice. -/
theorem recoverNow (a : Bool) :
    Perfect true ([false, true, !a, false].foldl (step true) (learned a)) := by
  cases a <;> intro x <;> cases x <;> rfl

/-- Either extra success first restores both workers' ability to change.
After the swap no continuation restores perfection. -/
theorem oneMoreBlocks (a x : Bool) (jobs : List Bool) :
    ¬ Perfect true (jobs.foldl (step true) (step false (learned a) x)) := by
  apply (lockedForever true _ jobs _).2
  cases a <;> cases x <;> exact ⟨rfl, fun h => Bool.noConfusion (h true)⟩

open Dao.Core.Kernel.Continuation

/-- In the control, the first bit fixes the sender's table and readiness. -/
def trial (swap : Bool) (s : Bool × Pair) (x : Bool) : Bool × Pair :=
  let q := step swap s.2 x
  (s.1, if s.1 then (s.2.1, q.2) else q)

private theorem trialStays (s : Bool × Pair) (h : Perfect false s.2) (x : Bool) :
    Perfect false (trial false s x).2 := by
  unfold trial
  rw [localStep, hit h x]
  cases s.1 <;> exact h

/-- Two failures, then the same outcomes on every continuation in the
original environment. The first tray distinguishes a preassigned sender. -/
theorem outcomesAlone :
    let p := blank true false
    let q : Pair := ((learned true).1, p.2)
    p.1.pick true ≠ q.1.pick true ∧
    success false p true = false ∧ success false q true = false ∧
    success false (trial false (false, p) true).2 true = false ∧
    success false (trial false (true, q) true).2 true = false ∧
    Same (trial false) (fun x s => success false s.2 x = true)
      ([true, true].foldl (trial false) (false, p))
      ([true, true].foldl (trial false) (true, q)) := by
  refine ⟨fun h => Bool.noConfusion h, rfl, rfl, rfl, rfl, ?_⟩
  apply sameOfClosed (fun s t => Perfect false s.2 ∧ Perfect false t.2)
  · exact fun _ _ h x => ⟨fun _ => hit h.2 x, fun _ => hit h.1 x⟩
  · exact fun s t h x => ⟨trialStays s h.1 x, trialStays t h.2 x⟩
  · exact ⟨(firstMatch true).2, (firstMatch true).2⟩

/-- A late swap is recoverable if the sender stops changing at the swap.
This intervention changes who learns now, regardless of the sender's origin. -/
theorem fixedSenderRecovers (a x : Bool) :
    Perfect true ([false, true, true, false].foldl (trial true)
      (true, step false (learned a) x)).2 := by
  cases a <;> cases x <;> intro y <;> cases y <;> rfl

end Dao.Alignment.Theory.TrayLearning
