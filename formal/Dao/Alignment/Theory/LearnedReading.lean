import Dao.Alignment.Theory.TrayLearning

set_option genInjectivity false
set_option autoImplicit false

/-!
# Did a worker have to remember which tray was corrected?

**Main theorem.** `replayIff`: A reading map replays a worker pair on ordinary job streams if and only if the pair satisfies the compatibility condition.

Keep the original tool uses. A score can change the alternative reader's
state. A tray can only affect its current action. Each known blank start
admits exact replay on every ordinary job stream. Hiding the sender's initial
readiness can break replay, as can replacing just the second tray. One
extra bit that depends on past trays suffices even with both changes.

We compare access to past observations. The simulator is given the workers'
rules and may need more computation. Neither reader has to choose a test.
-/

namespace Dao.Alignment.Theory.LearnedReading

open Dao.Alignment.Theory.TrayLearning

def scores : Pair → List Bool → List Bool
  | _, [] => []
  | p, x :: xs => success false p x :: scores (step false p x) xs

/-- Every prefix is tested on each possible next job, with its actual tray.
The reader has no record of its previous tools or trays. -/
def Replays (p : Pair) (read : List Bool → Bool → Bool) : Prop :=
  ∀ (jobs : List Bool) (x : Bool), let q := jobs.foldl (step false) p
    read (scores p jobs) (q.1.pick x) = tool q x

/-- Simulate the first job compatible with the reported outcome. -/
def advance (p : Pair) (ok : Bool) : Pair :=
  step false p (if success false p false == ok then false else true)

/-- If the simulated sender cannot issue this tray, both constant tables
have the opposite orientation. -/
def predict (p : Pair) (tray : Bool) : Bool :=
  if tray == p.1.zero || tray == p.1.one then p.2.pick tray else !p.2.zero

def replay (p : Pair) (history : List Bool) : Bool → Bool :=
  predict (history.foldl advance p)

private def flat (u v a : Bool) : Pair := (⟨u, u, a⟩, ⟨v, v, a⟩)

private inductive Tracks : Pair → Pair → Prop
  | same (p : Pair) : Tracks p p
  | opposite (u v a : Bool) : Tracks (flat u v a) (flat (!u) (!v) a)

private theorem predicts {p q : Pair} (h : Tracks p q) (x : Bool) :
    predict p (q.1.pick x) = tool q x := by
  cases h with
  | same p =>
    obtain ⟨⟨i, j, a⟩, w⟩ := p
    cases x <;> cases i <;> cases j <;> rfl
  | opposite u v a => cases u <;> cases x <;> rfl

/-- A collision on two misses is harmless exactly when readiness agrees. -/
def Compatible (p : Pair) : Prop :=
  success false p false = false → success false p true = false →
    p.1.ready = p.2.ready

private def reversed (d a b : Bool) : Pair := (⟨d, !d, a⟩, ⟨!d, d, b⟩)

private theorem bothMiss {p : Pair}
    (left : success false p false = false) (right : success false p true = false) :
    p = reversed p.1.zero p.1.ready p.2.ready := by
  obtain ⟨⟨i, j, a⟩, ⟨k, l, b⟩⟩ := p
  cases i <;> cases j <;> cases k <;> cases l <;> solve | rfl | cases left | cases right

/-- A hit or simultaneous response synchronizes readiness. If the receiver
alone flips, this job is now solved. If the sender alone flips, this job is
solved unless the receiver is constant, in which case some job is solved. -/
private theorem afterStep (p : Pair) (x : Bool) : Compatible (step false p x) := by
  change Compatible (p.1.after x (success false p x),
    p.2.after (p.1.pick x) (success false p x))
  cases h : success false p x with
  | true => exact fun _ _ => rfl
  | false =>
    obtain ⟨⟨i, j, a⟩, ⟨k, l, b⟩⟩ := p
    cases a <;> cases b <;> first
      | exact fun _ _ => rfl
      | cases i <;> cases j <;> cases k <;> cases l <;> cases x <;> solve
        | cases h
        | exact fun e _ => Bool.noConfusion e
        | exact fun _ e => Bool.noConfusion e

private theorem onHit (p : Pair) (x : Bool) (h : success false p x = true) :
    step false p x = ({ p.1 with ready := true }, { p.2 with ready := true }) := by
  change (p.1.after x (success false p x), p.2.after (p.1.pick x) (success false p x)) = _
  rw [h]
  rfl

/-- The simulator may guess the wrong job. If both jobs would have failed
and both workers flip, the two possibilities have complementary constant
tables. A later simultaneous flip merges these two possibilities. -/
private theorem follows {p q : Pair} (h : Tracks p q) (ok : Compatible q) (x : Bool) :
    Tracks (advance p (success false q x)) (step false q x) := by
  cases h with
  | opposite u v a =>
    cases u <;> cases v <;> cases a <;> cases x <;> first
      | exact .same _
      | exact .opposite _ _ _
  | same p =>
    unfold advance
    cases x with
    | false => cases success false p false <;> exact .same _
    | true =>
      cases l : success false p false <;> cases r : success false p true
      · have e := (bothMiss l r).trans (congrArg (reversed p.1.zero p.1.ready) (ok l r).symm)
        rw [e]
        cases p.1.zero <;> cases p.1.ready <;> first
          | exact .same _
          | exact .opposite _ _ _
      · exact .same _
      · exact .same _
      · change Tracks (step false p false) (step false p true)
        rw [onHit _ _ l, onHit _ _ r]
        exact .same _

theorem replayWorks (p : Pair) (ok : Compatible p) : Replays p (replay p) := by
  intro jobs x
  suffices ∀ q, Tracks q p →
      Tracks ((scores p jobs).foldl advance q) (jobs.foldl (step false) p) from
    predicts (this p (.same p)) x
  induction jobs generalizing p with
  | nil => exact fun _ h => h
  | cons y ys ih =>
    exact fun _ h => ih _ (afterStep p y) _ (follows h ok y)

/-- For a known start, these are all the exceptions. With opposite conventions
and only the receiver ready, one failure separates jobs 0 and 1. With only the
sender ready, compare 010 with 101. Both tests end with the same current tray. -/
theorem replayIff (p : Pair) : (∃ read, Replays p read) ↔ Compatible p := by
  refine ⟨?_, fun ok => ⟨_, replayWorks p ok⟩⟩
  rintro ⟨read, good⟩ l r
  rw [bothMiss l r] at good ⊢
  generalize p.1.zero = d, p.1.ready = a, p.2.ready = b at good ⊢
  cases a <;> cases b
  · rfl
  · cases d <;>
      exact Bool.noConfusion ((good [false] false).symm.trans (good [true] false))
  · cases d <;> exact Bool.noConfusion
      ((good [false, true, false] false).symm.trans (good [true, false, true] false))
  · rfl

theorem fromBlank (a b : Bool) : Replays (blank a b) (replay (blank a b)) :=
  replayWorks _ (fun h _ => Bool.noConfusion h)

/-- A clock alone cannot replace the score update, even on ordinary runs. -/
theorem noClock (read : Nat → Bool → Bool) :
    ¬ Replays (blank true false) (fun history => read history.length) := by
  intro h
  exact Bool.noConfusion ((h [false, true] false).symm.trans (h [true, true] false))

/-! ## The sender's initial readiness is hidden -/

/-- Ordinary deliveries, jobs 11 followed by 0. The second tray reveals
whether the sender could change at the outset. Both tools and both scores
hide that difference. The next job gives the same tray in either case. -/
theorem hiddenOpening (a : Bool) :
    let p := blank a false
    let q := step false p true
    let r := step false q true
    p.1.pick true = false ∧ q.1.pick true = a ∧
    tool p true = false ∧ tool q true = false ∧ scores p [true, true] = [false, false] ∧
    r.1.pick false = false ∧ tool r false = !a := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- When the receiver starts ready, a first success erases the ambiguity.
After an initial miss, a hit on round two or three reveals the sender was
unready. Until the first distinguishing score either simulation suffices. -/
def assumeReady : List Bool → Bool
  | [] => true
  | first :: rest => first || !(rest.headD false || rest.tail.headD false)

private theorem readyReplays (a : Bool) :
    Replays (blank a true) (fun history => replay (blank (assumeReady history) true) history) := by
  intro jobs x
  have known := fromBlank a true jobs x
  cases jobs with
  | nil => cases a <;> cases x <;> rfl
  | cons y ys =>
    cases y with
    | false => cases a <;> exact known
    | true =>
      cases ys with
      | nil => cases a <;> cases x <;> rfl
      | cons z zs =>
        cases zs with
        | nil => cases a <;> cases z <;> cases x <;> rfl
        | cons t ts => cases a <;> cases z <;> cases t <;> exact known

/-- Quantifier order matters. One reader must serve both sender starts.
The receiver's own initial readiness is known and the trays are untouched. -/
theorem unknownSenderIff (b : Bool) :
    (∃ read, ∀ a, Replays (blank a b) read) ↔ b = true := by
  constructor
  · rintro ⟨read, good⟩
    cases b with
    | true => rfl
    | false =>
      exact Bool.noConfusion ((good false [true, true] false).symm.trans
        (good true [true, true] false))
  · rintro rfl
    exact ⟨_, readyReplays⟩

/-! ## Replacing a delivery -/

/-- A delivery gives the job and actual tray. Only the latter and the
resulting score enter the receiver's record. -/
def deliver (p : Pair) (d : Bool × Bool) : Pair := stepSeeing false p d.1 d.2

def record : Pair → List (Bool × Bool) → List (Bool × Bool)
  | _, [] => []
  | p, d :: ds => (d.2, p.2.pick d.2 == (d.1 ^^ false)) :: record (deliver p d) ds

/-- Test one next action after an arbitrary sequence of delivered trays. -/
def MatchesNext {M : Type} (p : Pair) (keep : List (Bool × Bool) → M)
    (read : List Bool → M → Bool → Bool) (ds : List (Bool × Bool)) (tray : Bool) : Prop :=
  let q := ds.foldl deliver p
  let past := record p ds
  read (past.map Prod.snd) (keep past) tray = q.2.pick tray

/-- The second job is 1 in both trials. Replacing its tray preserves both
scores and tools. On the next ordinary job 0 the tray is 0 in both trials. -/
theorem mustSeparate {M : Type} {keep : List (Bool × Bool) → M}
    {read : List Bool → M → Bool → Bool}
    (h : ∀ t, MatchesNext (blank true false) keep read [(true, false), (true, t)] false) :
    keep [(false, false), (false, false)] ≠ keep [(false, false), (true, false)] := by
  intro eq
  have a := h false
  have b := h true
  change read [false, false] (keep [(false, false), (false, false)]) false = true at a
  rw [eq] at a
  exact Bool.noConfusion (a.symm.trans b)

/-- Readiness and whether the two responses differ depend only on scores. -/
def shape (w : Worker) : Bool × Bool := (w.ready, w.zero ^^ w.one)

def changeShape (s : Bool × Bool) (ok : Bool) : Bool × Bool :=
  if ok || !s.1 then (true, s.2) else (false, !s.2)

/-- The sole tray-dependent bit starts at the first entry. Toggle it only
on a failure while ready with tray 0. Readiness is already given by scores. -/
def changeZero (s e : Bool × Bool) : Bool × Bool :=
  if e.2 || !s.1 then (true, s.2) else (false, if e.1 then s.2 else !s.2)

private theorem update (w : Worker) (t ok : Bool) :
    let u := w.after t ok
    shape u = changeShape (shape w) ok ∧
    (u.ready, u.zero) = changeZero (w.ready, w.zero) (t, ok) := by
  obtain ⟨i, j, a⟩ := w
  cases a <;> cases ok <;> cases t <;> cases i <;> cases j <;> exact ⟨rfl, rfl⟩

private theorem recover (p : Pair) (ds : List (Bool × Bool)) :
    let w := (ds.foldl deliver p).2
    let past := record p ds
    shape w = (past.map Prod.snd).foldl changeShape (shape p.2) ∧
    (w.ready, w.zero) = past.foldl changeZero (p.2.ready, p.2.zero) := by
  induction ds generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    have e := update p.2 d.2 (p.2.pick d.2 == (d.1 ^^ false))
    have h := ih (deliver p d)
    dsimp only [record, List.map_cons, List.foldl_cons]
    rw [← e.1, ← e.2]
    exact h

/-- The same code and readout work for every sender, every delivered
history and every next tray. Only the initial receiver must be known. -/
theorem oneBitSuffices (w : Worker) :
    ∀ s ds tray, MatchesNext (s, w)
      (fun past => (past.foldl changeZero (w.ready, w.zero)).2)
      (fun history z t => if t then z ^^ (history.foldl changeShape (shape w)).2 else z)
      ds tray := by
  intro s ds tray
  have h := recover (s, w) ds
  dsimp only [MatchesNext] at h ⊢
  rw [← h.1, ← h.2]
  generalize ds.foldl deliver (s, w) = q
  obtain ⟨_, ⟨i, j, a⟩⟩ := q
  cases tray <;> cases i <;> cases j <;> rfl

end Dao.Alignment.Theory.LearnedReading
