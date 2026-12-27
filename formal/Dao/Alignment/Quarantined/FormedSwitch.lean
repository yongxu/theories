/- STATUS 2026-12-21: RETRACTED as a formation result; kept as a checked finite example.
What is proved: with the vote gate `responds := pick h == (ref ^^ cue)`, and with
non-responders contributing a fixed 0 to an OR, retraining after reversal works iff `pick`
separates every allowed pair (`blocked`, `necessary`, `retrainsIff`). Split carriers
reproduce the fixed-address program exactly (`simulation`, `sameReport`).
Premise in the definition: if two carriers share a `pick`, one cue has no responder and
reads 0. So the gate already encodes the two-colouring requirement (DE-03/DE-10 pattern).
The converse does not transfer to a coordinator, to carriers that change class, or to any
gate where non-responders do not contribute a fixed 0.
See docs/design/REDISCOVERING-CONCEPTS.zh.md#roles.
-/
import Dao.Alignment.Quarantined.SwitchCapacity

set_option genInjectivity false
set_option autoImplicit false

/-!
# From a shared cue to a private response

**Main theorem.** `retrainsIff`: The four-state phased rule retrains across the specified pairs if and only if the carrier selector assigns opposite bits to every pair.

Each worker has two carriers. A carrier knows only its own history, the
worker's first and current cues, its private state and the common outcome.
The histories are fixed here. Their formation is a separate question.
The ability to retain a first cue and compare later cues with it is given.

The sender's cue is the job. The receiver's cue is the tray actually
delivered. Both workers start without a reference. The first job itself
sets the references, casts the votes and updates all four private states.
-/

namespace Dao.Alignment.Theory.FormedSwitch

open Dao.Alignment.Quarantined.SwitchCapacity (Rule State phased)

variable {H S : Type}

def Split (pick : H → Bool) (h : H × H) : Prop := pick h.1 ≠ pick h.2

structure Board (S : Type) where
  ref : Option Bool
  left : S
  right : S

abbrev Pair (S : Type) := Board S × Board S

def start (r : Rule S) : Pair S :=
  let board : Board S := ⟨none, r.initial, r.initial⟩
  (board, board)

/-- A false preference responds to a repetition, a true one to a change.
Neither physical position nor the other carrier's history is an input. -/
def responds (pick : H → Bool) (h : H) (ref cue : Bool) : Bool :=
  pick h == (ref ^^ cue)

def vote (r : Rule S) (pick : H → Bool) (h : H) (ref cue : Bool) (s : S) : Bool :=
  responds pick h ref cue && r.out s

def read (r : Rule S) (pick : H → Bool) (h : H × H) (p : Board S) (cue : Bool) : Bool :=
  let ref := p.ref.getD cue
  vote r pick h.1 ref cue p.left || vote r pick h.2 ref cue p.right

def settle (r : Rule S) (pick : H → Bool) (h : H × H) (p : Board S) (cue ok : Bool) :
    Board S :=
  let ref := p.ref.getD cue
  ⟨some ref, r.update p.left (responds pick h.1 ref cue) ok,
    r.update p.right (responds pick h.2 ref cue) ok⟩

/-- Wiring and job. Only the bench has both. -/
abbrev Event := Bool × Bool

structure Report where
  sent : Bool
  tray : Bool
  tool : Bool
  ok : Bool

def observe (r : Rule S) (pick : H → Bool) (a b : H × H) (p : Pair S) (e : Event) :
    Report :=
  let sent := read r pick a p.1 e.2
  let tray := sent ^^ e.1
  let tool := read r pick b p.2 tray
  ⟨sent, tray, tool, tool == e.2⟩

def step (r : Rule S) (pick : H → Bool) (a b : H × H) (p : Pair S) (e : Event) :
    Pair S :=
  let t := observe r pick a b p e
  (settle r pick a p.1 e.2 t.ok, settle r pick b p.2 t.tray t.ok)

/-! ## Observer's correspondence -/

/-- Before any contact both orientations must work. After it, the
recorded reference fixes the correspondence once and for all. -/
def Fits (pick : H → Bool) (h : H × H) (p : Board S) (s : Bool → S) : Prop :=
  ∀ base : Bool, p.left = s (p.ref.getD base ^^ pick h.1) ∧
    p.right = s (p.ref.getD base ^^ pick h.2)

def Tracks (pick : H → Bool) (a b : H × H) (p : Pair S) (s : State S) : Prop :=
  Fits pick a p.1 s.1 ∧ Fits pick b p.2 s.2

private theorem votes (l r u v d : Bool) (ne : u ≠ v) :
    ((u == d) && l || (v == d) && r) = (if u == d then l else r) := by
  cases u <;> cases v <;> cases d <;> first | exact False.elim (ne rfl) | cases l <;> rfl

private theorem select (f : Bool → Bool) (u v ref cue : Bool) (ne : u ≠ v) :
    (if u == (ref ^^ cue) then f (ref ^^ u) else f (ref ^^ v)) = f cue := by
  cases u <;> cases v <;> cases ref <;> cases cue <;> first | rfl | exact False.elim (ne rfl)

variable {pick : H → Bool} {h a b : H × H} {p : Pair S} {s : State S}

theorem readEq (r : Rule S) {board : Board S} {f : Bool → S} (split : Split pick h)
    (fit : Fits pick h board f) (cue : Bool) :
    read r pick h board cue = r.out (f cue) := by
  obtain ⟨l, t⟩ := fit cue
  unfold read vote responds
  dsimp only
  rw [votes _ _ _ _ _ split, l, t]
  exact select (fun i => r.out (f i)) _ _ _ _ split

private theorem address (u ref cue : Bool) :
    (u == (ref ^^ cue)) = ((ref ^^ u) == cue) := by
  cases u <;> cases ref <;> cases cue <;> rfl

private theorem settleFits (r : Rule S) {board : Board S} {f : Bool → S}
    (fit : Fits pick h board f) (cue ok : Bool) :
    Fits pick h (settle r pick h board cue ok) (fun i => r.update (f i) (i == cue) ok) := by
  intro base
  obtain ⟨l, t⟩ := fit cue
  unfold settle responds
  dsimp only
  rw [l, t, address, address]
  exact ⟨rfl, rfl⟩

def original (r : Rule S) (s : State S) (e : Event) : Report :=
  let sent := r.out (s.1 e.2)
  let tray := sent ^^ e.1
  let tool := r.out (s.2 tray)
  ⟨sent, tray, tool, tool == e.2⟩

def originalStep (r : Rule S) (s : State S) (e : Event) : State S := r.step e.1 s e.2

theorem sameReport (r : Rule S) (ha : Split pick a) (hb : Split pick b)
    (tracks : Tracks pick a b p s) (e : Event) :
    observe r pick a b p e = original r s e := by
  unfold observe
  rw [readEq r ha tracks.1]
  dsimp only
  rw [readEq r hb tracks.2]
  rfl

theorem tracksStep (r : Rule S) (ha : Split pick a) (hb : Split pick b)
    (tracks : Tracks pick a b p s) (e : Event) :
    Tracks pick a b (step r pick a b p e) (originalStep r s e) := by
  unfold step
  rw [sameReport r ha hb tracks e]
  exact ⟨settleFits r tracks.1 _ _, settleFits r tracks.2 _ _⟩

def reports {A : Type} (move : A → Event → A) (see : A → Event → Report) :
    A → List Event → List Report
  | _, [] => []
  | u, e :: es => see u e :: reports move see (move u e) es

private theorem continueRun (r : Rule S) (ha : Split pick a) (hb : Split pick b)
    (events : List Event) (tracks : Tracks pick a b p s) :
    Tracks pick a b (events.foldl (step r pick a b) p) (events.foldl (originalStep r) s) ∧
    reports (step r pick a b) (observe r pick a b) p events =
      reports (originalStep r) (original r) s events := by
  induction events generalizing p s with
  | nil => exact ⟨tracks, rfl⟩
  | cons e es ih =>
    obtain ⟨endState, tail⟩ := ih (tracksStep r ha hb tracks e)
    refine ⟨endState, ?_⟩
    rw [reports, reports, sameReport r ha hb tracks e, tail]

/-- Apply to any prefix to recover the full private states at that time.
The wiring can change on every job. -/
theorem simulation (r : Rule S) (pick : H → Bool) {a b : H × H}
    (ha : Split pick a) (hb : Split pick b) (events : List Event) :
    Tracks pick a b (events.foldl (step r pick a b) (start r))
      (events.foldl (originalStep r) r.start) ∧
    reports (step r pick a b) (observe r pick a b) (start r) events =
      reports (originalStep r) (original r) r.start events :=
  continueRun r ha hb events ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

def Perfect (r : Rule S) (pick : H → Bool) (a b : H × H) (w : Bool) (p : Pair S) : Prop :=
  ∀ x, (observe r pick a b p (w, x)).tool = x

theorem phasedWorks (pick : H → Bool) {a b : H × H}
    (ha : Split pick a) (hb : Split pick b) (w : Bool) :
    let first := [(w, false), (w, true), (w, false)]
    let more := [(!w, true), (!w, true), (!w, false), (!w, true)]
    let run := fun xs : List Event => xs.foldl (step phased pick a b) (start phased)
    Perfect phased pick a b w (run first) ∧
    Perfect phased pick a b (!w) (run (first ++ more)) := by
  intro first more run
  obtain ⟨learned, restored⟩ := Dao.Alignment.Quarantined.SwitchCapacity.fourWithoutAddress w
  constructor
  · intro x
    rw [sameReport phased ha hb (simulation phased pick ha hb first).1]
    exact learned x
  · intro x
    rw [sameReport phased ha hb (simulation phased pick ha hb (first ++ more)).1]
    exact restored x

/-! ## Intervening at a fixed physical position -/

def Changes (r : Rule S) (toggle : S → S) (pick : H → Bool) (h : H × H)
    (board : Board S) (cue : Bool) : Prop :=
  read r pick h { board with left := toggle board.left } cue ≠ read r pick h board cue

private theorem flipTest (key cue l t : Bool) :
    ((if key == cue then !l else t) ≠ (if key == cue then l else t) ↔ cue = key) := by
  cases key <;> cases cue <;> cases l <;>
    first
    | exact ⟨fun _ => rfl, fun _ e => Bool.noConfusion e⟩
    | exact ⟨fun h => False.elim (h rfl), fun e => Bool.noConfusion e⟩

private theorem changesIff (r : Rule S) (toggle : S → S)
    (flip : ∀ u, r.out (toggle u) = !r.out u) (split : Split pick h)
    (board : Board S) (ref : Bool) (stored : board.ref = some ref) (cue : Bool) :
    Changes r toggle pick h board cue ↔ cue = (ref ^^ pick h.1) := by
  unfold Changes read vote responds
  dsimp only
  rw [stored, votes _ _ _ _ _ split, votes _ _ _ _ _ split, flip, address]
  exact flipTest _ _ _ _

private theorem opposite (u v ref : Bool) (ne : u ≠ v) :
    (ref ^^ v) = !(ref ^^ u) := by
  cases u <;> cases v <;> cases ref <;> first | rfl | exact False.elim (ne rfl)

/-- Run the same first job twice, exchanging the sender's two histories
before the second run. Flip the *left* carrier's output after that job in
each run. Exactly opposite next cues are affected. -/
theorem intervention (r : Rule S) (toggle : S → S)
    (flip : ∀ u, r.out (toggle u) = !r.out u) (ha : Split pick a)
    (b : H × H) (w x : Bool) :
    let sender := fun h => (step r pick h b (start r) (w, x)).1
    let swapped := (a.2, a.1)
    ∀ cue, (Changes r toggle pick a (sender a) cue ↔ cue = (x ^^ pick a.1)) ∧
      (Changes r toggle pick swapped (sender swapped) cue ↔ cue = !(x ^^ pick a.1)) := by
  intro sender swapped cue
  have hb : Split pick swapped := fun eq => ha eq.symm
  refine ⟨changesIff r toggle flip ha (sender a) x rfl cue, ?_⟩
  rw [← opposite _ _ x ha]
  exact changesIff r toggle flip hb (sender swapped) x rfl cue


/-! ## Can both carriers prefer the same cue?

This converse concerns the voting architecture above. It uses no
decoder, no one-bit copy, and no variability of the wire after reversal.
The same pair of histories must be available to both workers.
-/

private theorem quiet (r : Rule S) (eq : pick a.1 = pick a.2)
    (u : Board S) (hu : u.ref = some false) (x : Bool) (miss : pick a.1 ≠ x) :
    read r pick a u x = false := by
  unfold read vote responds
  rw [hu,← eq]
  revert miss
  cases pick a.1 <;> cases x <;> intro h <;> first | rfl | exact False.elim (h rfl)

private theorem remember (r : Rule S) (es : List Event)
    (ha : p.1.ref = some false) (hb : p.2.ref = some false) :
    let q := es.foldl (step r pick a b) p
    q.1.ref = some false ∧ q.2.ref = some false := by
  induction es generalizing p with
  | nil => exact ⟨ha,hb⟩
  | cons e es ih =>
    rw [List.foldl_cons]
    apply ih
    · change some (p.1.ref.getD e.2) = _
      rw [ha]; rfl
    · change some (p.2.ref.getD _) = _
      rw [hb]; rfl

/-- After opening with job 0 on a straight wire, two equally assigned
carriers at each worker leave no route to full service on a crossed wire.
The private state type and local update are arbitrary. -/
theorem blocked (r : Rule S) (eq : pick a.1 = pick a.2) (es : List Event) :
    ¬ Perfect r pick a a true
      (((false,false) :: es).foldl (step r pick a a) (start r)) := by
  let init := step r pick a a (start r) (false,false)
  let last := es.foldl (step r pick a a) init
  have refs : last.1.ref = some false ∧ last.2.ref = some false := by
    apply remember
    · rfl
    · change some (read r pick a (start r).1 false ^^ false) = _
      unfold read vote
      dsimp only [start, Option.getD]
      rw [r.blank]
      cases responds pick a.1 false false <;> cases responds pick a.2 false false <;> rfl
  change ¬ Perfect r pick a a true last
  intro good
  have service (x : Bool) :
      read r pick a last.2 (read r pick a last.1 x ^^ true) = x := good x
  have one := service true
  cases e : pick a.1 with
  | false =>
    have ne : pick a.1 ≠ true := by rw [e]; intro h; cases h
    rw [quiet r eq _ refs.1 true ne] at one
    exact Bool.noConfusion ((quiet r eq _ refs.2 true ne).symm.trans one)
  | true =>
    have ne : pick a.1 ≠ false := by rw [e]; intro h; cases h
    have zero := service false
    rw [quiet r eq _ refs.1 false ne] at zero
    have both (y : Bool) : read r pick a last.2 y = false := by
      cases y
      · exact quiet r eq _ refs.2 false ne
      · exact zero
    rw [both] at one
    cases one

/-- All histories are drawn before the first vote. Ask for both jobs to
work after 010, and some continuation to restore service after reversal. -/
def Retrains (r : Rule S) (pair : H → H → Prop) (pick : H → Bool) : Prop :=
  ∀ (a b : H × H), pair a.1 a.2 → pair b.1 b.2 → ∀ w : Bool,
    let first := [(w,false),(w,true),(w,false)]
    let run := fun es : List Event => es.foldl (step r pick a b) (start r)
    Perfect r pick a b w (run first) ∧
      ∃ jobs : List Bool, Perfect r pick a b (!w)
        (run (first ++ jobs.map (fun x => (!w,x))))

theorem necessary (r : Rule S) {pair : H → H → Prop} (good : Retrains r pair pick) :
    ∀ i j, pair i j → pick i ≠ pick j := by
  intro i j e eq
  obtain ⟨jobs,ok⟩ := (good (i,j) (i,j) e e false).2
  exact blocked r (a := (i,j)) (pick := pick) eq
    ((false,true) :: (false,false) :: jobs.map (fun x => (true,x))) ok

theorem retrainsIff (pair : H → H → Prop) (pick : H → Bool) :
    Retrains phased pair pick ↔ ∀ i j, pair i j → pick i ≠ pick j := by
  constructor
  · exact necessary phased
  · intro split a b ha hb w
    obtain ⟨first,more⟩ := phasedWorks pick (a := a) (b := b)
      (split _ _ ha) (split _ _ hb) w
    exact ⟨first,[true,true,false,true],more⟩

end Dao.Alignment.Theory.FormedSwitch
