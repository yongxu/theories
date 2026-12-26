import Dao.Alignment.Theory.ResponseAndService
import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.FiniteResponse

set_option autoImplicit false
set_option genInjectivity false

/-!
# Perspective, Dialogue, Shared Attention, Dialogue Timing, and Joint Inquiry

**Main theorem.** `Perspective.coordinateIffPath`: Given a consistent log, a single move guarantees agreement between two positions if and only if they are connected by a path in the log graph.
**Main theorem.** `Dialogue.coordinateIff`: After a valid dialogue transcript, a single move guarantees agreement on a pair of keys if and only if every consistent assignment forces it.
**Main theorem.** `SharedAttention.scheduleIff`: A single common schedule satisfies every concern sharing a reading if and only if the cumulative load never exceeds each due date.
**Main theorem.** `DialogueTime.checkIff`: Given distinct channels and a consistent initial log, the executable checker accepts if and only if a timely responding policy exists.
**Main theorem.** `JointInquiry.separatesIff`: Given a complete list of channels, the masked readings determine the target if and only if no admissible failure scenario allows two different target values to agree.

Consolidated family module combining Perspective, Dialogue, SharedAttention, DialogueTime, JointInquiry.
-/

namespace Dao.Alignment.Theory.DialogueAndAttention

/-!
## Perspective: Predicting agreement, bringing it about, and recovering a position

*Key result:* `coordinateIffPath`: Given a consistent log, a single move guarantees agreement between two positions if and only if they are connected by a path in the log graph.

One encounter starts from two Boolean positions. We can ask whether they
agree. Both parties may respond, even simultaneously. A reply in the earlier
log compares two positions *before* this encounter. It is not a measurement
of any later state. No truthful world label or access to mental states is
assumed. A command to set a position is a stronger operation than a flip.
-/

namespace Perspective

open Dao.Core.Kernel.Continuation Dao.Core.Kernel.Unfolding
open Dao.Alignment.Theory.ResponseAndService.UnaskedResponse

abbrev Pair := Bool × Bool

def gap (s : Pair) : Bool := s.1 ^^ s.2

def agree (_ : Unit) (s : Pair) : Prop := gap s = false

/-- The command specifies which sides change, with no access to either bit. -/
def move (s a : Pair) : Pair := (s.1 ^^ a.1, s.2 ^^ a.2)

theorem gapMove (s a : Pair) : gap (move s a) = (gap s ^^ gap a) := by
  obtain ⟨x, y⟩ := s
  obtain ⟨u, v⟩ := a
  cases x <;> cases y <;> cases u <;> cases v <;> rfl

private theorem readGap {A : Type} {step : Pair → A → Pair} {s t : Pair}
    (h : Same step agree s t) : gap s = gap t := by
  have e : gap s = false ↔ gap t = false := sameNow h ()
  cases l : gap s <;> cases r : gap t
  · rfl
  · cases (r.symm.trans (e.mp l))
  · cases (l.symm.trans (e.mpr r))
  · rfl

/-- A whole script of coupled responses may depend on the current disagreement.
No such script can read orientation. The response law is supplied, not learned. -/
def respond (s : Pair) (rule : Bool → Pair) : Pair := move s (rule (gap s))

theorem sameIffGap (s t : Pair) : Same respond agree s t ↔ gap s = gap t := by
  refine ⟨readGap, sameOfClosed (fun p q => gap p = gap q) ?_ ?_ s t⟩
  · intro p q eq _
    exact ⟨fun h => eq.symm.trans h, fun h => eq.trans h⟩
  · intro p q eq rule
    unfold respond
    rw [gapMove, gapMove, eq]

/-- Copying is computed from the comparison. Simultaneous attempts to match
the other exchange the two positions. An observer of agreement alone cannot
tell this apart from both parties ignoring one another. -/
theorem copyBoth (s : Pair) :
    respond s (fun d => (d, d)) = (s.2, s.1) ∧
    Same respond agree (respond s (fun d => (d, d))) s ∧
    agree () (respond s (fun d => (false, d))) := by
  refine ⟨?_, (sameIffGap _ _).mpr ?_, ?_⟩ <;>
    obtain ⟨x, y⟩ := s <;> cases x <;> cases y <;> rfl

/-- Setting the right position to a fixed value can expose the left position.
This action presupposes delivery and uptake. -/
def tell (s : Pair) (v : Bool) : Pair := (s.1, v)

theorem sameWithTell (s t : Pair) :
    Same (extendStep respond tell) agree s t ↔ s = t := by
  constructor
  · intro h
    have e := readGap h
    have d := readGap (sameStep h (.inr false))
    obtain ⟨x, y⟩ := s
    obtain ⟨u, v⟩ := t
    cases x <;> cases y <;> cases u <;> cases v <;>
      solve | rfl | cases d | cases e
  · intro h
    cases h
    exact fun _ => Iff.rfl

variable {X : Type} {log : List (Reply X)} {f : X → Bool}

/-- Even an unlimited supply of relative comparisons leaves an alternative. -/
theorem complementFits (fit : Fits log f) : Fits log (fun x => !(f x)) := by
  intro e mem
  have inv : (!(f e.left) ^^ !(f e.right)) = (f e.left ^^ f e.right) := by
    cases f e.left <;> cases f e.right <;> rfl
  exact inv.trans (fit e mem)

/-- Predicting agreement after *all* possible messages of specific content
is impossible from comparisons alone, even if every pair was compared. -/
theorem tellSeparates (fit : Fits log f) (x y : X) :
    ∃ g, Fits log g ∧ Same respond agree (f x, f y) (g x, g y) ∧
      ¬ Same (extendStep respond tell) agree (f x, f y) (g x, g y) := by
  refine ⟨_, complementFits fit, (sameIffGap _ _).mpr ?_, fun h => ?_⟩
  · unfold gap
    dsimp only
    cases f x <;> cases f y <;> rfl
  · have eq : f x = !(f x) := congrArg Prod.fst ((sameWithTell _ _).mp h)
    cases e : f x <;> rw [e] at eq <;> cases eq

private theorem moveSucceeds (s a : Pair) : agree () (move s a) ↔ gap s = gap a := by
  unfold agree
  rw [gapMove]
  cases gap s <;> cases gap a <;> decide

variable [DecidableEq X]

/-- One common command has to work across every compatible assignment.
The witness can be obtained from the receiver's computed answer. -/
theorem coordinateIffPath (possible : ∃ f, Fits log f) (x y : X) :
    (∃ a, ∀ g, Fits log g → agree () (move (g x, g y) a)) ↔ Reach (graph log) x y := by
  refine Iff.trans ?_ (answersIffPath log x y)
  constructor
  · rintro ⟨a, ok⟩
    exact ⟨gap a, (answerIffAgreement possible x y _).mpr
      fun g fit => (moveSucceeds _ _).mp (ok g fit)⟩
  · rintro ⟨b, got⟩
    refine ⟨(false, b), fun g fit => (moveSucceeds _ _).mpr ?_⟩
    exact ((answerIffAgreement possible x y b).mp got g fit).trans
      (show b = gap (false, b) by cases b <;> rfl)

/-- The same reachability condition settles ALL later relative tests. -/
theorem predictIffPath (fit : Fits log f) (x y : X) :
    (∀ g, Fits log g → Same respond agree (f x, f y) (g x, g y)) ↔
      Reach (graph log) x y := by
  refine Iff.trans ?_ (answersIffPath log x y)
  have possible : ∃ g, Fits log g := ⟨_, fit⟩
  constructor
  · intro ok
    exact ⟨_, (answerIffAgreement possible x y (f x ^^ f y)).mpr
      fun g hg => ((sameIffGap _ _).mp (ok g hg)).symm⟩
  · rintro ⟨b, got⟩ g hg
    have known := (answerIffAgreement possible x y b).mp got
    exact (sameIffGap _ _).mpr ((known f fit).trans (known g hg).symm)

private theorem complementOfNe (a b : Bool) (ne : ¬ a = b) : (!a) = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (ne rfl)

private theorem complementGap (a b : Bool) : gap (!a, !b) = gap (a, b) := by
  cases a <;> cases b <;> rfl

private theorem pairOfGap (a b c : Bool) (eq : gap (a, b) = gap (a, c)) :
    (a, b) = (a, c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | cases eq

/-- Knowing one's own position is enough to impose agreement even with
no path. Predicting all possible outcomes of communication still costs a path. -/
theorem withOwn (fit : Fits log f) (x y : X) :
    (∀ g : X → Bool, g x = f x → agree () (tell (g x, g y) (f x))) ∧
    ((∀ g, Fits log g → g x = f x →
       Same (extendStep respond tell) agree (f x, f y) (g x, g y)) ↔ Reach (graph log) x y) := by
  constructor
  · intro g eq
    rw [eq]
    cases f x <;> rfl
  constructor
  · intro ok
    refine (predictIffPath fit x y).mp ?_
    intro g hg
    apply (sameIffGap _ _).mpr
    by_cases eq : g x = f x
    · exact congrArg gap ((sameWithTell _ _).mp (ok g hg eq))
    · have p := (sameWithTell _ _).mp (ok _ (complementFits hg)
        (complementOfNe _ _ eq))
      exact (congrArg gap p).trans (complementGap _ _)
  · intro path g hg eq
    have d := (sameIffGap _ _).mp ((predictIffPath fit x y).mpr path g hg)
    apply (sameWithTell _ _).mpr
    rw [eq] at d ⊢
    exact pairOfGap _ _ _ d

end Perspective

/-!
## Dialogue: What survives an encounter in which the other party may decline?

*Key result:* `coordinateIff`: After a valid dialogue transcript, a single move guarantees agreement on a pair of keys if and only if every consistent assignment forces it.

A key may name a person, circumstance AND time. The unknown table fixes a
Boolean position for each such key, not one lifelong position per person.
A question tests a pair. The admissible responses (including silence) can
depend on that comparison and on the entire public history through the tree.
No probabilities or preference among admissible responses are supplied.

The locality assumption is substantive. On a given path, each reply is
constrained by one comparison only, with no extra private state linking the
choices. A public promise, for example, need not constrain a private judgment.
If a promise is known to imply something about it, say how in the permissions.
-/

namespace Dialogue

open Dao.Alignment.Theory.ResponseAndService.UnaskedResponse Perspective
open Dao.Core.Kernel.Unfolding

abbrev Message := Option Bool

structure Question (X : Type) where
  left : X
  right : X
  allows : Bool → Message → Bool
  /-- Blocked branches would silently discard people. Model an exit,
  timeout or refusal as an actual response with its own continuation. -/
  enabled : ∀ b, ∃ m, allows b m = true

inductive Talk (X : Type) where
  | stop
  | ask (q : Question X) (next : Message → Talk X)

variable {X : Type}

/-- A transcript includes silences. The public tree determines which
question was asked, including all follow-ups, from its previous replies. -/
def Possible (f : X → Bool) : Talk X → List Message → Prop
  | .stop, t => t = []
  | .ask _ _, [] => False
  | .ask q next, m :: t =>
    q.allows (f q.left ^^ f q.right) m = true ∧ Possible f (next m) t

/-- Includes the empty prefix at every node, even before a refusal. -/
def Prefix (f : X → Bool) : Talk X → List Message → Prop
  | .stop, [] => True
  | .ask _ _, [] => True
  | .stop, _ :: _ => False
  | .ask q next, m :: t =>
    q.allows (f q.left ^^ f q.right) m = true ∧ Prefix f (next m) t

private theorem emptyPrefix (f : X → Bool) (d : Talk X) : Prefix f d [] := by
  cases d <;> exact True.intro

theorem completion (f : X → Bool) (d : Talk X) (t : List Message)
    (h : Prefix f d t) : ∃ u, Possible f d (t ++ u) := by
  induction d generalizing t with
  | stop =>
    cases t with
    | nil => exact ⟨[], rfl⟩
    | cons => exact False.elim h
  | ask q next ih =>
    cases t with
    | nil =>
      obtain ⟨m, ok⟩ := q.enabled (f q.left ^^ f q.right)
      obtain ⟨u, rest⟩ := ih m [] (emptyPrefix _ _)
      exact ⟨m :: u, ok, rest⟩
    | cons m t =>
      obtain ⟨u, rest⟩ := ih m t h.2
      exact ⟨u, h.1, rest⟩

abbrev Record (X : Type) := Option (List (Reply X))

def Explains (f : X → Bool) : Record X → Prop
  | none => False
  | some log => Fits log f

variable [DecidableEq X]

/-- No choice among outcomes is made for the speaker. Both bits may
allow the observed message. In that case it adds no constraint. -/
def add (q : Question X) (m : Message) (log : List (Reply X)) : Record X :=
  if q.allows false m = q.allows true m then
    if q.allows true m then some log else none
  else
    let e : Reply X := ⟨q.left, q.right, q.allows true m⟩
    if conflict log e then none else some (e :: log)

/-- Start from a consistent prior. The same procedure works from the empty
list. Only comparisons forced by the observed path are merged. -/
def replay : Talk X → List Message → List (Reply X) → Record X
  | .stop, [], log => some log
  | .stop, _ :: _, _ => none
  | .ask _ _, [], _ => none
  | .ask q next, m :: t, log =>
    match add q m log with
    | none => none
    | some l => replay (next m) t l

variable {log : List (Reply X)} {f : X → Bool}

private theorem freshOrKnown (prior : ∃ g, Fits log g) (e : Reply X)
    (safe : conflict log e ≠ true) : ∃ g, Fits (e :: log) g := by
  obtain ⟨g, fit⟩ := prior
  cases h : answer log e.left e.right with
  | none =>
    exact (bridgeReply ⟨_, fit⟩ e h (answerOfPath fit (.refl _ e.left))
      (answerOfPath fit (.refl _ e.right))).1
  | some b =>
    have eq : b = e.changed := by
      by_cases eq : b = e.changed
      · exact eq
      · have opp : b = !e.changed := by
          revert eq
          cases b <;> cases e.changed <;> intro eq <;> first | rfl | exact (eq rfl).elim
        exact (safe (decide_eq_true (h.trans (congrArg some opp)))).elim
    refine ⟨g, ?_⟩
    intro t mem
    cases mem with
    | head => exact ((answerIffAgreement ⟨_, fit⟩ _ _ _).mp h _ fit).trans eq
    | tail _ t => exact fit _ t

private theorem push (prior : ∃ g, Fits log g) (e : Reply X) :
    let out := if conflict log e then none else some (e :: log)
    (∀ g, Explains g out ↔ Fits log g ∧ (g e.left ^^ g e.right) = e.changed) ∧
    (∀ l, out = some l → ∃ g, Fits l g) := by
  have join (g : X → Bool) : Fits (e :: log) g ↔
      Fits log g ∧ (g e.left ^^ g e.right) = e.changed := by
    refine ⟨fun h => ⟨fun t m => h t (.tail _ m), h e (.head _)⟩, ?_⟩
    rintro ⟨fit, bit⟩ t m
    cases m with
    | head => exact bit
    | tail _ h => exact fit _ h
  dsimp only
  cases h : conflict log e
  · exact ⟨join, fun l eq => Option.some.inj eq ▸
      freshOrKnown prior e (fun eq => Bool.false_ne_true (h.symm.trans eq))⟩
  · exact ⟨fun g => ⟨False.elim, fun both =>
      (conflictIff prior e).mp h ⟨g, (join g).mpr both⟩⟩, fun _ e => nomatch e⟩

private theorem addSpec (prior : ∃ g, Fits log g) (q : Question X) (m : Message) :
    (∀ g, Explains g (add q m log) ↔
      Fits log g ∧ q.allows (g q.left ^^ g q.right) m = true) ∧
    (∀ l, add q m log = some l → ∃ g, Fits l g) := by
  have bit (g : X → Bool) :
      q.allows (g q.left ^^ g q.right) m =
        if (g q.left ^^ g q.right) then q.allows true m else q.allows false m := by
    cases (g q.left ^^ g q.right) <;> rfl
  unfold add
  cases a : q.allows false m <;> cases b : q.allows true m
  · refine ⟨fun g => ⟨False.elim, fun h => ?_⟩, fun _ e => nomatch e⟩
    have h := h.2
    rw [bit g, a, b] at h
    split at h <;> cases h
  · have h := push prior ⟨q.left, q.right, true⟩
    refine ⟨fun g => (h.1 g).trans ?_, h.2⟩
    rw [bit g, a, b]
    change (Fits log g ∧ (g q.left ^^ g q.right) = true) ↔ _
    cases (g q.left ^^ g q.right) <;> exact Iff.rfl
  · have h := push prior ⟨q.left, q.right, false⟩
    refine ⟨fun g => (h.1 g).trans ?_, h.2⟩
    rw [bit g, a, b]
    change (Fits log g ∧ (g q.left ^^ g q.right) = false) ↔ _
    cases (g q.left ^^ g q.right)
    · exact ⟨fun h => ⟨h.1,rfl⟩, fun h => ⟨h.1,rfl⟩⟩
    · exact ⟨(fun h => nomatch h.2), (fun h => nomatch h.2)⟩
  · refine ⟨fun g => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩, ?_⟩
    · rw [bit g, a, b]
      split <;> rfl
    · intro l eq
      cases eq
      exact prior

/-- Exact representation of every candidate, with a witness whenever
replay returns a record. A conflict is distinct from an unresolved question. -/
theorem replaySpec (prior : ∃ g, Fits log g) (d : Talk X) (t : List Message) :
    (∀ g, Explains g (replay d t log) ↔ Fits log g ∧ Possible g d t) ∧
    (∀ l, replay d t log = some l → ∃ g, Fits l g) := by
  induction d generalizing t log with
  | stop =>
    cases t with
    | nil =>
      exact ⟨fun _ => ⟨fun fit => ⟨fit, rfl⟩, fun both => both.1⟩,
        fun _ h => Option.some.inj h ▸ prior⟩
    | cons => exact ⟨fun _ => ⟨False.elim, (fun h => nomatch h.2)⟩, fun _ h => nomatch h⟩
  | ask q next ih =>
    cases t with
    | nil => exact ⟨fun _ => ⟨False.elim, fun h => h.2⟩, fun _ h => nomatch h⟩
    | cons m t =>
      obtain ⟨step, ok⟩ := addSpec prior q m
      rw [replay]
      cases h : add q m log with
      | none =>
        refine ⟨fun g => ⟨False.elim, fun both => ?_⟩, fun _ e => nomatch e⟩
        have bad := (step g).mpr ⟨both.1, both.2.1⟩
        rw [h] at bad
        exact bad
      | some l =>
        obtain ⟨rest, valid⟩ := ih m (ok l h) t
        refine ⟨fun g => (rest g).trans ?_, valid⟩
        have a := step g
        rw [h] at a
        exact ⟨fun r => ⟨(a.mp r.1).1, (a.mp r.1).2, r.2⟩,
          fun r => ⟨a.mpr ⟨r.1, r.2.1⟩, r.2.2⟩⟩

variable {d : Talk X} {t : List Message} {l : List (Reply X)}

theorem rejectedIff (prior : ∃ g, Fits log g) :
    replay d t log = none ↔ ¬ ∃ g, Fits log g ∧ Possible g d t := by
  have spec := replaySpec prior d t
  constructor
  · rintro h ⟨g, both⟩
    have bad := (spec.1 g).mpr both
    rw [h] at bad
    exact bad
  · intro impossible
    cases h : replay d t log with
    | none => rfl
    | some l =>
      obtain ⟨g, fit⟩ := spec.2 l h
      have eq := spec.1 g
      rw [h] at eq
      exact (impossible ⟨_, eq.mp fit⟩).elim

/-- On an accepted transcript, the same algorithm answers questions about
unasked pairs, including the same person at two different moments. -/
theorem answerIff (prior : ∃ g, Fits log g) (ok : replay d t log = some l)
    (x y : X) (b : Bool) :
    answer l x y = some b ↔
    ∀ g, Fits log g → Possible g d t → (g x ^^ g y) = b := by
  have spec := replaySpec prior d t
  refine (answerIffAgreement (spec.2 _ ok) x y b).trans ?_
  constructor
  · intro h g fit rt
    have e := (spec.1 g).mpr ⟨fit, rt⟩
    rw [ok] at e
    exact h g e
  · intro h g fit
    have e := spec.1 g
    rw [ok] at e
    exact h g (e.mp fit).1 (e.mp fit).2

/-- One common choice can bring the pair into agreement precisely under
the same condition that lets us tell whether it was already in agreement. -/
theorem coordinateIff (prior : ∃ g, Fits log g) (ok : replay d t log = some l)
    (x y : X) :
    (∃ a, ∀ g, Fits log g → Possible g d t → agree () (move (g x, g y) a)) ↔
      Reach (graph l) x y := by
  have spec := replaySpec prior d t
  refine Iff.trans ?_ (coordinateIffPath (spec.2 l ok) x y)
  constructor
  · rintro ⟨a, works⟩
    refine ⟨a, fun g fit => ?_⟩
    have e := spec.1 g
    rw [ok] at e
    exact works _ (e.mp fit).1 (e.mp fit).2
  · rintro ⟨a, works⟩
    refine ⟨a, fun g fit rt => ?_⟩
    have e := (spec.1 g).mpr ⟨fit, rt⟩
    rw [ok] at e
    exact works _ e

/-- Along one branch each question has a message allowed under either
comparison. Only a single such continuation must itself admit evasion. -/
inductive Evasion : Talk X → Prop where
  | stop : Evasion .stop
  | ask {q : Question X} {next : Message → Talk X} (m : Message)
      (both : ∀ b, q.allows b m = true) (rest : Evasion (next m)) :
      Evasion (.ask q next)

omit [DecidableEq X] in
theorem commonTrace (hide : Evasion d) : ∃ t, ∀ g, Possible g d t := by
  induction hide with
  | stop => exact ⟨[], fun _ => rfl⟩
  | ask m both _ ih =>
    obtain ⟨t, all⟩ := ih
    exact ⟨m :: t, fun g => ⟨both _, all g⟩⟩

/-- A single reachable route of optional non-disclosure suffices. A reader
may use the entire transcript, but cannot guarantee any new comparison. -/
theorem guaranteedIff (prior : ∃ g, Fits log g) (hide : Evasion d) (x y : X) :
    (∃ read : List Message → Bool,
      ∀ g, Fits log g → ∀ t, Possible g d t → (g x ^^ g y) = read t) ↔
    Reach (graph log) x y := by
  refine Iff.trans ?_ (answersIffPath _ _ _)
  constructor
  · rintro ⟨read, works⟩
    obtain ⟨u, all⟩ := commonTrace hide
    exact ⟨read u, (answerIffAgreement prior _ _ _).mpr fun g fit => works g fit u (all g)⟩
  · rintro ⟨b, found⟩
    exact ⟨fun _ => b, fun g fit _ _ => (answerIffAgreement prior _ _ _).mp found g fit⟩

/-- A comparison may be possible even if it cannot yet be certified.
In particular, the failure to rule it out has a constructive witness. -/
theorem possibleBitIff (prior : ∃ g, Fits log g) (ok : replay d t log = some l)
    (x y : X) (b : Bool) :
    (∃ g, Fits log g ∧ Possible g d t ∧ (g x ^^ g y) = b) ↔
      answer l x y ≠ some (!b) := by
  constructor
  · rintro ⟨g, fit, rt, eq⟩ bad
    have h := eq.symm.trans ((answerIff prior ok _ _ _).mp bad _ fit rt)
    cases b <;> cases h
  · intro ne
    have spec := replaySpec prior d t
    obtain ⟨g, fit⟩ := spec.2 l ok
    have give (w : X → Bool) (hw : Fits l w) (eq : (w x ^^ w y) = b) :
        ∃ u, Fits log u ∧ Possible u d t ∧ (u x ^^ u y) = b := by
      have h := spec.1 w
      rw [ok] at h
      exact ⟨w, (h.mp hw).1, (h.mp hw).2, eq⟩
    by_cases eq : (g x ^^ g y) = b
    · exact give g fit eq
    · have opp : (g x ^^ g y) = !b := by
        revert eq
        cases (g x ^^ g y) <;> cases b <;> intro h <;> first | rfl | exact (h rfl).elim
      cases val : answer l x y with
      | some a =>
        have path := (answersIffPath _ _ _).mp ⟨a, val⟩
        exact (ne ((answerOfPath fit path).trans (congrArg some opp))).elim
      | none =>
        obtain ⟨w, hw, change⟩ := flipComponent fit val
        refine give w hw (change.trans ?_)
        rw [opp]
        cases b <;> rfl

namespace FollowUp

/-- Two keys stand for an earlier and a later judgment. A public request
sets only the visible action. Consent to an independent trial is optional.
If accepted, the trial is assumed to reveal the comparison faithfully. -/
def invitation (askAgain : Bool) : Talk Bool :=
  .ask ⟨false, true, fun _ m => decide (m = some true), fun _ => ⟨some true, rfl⟩⟩ fun _ =>
    if askAgain then
      .ask ⟨false, true, fun b m => decide (m = none ∨ m = some b),
        fun _ => ⟨none,rfl⟩⟩ fun _ => .stop
    else .stop

/-- Identical public compliance. The independent trial can show change,
persistence or neither. A missing entry differs from an observed refusal. -/
theorem readings :
    replay (invitation false) [some true] [] = some [] ∧
    replay (invitation true) [some true, none] [] = some [] ∧
    replay (invitation true) [some true, some false] [] = some [⟨false,true,false⟩] ∧
    replay (invitation true) [some true, some true] [] = some [⟨false,true,true⟩] ∧
    replay (invitation true) [some true] [] = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

end FollowUp

/-- A raw prior is checked from oldest to newest for compatibility.
The Boolean decision, unlike an assumption of prior consistency, can
also be applied when there is no candidate assignment at all. -/
def consistent : List (Reply X) → Bool
  | [] => true
  | e :: l => if consistent l then !(conflict l e) else false

theorem consistentIff (l : List (Reply X)) : consistent l = true ↔ ∃ g, Fits l g := by
  induction l with
  | nil => exact ⟨fun _ => ⟨fun _ => false, fun _ m => nomatch m⟩, fun _ => rfl⟩
  | cons e l ih =>
    change (if consistent l then !(conflict l e) else false) = true ↔ _
    constructor
    · intro h
      cases eq : consistent l with
      | false => rw [eq] at h; cases h
      | true =>
        apply freshOrKnown (ih.mp eq)
        intro bad
        rw [eq, bad] at h
        cases h
    · rintro ⟨g, fit⟩
      have prior : ∃ g, Fits l g := ⟨g, fun _ m => fit _ (.tail _ m)⟩
      rw [ih.mpr prior]
      cases eq : conflict l e with
      | false => rfl
      | true => exact ((conflictIff prior e).mp eq ⟨g, fit⟩).elim

end Dialogue

/-!
## SharedAttention: One schedule for several concerns

*Key result:* `scheduleIff`: A single common schedule satisfies every concern sharing a reading if and only if the cumulative load never exceeds each due date.

A row can stand for a possible world, a concern in that world and one of
its deadlines. A reading is available before service starts. Rows with the
same reading must use one schedule, with no further feedback. At most one
channel can be served per slot. Every service can start immediately, and
its credit persists for all rows using that channel. Separate channels
consume separate slots. There is no claim here that a biological drive
has this form, or that the lower bounds, channels or readings are known.

The old seven conjuncts of `FullLivingMindLaw` have separate processes.
Here the action in `Observation.Response.Shared` is an actual sequence
of slots. A finite set of inequalities decides if such a rule exists.
-/

namespace SharedAttention

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.FiniteResponse (findOrRefute)
open Dao.Core.Kernel.Observation.Response (Common Shared)

universe u v w
variable {S : Type u} {Q : Type v} {C : Type w}

/-- A slot may be left idle. Slot 0 counts toward deadline 1. -/
abbrev Schedule (C : Type w) := Nat → Option C

variable [DecidableEq C]

def credit : Option C → C → Nat
  | none, _ => 0
  | some i, c => if c = i then 1 else 0

def served (p : Schedule C) : Nat → C → Nat
  | 0, _ => 0
  | t + 1, c => served p t c + credit (p t) c

private theorem creditSome (i c : C) :
    credit (some i) c = if c = i then 1 else 0 := rfl

private theorem servedSucc (p : Schedule C) (t : Nat) (c : C) :
    served p (t + 1) c = served p t c + credit (p t) c := rfl

private theorem oneSlot (cs : List C) (distinct : Distinct cs) (a : Option C) :
    total cs (credit a) ≤ 1 := by
  cases a with
  | none => exact Nat.le_trans (Nat.le_of_eq (totalZero cs)) (Nat.zero_le _)
  | some i =>
    induction cs with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      change credit (some i) c + total cs (credit (some i)) ≤ 1
      by_cases e : c = i
      · have zero : total cs (credit (some i)) = 0 := totalEqZero (by
          intro j mem
          exact if_neg (fun h : j = i => distinct.1 ((h.trans e.symm) ▸ mem)))
        rw [zero, creditSome, if_pos e]
        exact Nat.le_refl _
      · rw [creditSome, if_neg e, Nat.zero_add]
        exact ih distinct.2

private theorem servedBound (cs : List C) (distinct : Distinct cs) (p : Schedule C) :
    ∀ n, total cs (served p n) ≤ n
  | 0 => Nat.le_of_eq (totalZero cs)
  | n + 1 =>
    Nat.le_trans (Nat.le_of_eq (totalAdd (served p n) (credit (p n)) cs))
      (Nat.add_le_add (servedBound cs distinct p n) (oneSlot cs distinct (p n)))

private theorem servedMono (p : Schedule C) {m n : Nat} (le : m ≤ n) (c : C) :
    served p m c ≤ served p n c := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem samePast {p q : Schedule C} (n : Nat) (c : C)
    (same : ∀ i, i < n → p i = q i) : served p n c = served q n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [servedSucc, servedSucc, ih (fun i hi => same i (Nat.lt_succ_of_lt hi)), same n (Nat.lt_succ_self n)]

/-- Work backwards. If the target exceeds what was due one slot earlier,
reserve one such unit for the last slot. Otherwise leave that slot idle. -/
private theorem lastSlot (cs : List C)
    (lo hi : C → Nat) (n : Nat)
    (le : ∀ c, c ∈ cs → lo c ≤ hi c)
    (before : total cs lo ≤ n) (after : total cs hi ≤ n + 1) :
    ∃ a : Option C, ∃ prev : C → Nat, total cs prev ≤ n ∧
      ∀ c, c ∈ cs → lo c ≤ prev c ∧ prev c + credit a c = hi c := by
  match findOrRefute (fun c => lo c < hi c) cs with
  | .inr miss =>
    exact ⟨none, lo, before, fun c m =>
      ⟨Nat.le_refl _, Nat.le_antisymm (le c m) (Nat.ge_of_not_lt (miss.down c m))⟩⟩
  | .inl ⟨i, mem, lt⟩ =>
    let prev := fun c => if c = i then hi c - 1 else hi c
    have step : ∀ c, c ∈ cs → lo c ≤ prev c ∧ prev c + credit (some i) c = hi c := by
      intro c m
      by_cases e : c = i
      · subst c
        have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
        have recov := subAddCancel pos
        unfold prev
        rw [if_pos rfl, creditSome, if_pos rfl]
        exact ⟨leOfAddLeAddRight 1 (Nat.le_trans lt (Nat.le_of_eq recov.symm)), recov⟩
      · unfold prev
        rw [if_neg e, creditSome, if_neg e]
        exact ⟨le c m, rfl⟩
    refine ⟨some i, prev, ?_, step⟩
    have one : 1 ≤ total cs (credit (some i)) := by
      have h := leTotalOfMem (q := credit (some i)) mem
      rw [creditSome, if_pos rfl] at h
      exact h
    have sum : total cs prev + total cs (credit (some i)) = total cs hi :=
      (totalAdd prev (credit (some i)) cs).symm.trans
        (totalCongrOn (fun c m => (step c m).2))
    exact leOfAddLeAddRight 1 (Nat.le_trans (Nat.add_le_add_left one _)
      (Nat.le_trans (Nat.le_of_eq sum) after))

/-- Construct a schedule reaching the specified final vector while meeting
every earlier cumulative lower bound. No search through schedules. -/
private theorem realize (cs : List C) (low : Nat → C → Nat)
    (mono : ∀ t c, low t c ≤ low (t + 1) c)
    (room : ∀ t, total cs (low t) ≤ t) (n : Nat) (top : C → Nat)
    (fits : total cs top ≤ n) (enough : ∀ c, c ∈ cs → low n c ≤ top c) :
    ∃ p : Schedule C, (∀ c, c ∈ cs → served p n c = top c) ∧
      ∀ t, t ≤ n → ∀ c, c ∈ cs → low t c ≤ served p t c := by
  induction n generalizing top with
  | zero =>
    have zero : ∀ c, c ∈ cs → top c ≤ 0 := fun c m =>
      Nat.le_trans (leTotalOfMem m) fits
    refine ⟨fun _ => none, fun c m => Nat.le_antisymm (Nat.zero_le _) (zero c m), ?_⟩
    intro t ht c m
    cases ht
    exact Nat.le_trans (enough c m) (zero c m)
  | succ n ih =>
    obtain ⟨a, prev, cap, step⟩ := lastSlot cs (low n) top n
      (fun c m => Nat.le_trans (mono n c) (enough c m)) (room n) fits
    obtain ⟨p, final, prior⟩ := ih prev cap (fun c m => (step c m).1)
    let q := fun i => if i = n then a else p i
    have past : ∀ t, t ≤ n → ∀ c, served q t c = served p t c :=
      fun t ht c => samePast t c (fun _ lt => if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt ht)))
    have finish : ∀ c, c ∈ cs → served q (n + 1) c = top c := by
      intro c m
      have last : q n = a := if_pos rfl
      rw [servedSucc, past n (Nat.le_refl _) c, final c m, last]
      exact (step c m).2
    refine ⟨q, finish, ?_⟩
    intro t ht c m
    cases Nat.lt_or_ge n t with
    | inl lt =>
      rw [Nat.le_antisymm ht lt, finish c m]
      exact enough c m
    | inr h => exact Nat.le_trans (prior t h c m) (Nat.le_of_eq (past t h c).symm)

variable (cs : List C) (due : S → Nat) (need : S → C → Nat)

/-- Row `s` requires these cumulative minima, all due within `due s` slots. -/
def meets (s : S) (p : Schedule C) : Prop :=
  ∀ c, c ∈ cs → need s c ≤ served p (due s) c

variable [DecidableEq Q] (see : S → Q)

/-- Maximum required credit on a channel across rows already due at the
given reading. Peaks on different channels can come from different rows. -/
def peak (z : Q) (t : Nat) (c : C) : List S → Nat
  | [] => 0
  | s :: rows =>
    if see s = z ∧ due s ≤ t then natMax (need s c) (peak z t c rows)
    else peak z t c rows

variable (rows : List S)

omit [DecidableEq C] in
private theorem peakCons (z : Q) (t : Nat) (c : C) (s : S) (ss : List S) :
    peak due need see z t c (s :: ss) =
      if see s = z ∧ due s ≤ t then natMax (need s c) (peak due need see z t c ss)
      else peak due need see z t c ss := rfl

omit [DecidableEq C] in
theorem peakLe (z : Q) (t : Nat) (c : C) (k : Nat) :
    peak due need see z t c rows ≤ k ↔
      ∀ s, s ∈ rows → see s = z → due s ≤ t → need s c ≤ k := by
  induction rows with
  | nil => exact ⟨fun _ _ m => (nomatch m), fun _ => Nat.zero_le _⟩
  | cons s rows ih =>
    by_cases hit : see s = z ∧ due s ≤ t
    · rw [peakCons, if_pos hit]
      refine ⟨?_, fun all => natMaxLe (all s (.head _) hit.1 hit.2)
        (ih.mpr (fun r m => all r (.tail s m)))⟩
      intro le r m
      cases m with
      | head => exact fun _ _ => Nat.le_trans (leNatMaxLeft _ _) le
      | tail _ rest => exact ih.mp (Nat.le_trans (leNatMaxRight _ _) le) r rest
    · rw [peakCons, if_neg hit]
      refine ⟨?_, fun all => ih.mpr (fun r m => all r (.tail s m))⟩
      intro le r m
      cases m with
      | head => exact fun eq d => (hit ⟨eq, d⟩).elim
      | tail _ rest => exact ih.mp le r rest

omit [DecidableEq C] in
private theorem reachesPeak (z : Q) (t : Nat) (c : C) (s : S) (m : s ∈ rows)
    (eq : see s = z) (le : due s ≤ t) :
    need s c ≤ peak due need see z t c rows :=
  (peakLe due need see rows z t c _).mp (Nat.le_refl _) s m eq le

/-- Distinct channels compete for slots. Service on the same channel
satisfies several lower bounds at once. -/
def load (z : Q) (t : Nat) : Nat :=
  total cs (fun c => peak due need see z t c rows)

/-- The lower bound from rows already due at `t` applies to every common schedule,
including ones that act on future needs in advance. -/
theorem loadLeServed {z : Q} {p : Schedule C}
    (ok : Common (· ∈ rows) see (meets cs due need) z p) (t : Nat) :
    load cs due need see rows z t ≤ total cs (served p t) :=
  totalLe cs fun c mc => (peakLe due need see rows z t c _).mpr
    (fun s m eq le => Nat.le_trans (ok s m eq c mc) (servedMono p le c))

omit [DecidableEq C] in
/-- Testing only listed deadlines suffices. Between two of them the
required work cannot grow. -/
private theorem allTimes
    (test : ∀ s, s ∈ rows → load cs due need see rows (see s) (due s) ≤ due s)
    (z : Q) (t : Nat) : load cs due need see rows z t ≤ t := by
  induction t with
  | zero =>
    match findOrRefute (fun s => see s = z ∧ due s = 0) rows with
    | .inl ⟨s, m, eq, d⟩ => exact eq ▸ d ▸ test s m
    | .inr miss =>
      have h : load cs due need see rows z 0 ≤ total cs (fun _ => 0) :=
        totalLe cs fun c _ => (peakLe due need see rows z 0 c _).mpr
          (fun s m eq le => (miss.down s m ⟨eq, Nat.le_antisymm le (Nat.zero_le _)⟩).elim)
      exact Nat.le_trans h (Nat.le_of_eq (totalZero cs))
  | succ t ih =>
    match findOrRefute (fun s => see s = z ∧ due s = t + 1) rows with
    | .inl ⟨s, m, eq, d⟩ => exact eq ▸ d ▸ test s m
    | .inr miss =>
      refine Nat.le_trans ?_ (Nat.le.step ih)
      apply totalLe cs
      intro c _
      apply (peakLe due need see rows z (t + 1) c _).mpr
      intro s m eq le
      cases Nat.lt_or_ge t (due s) with
      | inl lt => exact (miss.down s m ⟨eq, Nat.le_antisymm le lt⟩).elim
      | inr h => exact reachesPeak due need see rows z t c s m eq h

/-- One public rule exists iff every deadline fits the sum of channel
peaks on its reading. No a priori finite menu of schedules is needed. -/
theorem scheduleIff (distinct : Distinct cs) :
    Shared (· ∈ rows) see (meets cs due need) ↔
      ∀ s, s ∈ rows → load cs due need see rows (see s) (due s) ≤ due s := by
  constructor
  · rintro ⟨f, works⟩ s _
    have ok : Common (· ∈ rows) see (meets cs due need) (see s) (f (see s)) :=
      fun r m eq => eq ▸ works r m
    exact Nat.le_trans (loadLeServed cs due need see rows ok (due s))
      (servedBound cs distinct _ _)
  · intro test
    have localPlan : ∀ z, ∃ p, Common (· ∈ rows) see (meets cs due need) z p := by
      intro z
      let low := fun t c => peak due need see z t c rows
      have mono : ∀ t c, low t c ≤ low (t + 1) c := fun t c =>
        (peakLe due need see rows z t c _).mpr (fun s m eq le =>
          reachesPeak due need see rows z (t + 1) c s m eq (Nat.le.step le))
      have room := allTimes cs due need see rows test z
      let h := total rows due
      obtain ⟨p, _, prior⟩ := realize cs low mono room h (low h) (room h)
        (fun _ _ => Nat.le_refl _)
      exact ⟨p, fun s m eq c mc => Nat.le_trans
        (reachesPeak due need see rows z (due s) c s m eq (Nat.le_refl _))
        (prior (due s) (leTotalOfMem m) c mc)⟩
    -- Finite assembly avoids a choice principle over the reading type.
    suffices build : ∀ todo : List S, ∃ f : Q → Schedule C,
        ∀ s, s ∈ todo → s ∈ rows → meets cs due need s (f (see s)) by
      obtain ⟨f, hf⟩ := build rows
      exact ⟨f, fun s m => hf s m m⟩
    intro todo
    induction todo with
    | nil => exact ⟨fun _ _ => none, fun _ m => nomatch m⟩
    | cons s todo ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨p, hp⟩ := localPlan (see s)
      refine ⟨fun z => if z = see s then p else f z, ?_⟩
      intro r m mr
      change meets cs due need r (if see r = see s then p else f (see r))
      by_cases eq : see r = see s
      · rw [if_pos eq]
        exact hp r mr eq
      · rw [if_neg eq]
        cases m with
        | head => exact (eq rfl).elim
        | tail _ rest => exact hf r rest mr

/-- If acquiring the reading consumes the first `lag` slots, charge it
against each deadline. The load can still be computed on the original
timeline, even when several early deadlines now collapse to zero. -/
theorem waitIff (distinct : Distinct cs) (lag : Nat) :
    Shared (· ∈ rows) see (meets cs (fun s => due s - lag) need) ↔
      ∀ s, s ∈ rows → load cs due need see rows (see s) (due s) ≤ due s - lag := by
  refine (scheduleIff cs _ _ _ rows distinct).trans ⟨?_, ?_⟩
  · intro h s m
    refine Nat.le_trans ?_ (h s m)
    apply totalLe cs
    intro c _
    exact (peakLe due need see rows _ _ c _).mpr (fun r mr same le =>
      reachesPeak (fun i => due i - lag) need see rows _ _ c r mr same
        (Nat.sub_le_sub_right le lag))
  · intro h s m
    refine Nat.le_trans ?_ (h s m)
    apply totalLe cs
    intro c mc
    apply (peakLe _ need see rows _ _ c _).mpr
    intro r mr same le
    cases Nat.lt_or_ge (due s) lag with
    | inr ge =>
      exact reachesPeak due need see rows _ _ c r mr same
        (Nat.le_trans (leSubAddNat (due r) lag)
          (Nat.le_trans (Nat.add_le_add_right le lag) (Nat.le_of_eq (subAddCancel ge))))
    | inl lt =>
      -- If no time remains even in row s, any merged demand must be zero.
      have bound : need r c ≤ load cs due need see rows (see r) (due r) :=
        Nat.le_trans (reachesPeak due need see rows _ _ c r mr rfl (Nat.le_refl _))
          (leTotalOfMem (q := fun j => peak due need see (see r) (due r) j rows) mc)
      exact Nat.le_trans bound (Nat.le_trans (h r mr) (Nat.le_trans le
        (Nat.le_trans (Nat.le_of_eq (subEqZeroOfLe (Nat.le_of_lt lt))) (Nat.zero_le _))))

/-- Each possible world needs just one service on its own channel. The
remaining time must cover exactly the number of candidates still sharing
the reading, even though only one is actually required in each world. -/
theorem candidatesIff (distinct : Distinct cs) (read : C → Q) (deadline lag : Nat) :
    Shared (· ∈ cs) read (meets cs (fun _ => deadline - lag) (fun i => credit (some i))) ↔
      ∀ i, i ∈ cs → total cs (fun j => if read j = read i then 1 else 0) ≤ deadline - lag := by
  let need := fun i : C => credit (some i)
  let due := fun _ : C => deadline
  have count : ∀ i, load cs due need read cs (read i) deadline =
      total cs (fun j => if read j = read i then 1 else 0) := by
    intro i
    apply totalCongrOn
    intro j mj
    apply Nat.le_antisymm
    · apply (peakLe due need read cs _ _ j _).mpr
      intro r _ same _
      change credit (some r) j ≤ _
      by_cases e : j = r
      · subst j
        rw [creditSome, if_pos rfl, if_pos same]
        exact Nat.le_refl _
      · rw [creditSome, if_neg e]
        exact Nat.zero_le _
    · by_cases same : read j = read i
      · rw [if_pos same]
        have le := reachesPeak due need read cs (read i) deadline j j mj same (Nat.le_refl _)
        unfold need at le
        rw [creditSome, if_pos rfl] at le
        exact le
      · rw [if_neg same]
        exact Nat.zero_le _
  refine (waitIff cs due need read cs distinct lag).trans ⟨?_, ?_⟩
  · intro h i m
    rw [← count i]
    exact h i m
  · intro h i m
    rw [count i]
    exact h i m

/-- With two possibilities, free information saves the first deadline.
Paying one slot to learn the same fact misses it. With two slots one
can meet the obligation even without distinguishing the two worlds. -/
theorem firstDeadline :
    let works := fun (read : Bool → Bool) (d lag : Nat) =>
      Shared (· ∈ [false, true]) read
        (meets [false, true] (fun _ => d - lag) (fun i => credit (some i)))
    works id 1 0 ∧ ¬ works (fun _ => false) 1 0 ∧
      ¬ works id 1 1 ∧ works (fun _ => false) 2 0 := by
  have distinct : Distinct [false, true] := by
    refine ⟨?_, notMemNil, trivial⟩
    intro m
    cases m with | tail _ rest => exact notMemNil rest
  have test := candidatesIff [false, true] distinct (Q := Bool)
  refine ⟨(test id 1 0).mpr ?_, ?_, ?_, (test (fun _ => false) 2 0).mpr ?_⟩
  · intro i _
    cases i <;> exact Nat.le_refl _
  · intro h
    exact Nat.not_succ_le_self 1 ((test _ 1 0).mp h false (.head _))
  · intro h
    exact Nat.not_succ_le_zero 0 ((test _ 1 1).mp h false (.head _))
  · exact fun _ _ => Nat.le_refl _

end SharedAttention

/-!
## DialogueTime: Does asking still leave time to respond?

*Key result:* `checkIff`: Given distinct channels and a consistent initial log, the executable checker accepts if and only if a timely responding policy exists.

A finite dialogue can be interleaved with work. Each transcript
determines the time spent and work already done. A row is a duty conditional on one pair
of readings, with an absolute deadline and channel minima. The same pair
can guard many duties, and different pairs need not be independent.
A duty that is still possible matters even if it is not certain.
-/

namespace DialogueTime

open Dialogue Dao.Alignment.Theory.ResponseAndService.UnaskedResponse
open SharedAttention Dao.Core.Kernel.Arithmetic

variable {X S C : Type}

/-- Only a finite branching tree is used to assemble a single policy.
The fallback also covers malformed transcripts. -/
private theorem assemble {A : Type} (fallback : A) (d : Talk X)
    (ok : List Message → A → Prop) (localPlan : ∀ t, ∃ p, ok t p) :
    ∃ rule : List Message → A, ∀ f t, Possible f d t → ok t (rule t) := by
  induction d generalizing ok with
  | stop =>
    obtain ⟨p,h⟩ := localPlan []
    exact ⟨fun _ => p, fun _ _ e => (show _ = [] from e).symm ▸ h⟩
  | ask q next ih =>
    have branch (m : Message) := ih m (fun t => ok (m :: t)) (fun t => localPlan (m :: t))
    obtain ⟨no, hno⟩ := branch none
    obtain ⟨a, ha⟩ := branch (some false)
    obtain ⟨b, hb⟩ := branch (some true)
    refine ⟨fun t => match t with
        | [] => fallback
        | none :: u => no u
        | some false :: u => a u
        | some true :: u => b u, ?_⟩
    intro f t h
    cases t with
    | nil => exact False.elim h
    | cons m u =>
      cases m with
      | none => exact hno f u h.2
      | some v =>
        cases v
        · exact ha f u h.2
        · exact hb f u h.2

variable [DecidableEq X] (test : S → Reply X)

/-- Drop exactly the rows whose triggering comparison has been refuted. -/
def remaining (l : List (Reply X)) : List S → List S
  | [] => []
  | s :: ss =>
    let e := test s
    if answer l e.left e.right = some (!e.changed)
    then remaining l ss else s :: remaining l ss

variable {log l : List (Reply X)} {d : Talk X} {t : List Message}

/-- A witness is needed separately for each duty. It need not be the
same witness for all of them. -/
theorem remainingIff (prior : ∃ g, Fits log g) (ok : replay d t log = some l)
    (s : S) (rows : List S) :
    s ∈ remaining test l rows ↔ s ∈ rows ∧
      ∃ g, Fits log g ∧ Possible g d t ∧
        (g (test s).left ^^ g (test s).right) = (test s).changed := by
  induction rows with
  | nil => exact ⟨(fun h => nomatch h), (fun h => nomatch h.1)⟩
  | cons r rs ih =>
    have trigger := possibleBitIff prior ok (test r).left (test r).right (test r).changed
    have step : remaining test l (r :: rs) =
        if answer l (test r).left (test r).right = some (!(test r).changed) then
          remaining test l rs else r :: remaining test l rs := rfl
    by_cases bad : answer l (test r).left (test r).right = some (!(test r).changed)
    · rw [step, if_pos bad]
      refine ⟨fun h => ⟨.tail _ (ih.mp h).1, (ih.mp h).2⟩, ?_⟩
      rintro ⟨m, w⟩
      cases m with
      | head => exact (trigger.mp w bad).elim
      | tail _ h => exact ih.mpr ⟨h,w⟩
    · rw [step, if_neg bad]
      constructor
      · intro m
        cases m with
        | head => exact ⟨.head _, trigger.mpr bad⟩
        | tail _ h => exact ⟨.tail _ (ih.mp h).1, (ih.mp h).2⟩
      · rintro ⟨m, w⟩
        cases m with
        | head => exact .head _
        | tail _ h => exact .tail _ (ih.mpr ⟨h,w⟩)

variable [DecidableEq C] (cs : List C) (due : S → Nat) (need : List Message → S → C → Nat)
  (rows : List S) (delay : List Message → Nat)

/-- The rule sees only the transcript. Its obligations are evaluated at
the actual hidden assignment. Here need is the remaining demand. -/
def Responds (d : Talk X) (log : List (Reply X)) (rule : List Message → Schedule C) : Prop :=
  ∀ g, Fits log g → ∀ t, Possible g d t → ∀ s, s ∈ rows →
    (g (test s).left ^^ g (test s).right) = (test s).changed →
    meets cs (fun i => due i - delay t) (need t) s (rule t)

/-- Exact end-to-end test, including the order of quantifiers. At every
feasible leaf, sum the peak demands of still possible rows on each channel.
The proof constructs one contingent rule without a choice axiom. -/
theorem policyIff (distinct : Distinct cs) (prior : ∃ g, Fits log g) :
    (∃ rule, Responds test cs due need rows delay d log rule) ↔
    ∀ t l, replay d t log = some l → ∀ s, s ∈ remaining test l rows →
      load cs due (need t) (fun _ => ()) (remaining test l rows) () (due s) ≤ due s - delay t := by
  constructor
  · rintro ⟨rule, works⟩ t l ok
    apply (waitIff cs due (need t) (fun _ => ()) _ distinct (delay t)).mp
    refine ⟨fun _ => rule t, ?_⟩
    intro s m
    obtain ⟨mem,g,fit,rt,bit⟩ := (remainingIff test prior ok s rows).mp m
    exact works g fit t rt s mem bit
  · intro testAll
    let ready := fun (t : List Message) (p : Schedule C) =>
      ∀ g, Fits log g → Possible g d t → ∀ s, s ∈ rows →
        (g (test s).left ^^ g (test s).right) = (test s).changed →
        meets cs (fun i => due i - delay t) (need t) s p
    have each : ∀ t, ∃ p, ready t p := by
      intro t
      cases ok : replay d t log with
      | none => exact ⟨fun _ => none, fun g fit rt =>
          ((rejectedIff prior).mp ok ⟨g,fit,rt⟩).elim⟩
      | some l =>
        obtain ⟨choose, works⟩ := (waitIff cs due (need t) (fun _ => ()) _ distinct (delay t)).mpr
          (testAll t l ok)
        exact ⟨choose (), fun g fit rt s mem bit =>
          works s ((remainingIff test prior ok s rows).mpr ⟨mem,g,fit,rt,bit⟩)⟩
    obtain ⟨rule, works⟩ := assemble (fun _ => none) d ready each
    exact ⟨rule, fun g fit t rt => works g t rt g fit rt⟩


/-- A block can use the past messages only. Every question occupies one
extra slot. With empty blocks this is simply wait-then-act. -/
abbrev Blocks (C : Type) := List Message → List (Option C)

def before (block : Blocks C) : List Message → List (Option C)
  | [] => []
  | m :: u => block [] ++ (none :: before (fun h => block (m :: h)) u)

/-- Credit only those slots which preceded the original deadline. -/
def early (c : C) : List (Option C) → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: rest, n+1 => credit a c + early c rest n

private theorem residual (a b c : Nat) : a ≤ b + c ↔ a - b ≤ c := by
  constructor
  · intro h
    exact Nat.le_trans (Nat.sub_le_sub_right h b) (Nat.le_of_eq (addSubCancelLeft b c))
  · intro h
    exact Nat.le_trans (leSubAddNat a b) (Nat.le_trans (Nat.add_le_add_right h b)
      (Nat.le_of_eq (Nat.add_comm _ _)))

variable (demand : S → C → Nat) (block : Blocks C)

/-- The combined service, including what was achieved before the last reply. -/
def Timely (d : Talk X) (log : List (Reply X)) (rule : List Message → Schedule C) : Prop :=
  ∀ g, Fits log g → ∀ t, Possible g d t → ∀ s, s ∈ rows →
    (g (test s).left ^^ g (test s).right) = (test s).changed →
    ∀ c, c ∈ cs →
    demand s c ≤ early c (before block t) (due s) +
      served (rule t) (due s - (before block t).length) c

def left (t : List Message) (s : S) (c : C) : Nat :=
  demand s c - early c (before block t) (due s)

private theorem both (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private def every (p : S → Bool) : List S → Bool
  | [] => true
  | s :: rest => p s && every p rest

private theorem everyIff (p : S → Bool) (ss : List S) :
    every p ss = true ↔ ∀ s, s ∈ ss → p s = true := by
  induction ss with
  | nil => exact ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | cons s ss ih =>
    refine (both _ _).trans ⟨?_, fun h => ⟨h _ (.head _), ih.mpr (fun _ m => h _ (.tail _ m))⟩⟩
    intro h r m
    cases m with
    | head => exact h.1
    | tail _ rest => exact ih.mp h.2 _ rest

private def leaves (p : List Message → Bool) : Talk X → Bool
  | .stop => p []
  | .ask _ next =>
    leaves (fun t => p (none :: t)) (next none) &&
    (leaves (fun t => p (some false :: t)) (next (some false)) &&
     leaves (fun t => p (some true :: t)) (next (some true)))

omit [DecidableEq X] in
private theorem leavesIff (p : List Message → Bool)
    (unused : ∀ t, (¬ ∃ f, Possible f d t) → p t = true) :
    leaves p d = true ↔ ∀ t, p t = true := by
  induction d generalizing p with
  | stop =>
    refine ⟨fun h t => ?_, fun h => h []⟩
    cases t with
    | nil => exact h
    | cons => exact unused _ (fun ⟨_,h⟩ => nomatch h)
  | ask q next ih =>
    have branch (m : Message) := ih m (fun t => p (m :: t))
      (fun t missing => unused _ (fun ⟨g,h⟩ => missing ⟨g,h.2⟩))
    rw [leaves]
    refine (both _ _).trans ⟨?_, fun h => ⟨(branch _).mpr (fun _ => h _),
      (both _ _).mpr ⟨(branch _).mpr (fun _ => h _), (branch _).mpr (fun _ => h _)⟩⟩⟩
    intro h t
    cases t with
    | nil => exact unused _ (fun ⟨_,h⟩ => h)
    | cons m t =>
      cases m with
      | none => exact (branch none).mp h.1 _
      | some b =>
        cases b
        · exact (branch _).mp ((both _ _).mp h.2).1 _
        · exact (branch _).mp ((both _ _).mp h.2).2 _

/-- Finite test for a proposed question tree and pre-question service.
No enumeration of people, possible worlds or final schedules. -/
def check (d : Talk X) (log : List (Reply X)) : Bool :=
  leaves (fun t => match replay d t log with
    | none => true
    | some l =>
      let rs := remaining test l rows
      every (fun s => decide (load cs due (left due demand block t) (fun _ => ())
        rs () (due s) ≤ due s - (before block t).length)) rs) d

theorem checkIff (distinct : Distinct cs) (prior : ∃ g, Fits log g) :
    check test cs due rows demand block d log = true ↔
      ∃ rule, Timely test cs due rows demand block d log rule := by
  have testAll := policyIff (d := d) test cs due (left due demand block) rows
    (fun t => (before block t).length) distinct prior
  have eq : (∃ rule, Timely test cs due rows demand block d log rule) ↔
      ∃ rule, Responds test cs due (left due demand block) rows
        (fun t => (before block t).length) d log rule :=
    ⟨fun ⟨rule,h⟩ => ⟨rule, fun g fit u rt s mem bit c mc =>
      (residual _ _ _).mp (h g fit u rt s mem bit c mc)⟩,
     fun ⟨rule,h⟩ => ⟨rule, fun g fit u rt s mem bit c mc =>
      (residual _ _ _).mpr (h g fit u rt s mem bit c mc)⟩⟩
  refine Iff.trans ?_ (eq.trans testAll).symm
  unfold check
  refine (leavesIff _ ?_).trans ?_
  · intro t unused
    rw [(rejectedIff prior).mpr (fun ⟨g,_,rt⟩ => unused ⟨g,rt⟩)]
  · constructor
    · intro all t l ok s mem
      have h := all t
      rw [ok] at h
      exact of_decide_eq_true ((everyIff _ _).mp h s mem)
    · intro all t
      cases ok : replay d t log with
      | none => rfl
      | some l => exact (everyIff _ _).mpr (fun s mem => decide_eq_true (all t l ok s mem))

namespace FirstSlot

/-- The common task must be done in slot one. Two more slots are needed
on one of two other channels, by the end of slot four. -/
def run (d : Talk Bool) (pre : List (Option (Option Bool))) : Bool :=
  let jobs : List (Option Bool) := [none, some false, some true]
  check (fun s => match s with
      | none => ⟨false, false, false⟩
      | some b => ⟨false, true, b⟩)
    jobs (fun s => if s = none then 1 else 4) jobs
    (fun s c => if s = c then (if s = none then 1 else 2) else 0)
    (fun _ => pre) d []

def trial (refusal : Bool) : Talk Bool :=
  .ask ⟨false, true, fun b m => decide (m = some b) || (refusal && decide (m = none)),
    fun b => ⟨some b, by cases b <;> rfl⟩⟩ fun _ => .stop

/-- Do the common task, then ask. A real exit must be budgeted too. -/
theorem orderMatters :
    run .stop [] = false ∧
    run (trial false) [] = false ∧
    run (trial false) [some none] = true ∧
    run (trial true) [some none] = false := ⟨rfl, rfl, rfl, rfl⟩

end FirstSlot

/-- Use this entry point when the prior has not already been checked.
An impossible prior yields no verdict on feasibility. -/
def assess (d : Talk X) (log : List (Reply X)) : Option Bool :=
  if consistent log then some (check test cs due rows demand block d log) else none

theorem assessIff (distinct : Distinct cs) :
    (assess test cs due rows demand block d log = none ↔ ¬ ∃ g, Fits log g) ∧
    (∀ b, assess test cs due rows demand block d log = some b ↔
      (∃ g, Fits log g) ∧ (b = true ↔ ∃ rule, Timely test cs due rows demand block d log rule)) := by
  unfold assess
  cases h : consistent log with
  | false =>
    have bad : ¬ ∃ g, Fits log g := fun p => Bool.false_ne_true (h.symm.trans ((consistentIff _).mpr p))
    exact ⟨⟨fun _ => bad, fun _ => rfl⟩, fun _ => ⟨(fun e => nomatch e), fun p => (bad p.1).elim⟩⟩
  | true =>
    have prior := (consistentIff _).mp h
    have ok := checkIff (d := d) test cs due rows demand block distinct prior
    refine ⟨⟨(fun e => nomatch e), fun impossible => (impossible prior).elim⟩, ?_⟩
    intro b
    constructor
    · intro e
      exact ⟨prior, Option.some.inj e ▸ ok⟩
    · intro p
      have eq := ok.trans p.2.symm
      apply congrArg some
      revert eq
      cases check test cs due rows demand block d log <;> cases b <;>
        intro e <;> first | rfl | exact (Bool.false_ne_true (e.mp rfl)).elim |
          exact (Bool.false_ne_true (e.mpr rfl)).elim

/-- No service rule should be judged from a purported change between
a key and itself, even if the dialogue would end immediately. -/
theorem contradictoryStart (x : X) :
    assess test cs due rows demand block .stop [⟨x,x,true⟩] = none := by
  have bad : consistent [⟨x,x,true⟩] ≠ true := by
    intro h
    obtain ⟨g, fit⟩ := (consistentIff _).mp h
    have eq : (g x ^^ g x) = true := fit _ (.head _)
    revert eq <;> cases g x <;> intro e <;> cases e
  exact if_neg bad

end DialogueTime

/-!
## JointInquiry: When can people jointly answer despite a possible common mistake?

*Key result:* `separatesIff`: Given a complete list of channels, the masked readings determine the target if and only if no admissible failure scenario allows two different target values to agree.

A record has one entry per channel. A failure scenario names *all* channels
that may be wrong together. These channels may report anything, including
the truth. Other entries must equal the given reading in the actual world.
There is no probability, independence assumption, or privileged access to
the actual scenario. Repeated observations can share a single failure.

We first characterize agreement among explanations, then give an executable
test for comparisons of stable Boolean positions. All assignments to the
positions are admitted in that specialization. Its feasibility test needs
only lists of channels and scenarios, not a list of assignments.
-/

namespace JointInquiry

open Dao.Core.Kernel.FiniteResponse

universe u v w z a
variable {X : Type u} {I : Type v} {F : Type w} {O : Type z} {A : Type a}

variable (read : X → I → O) (bad : F → I → Bool) (target : X → A)

def Explains (x : X) (record : I → O) : Prop :=
  ∃ s, ∀ i, bad s i = false → read x i = record i

/-- For each possible record the target has just one value. No requirement
on impossible records. For any world to have a record, F must be inhabited. -/
def Determines : Prop :=
  ∀ r x y, Explains read bad x r → Explains read bad y r → target x = target y

/-- A common record can be made by using y's reading wherever the first
scenario permits a mistake and x's reading everywhere else. -/
theorem commonIff (x y : X) :
    (∃ r, Explains read bad x r ∧ Explains read bad y r) ↔
      ∃ s t, ∀ i, bad s i = false → bad t i = false → read x i = read y i := by
  constructor
  · rintro ⟨r, ⟨s, hs⟩, t, ht⟩
    exact ⟨s, t, fun i a b => (hs i a).trans (ht i b).symm⟩
  · rintro ⟨s, t, same⟩
    refine ⟨fun i => if bad s i then read y i else read x i, ⟨s, ?_⟩, t, ?_⟩
    · intro i clean
      dsimp only
      rw [clean]
      rfl
    · intro i clean
      dsimp only
      cases h : bad s i
      · exact (same i h clean).symm
      · rfl

/-- The two possible failures may be different. The criterion does not
require deciding equality of readings or enumerating the channels. -/
theorem determinesIff :
    Determines read bad target ↔
      ∀ x y s t, (∀ i, bad s i = false → bad t i = false → read x i = read y i) →
        target x = target y := by
  constructor
  · intro ok x y s t h
    obtain ⟨r, a, b⟩ := (commonIff read bad x y).mpr ⟨s, t, h⟩
    exact ok r x y a b
  · intro ok r x y a b
    obtain ⟨s, t, h⟩ := (commonIff read bad x y).mp ⟨r, a, b⟩
    exact ok x y s t h

/-- On a finite channel list we can exhibit a surviving disagreement
for every pair of worlds with different answers, for each pair of masks. -/
theorem separatesIff [DecidableEq O] [DecidableEq A]
    (channels : List I) (cover : ∀ i, i ∈ channels) :
    Determines read bad target ↔
      ∀ x y, target x ≠ target y → ∀ s t,
        ∃ i, bad s i = false ∧ bad t i = false ∧ read x i ≠ read y i := by
  refine (determinesIff read bad target).trans ⟨?_, ?_⟩
  · intro ok x y diff s t
    cases findOrRefute (fun i =>
        bad s i = false ∧ bad t i = false ∧ read x i ≠ read y i) channels with
    | inl hit => exact ⟨hit.val, hit.property.2⟩
    | inr miss =>
      refine (diff (ok x y s t ?_)).elim
      intro i h k
      by_cases eq : read x i = read y i
      · exact eq
      · exact (miss.down i (cover i) ⟨h, k, eq⟩).elim
  · intro sep x y s t same
    by_cases eq : target x = target y
    · exact eq
    · obtain ⟨i, h, k, ne⟩ := sep x y eq s t
      exact (ne (same i h k)).elim

/-- Covering every old channel with any number of copies changes no
guarantee if the copies inherit their source's exposure to mistakes. -/
theorem copiesIff {J : Type} (source : J → I) (onto : ∀ i, ∃ j, source j = i) :
    Determines (fun x j => read x (source j)) (fun s j => bad s (source j)) target ↔
      Determines read bad target := by
  refine (determinesIff _ _ _).trans (Iff.trans ?_ (determinesIff read bad target).symm)
  constructor
  · exact fun ok x y s t same => ok x y s t (fun j => same (source j))
  · intro ok x y s t same
    refine ok x y s t ?_
    intro i
    obtain ⟨j, rfl⟩ := onto i
    exact same j

namespace Comparison

open Dao.Alignment.Theory.ResponseAndService.UnaskedResponse
open Dao.Core.Kernel.Unfolding

variable {K : Type} (edge : I → K × K)

/-- Each channel reports whether the two indicated positions differ. -/
def compareAt (f : K → Bool) (i : I) : Bool :=
  f (edge i).1 ^^ f (edge i).2

def log (skip r : I → Bool) : List I → List (Reply K)
  | [] => []
  | i :: rest =>
    if skip i then log skip r rest
    else ⟨(edge i).1, (edge i).2, r i⟩ :: log skip r rest

private theorem fitsIff (skip r : I → Bool) (f : K → Bool)
    (channels : List I) (cover : ∀ i, i ∈ channels) :
    Fits (log edge skip r channels) f ↔
      ∀ i, skip i = false → compareAt edge f i = r i := by
  have go (l : List I) :
      Fits (log edge skip r l) f ↔
        ∀ i, i ∈ l → skip i = false → compareAt edge f i = r i := by
    induction l with
    | nil => exact ⟨(fun _ _ m => nomatch m), (fun _ _ m => nomatch m)⟩
    | cons i l ih =>
      rw [log]
      cases h : skip i
      · constructor
        · intro fit j m good
          cases m with
          | head => exact fit _ (.head _)
          | tail _ t => exact ih.mp (fun e a => fit e (.tail _ a)) j t good
        · intro fit e m
          cases m with
          | head => exact fit i (.head _) h
          | tail _ t => exact ih.mpr (fun j a => fit j (.tail _ a)) _ t
      · constructor
        · intro fit j m good
          cases m with
          | head => exact Bool.noConfusion (h.symm.trans good)
          | tail _ t => exact ih.mp fit j t good
        · exact fun fit => ih.mpr (fun j a => fit j (.tail _ a))
  exact (go channels).trans ⟨fun h i => h i (cover i), fun h i _ => h i⟩

private theorem cross (a b c d : Bool) :
    ((a ^^ c) ^^ (b ^^ d)) = false ↔ (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact ⟨fun _ => rfl, fun _ => rfl⟩
          | exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

variable [DecidableEq K]

/-- Ignore all channels potentially compromised in either scenario. The
remaining edges get dummy zero labels. Only connectivity matters here. -/
theorem pathsIff (channels : List I) (cover : ∀ i, i ∈ channels) (x y : K) :
    Determines (compareAt edge) bad (fun f => f x ^^ f y) ↔
      ∀ s t, Reach (graph (log edge (fun i => bad s i || bad t i)
        (fun _ => false) channels)) x y := by
  refine (determinesIff _ _ _).trans ⟨?_, ?_⟩
  · intro ok s t
    let mask := fun i => bad s i || bad t i
    let l := log edge mask (fun _ => false) channels
    have zero : Fits l (fun _ => false) := by
      exact (fitsIff edge mask _ _ channels cover).mpr (fun _ _ => rfl)
    refine (answersIffPath l x y).mp ⟨false, (answerIffAgreement ⟨_, zero⟩ x y false).mpr ?_⟩
    intro f fit
    apply ok f (fun _ => false) s t
    intro i a b
    exact (fitsIff edge mask _ _ channels cover).mp fit i (by unfold mask; rw [a, b]; rfl)
  · intro path f g s t agree
    let mask := fun i => bad s i || bad t i
    let l := log edge mask (fun _ => false) channels
    have zero : Fits l (fun _ => false) :=
      (fitsIff edge mask _ _ channels cover).mpr (fun _ _ => rfl)
    have diff : Fits l (fun k => f k ^^ g k) := by
      refine (fitsIff edge mask _ _ channels cover).mpr ?_
      intro i clean
      have both := Bool.or_eq_false_iff.mp clean
      exact (cross _ _ _ _).mpr (agree i both.1 both.2)
    exact (cross _ _ _ _).mp
      ((answerIffAgreement ⟨_, zero⟩ x y false).mp (answerOfPath zero (path s t)) _ diff)

/-- Test each answer separately. Two successes indicate ambiguity, two
failures an impossible record. Never infer one answer from the failure
of the other alone. The edge added here is hypothetical. -/
def canBe (channels : List I) (scenarios : List F) (r : I → Bool) (x y : K) (b : Bool) :
    Bool :=
  scenarios.any (fun s => Dialogue.consistent (⟨x, y, b⟩ :: log edge (bad s) r channels))

private theorem anyWitness (p : F → Bool) (l : List F) :
    l.any p = true ↔ ∃ s, s ∈ l ∧ p s = true := by
  induction l with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨_, m, _⟩
      cases m
  | cons s l ih =>
    refine Dao.Core.Kernel.Arithmetic.orTrueIff.trans ⟨?_, ?_⟩
    · rintro (h | h)
      · exact ⟨s, .head _, h⟩
      · obtain ⟨t, m, h⟩ := ih.mp h
        exact ⟨t, .tail _ m, h⟩
    · rintro ⟨t, m, h⟩
      cases m with
      | head => exact .inl h
      | tail _ m => exact .inr (ih.mpr ⟨t, m, h⟩)

theorem canBeIff (channels : List I) (cover : ∀ i, i ∈ channels)
    (scenarios : List F) (all : ∀ s, s ∈ scenarios) (r : I → Bool) (x y : K) (b : Bool) :
    canBe bad edge channels scenarios r x y b = true ↔
      ∃ f, Explains (compareAt edge) bad f r ∧ (f x ^^ f y) = b := by
  unfold canBe
  refine (anyWitness _ _).trans ⟨?_, ?_⟩
  · rintro ⟨s, _, ok⟩
    obtain ⟨f, fit⟩ := (Dialogue.consistentIff _).mp ok
    exact ⟨f, ⟨s, (fitsIff edge (bad s) r f channels cover).mp
      (fun e mem => fit e (.tail _ mem))⟩, fit _ (.head _)⟩
  · rintro ⟨f, ⟨s, honest⟩, eq⟩
    refine ⟨s, all _, (Dialogue.consistentIff _).mpr ⟨f, ?_⟩⟩
    intro e mem
    cases mem with
    | head => exact eq
    | tail _ m => exact (fitsIff edge (bad s) r f channels cover).mpr honest _ m

/-- The concrete test leaves exactly the true answer on every admissible
report iff the two-deletion connectivity condition holds. -/
theorem recoversIff (channels : List I) (cover : ∀ i, i ∈ channels)
    (scenarios : List F) (all : ∀ s, s ∈ scenarios) (x y : K) :
    (∀ r f, Explains (compareAt edge) bad f r → ∀ b,
      (canBe bad edge channels scenarios r x y b = true ↔ (f x ^^ f y) = b)) ↔
      ∀ s t, Reach (graph (log edge (fun i => bad s i || bad t i)
        (fun _ => false) channels)) x y := by
  have spec := canBeIff bad edge channels cover scenarios all
  refine Iff.trans ?_ (pathsIff bad edge channels cover x y)
  constructor
  · intro exactness r f g a b
    exact (exactness r f a _).mp ((spec r x y _).mpr ⟨g, b, rfl⟩)
  · intro ok r f a b
    refine (spec r x y b).trans ⟨?_, fun h => ⟨f, a, h⟩⟩
    rintro ⟨g, c, h⟩
    exact (ok r f g a c).trans h

end Comparison

namespace Calibration

abbrev Triple := Bool × Bool × Bool

/-- The same two reliable instruments compare a known zero and a new bit.
Their fixed (unknown) wiring cancels. The third may give arbitrary replies
on both occasions. No information identifying that instrument is sent. -/
def Admits (c r : Triple) (x : Bool) : Prop :=
  let a := (c.1 ^^ r.1) = x
  let b := (c.2.1 ^^ r.2.1) = x
  let d := (c.2.2 ^^ r.2.2) = x
  (a ∧ b) ∨ (a ∧ d) ∨ (b ∧ d)

def recover (c r : Triple) : Bool :=
  let a := c.1 ^^ r.1
  if a = (c.2.1 ^^ r.2.1) then a else c.2.2 ^^ r.2.2

theorem sufficient (c r : Triple) (x : Bool) (ok : Admits c r x) : recover c r = x := by
  unfold recover
  dsimp only
  rcases ok with ⟨a, b⟩ | ⟨a, d⟩ | ⟨b, d⟩
  · exact (if_pos (a.trans b.symm)).trans a
  · split <;> assumption
  · split
    · rename_i h
      exact h.trans b
    · exact d

/-- Any two different calibrations collide on some *common* new reading
with opposite answers. At a differing coordinate both panels can be
reliable. Give each panel one of the two remaining coordinates. Thus a
single letter sent before seeing the new reading needs all eight values.
All calibrations are possible even if the preceding item was zero and
repeated the calibration exactly, leaving every failure location open. -/
theorem necessary {M : Type u} (enc : Triple → M) (guess : M → Triple → Bool)
    (ok : ∀ c r x, Admits c r x → guess (enc c) r = x) :
    ∀ c d, enc c = enc d → c = d := by
  intro c d eq
  have collision (r : Triple) (left : Admits c r false) (right : Admits d r true) : False :=
    Bool.noConfusion ((ok c r false left).symm.trans
      ((congrArg (fun m => guess m r) eq).trans (ok d r true right)))
  have same (x : Bool) : (x ^^ x) = false := by cases x <;> rfl
  have flip (x : Bool) : (x ^^ !x) = true := by cases x <;> rfl
  have diff (x y : Bool) (h : x ≠ y) : (y ^^ x) = true := by
    cases x <;> cases y <;> first | rfl | exact (h rfl).elim
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · by_cases h : c.1 = d.1
    · exact h
    · exact (collision (c.1, c.2.1, !d.2.2) (.inl ⟨same _, same _⟩)
        (.inr (.inl ⟨diff _ _ h, flip _⟩))).elim
  · by_cases h : c.2.1 = d.2.1
    · exact h
    · exact (collision (c.1, c.2.1, !d.2.2) (.inl ⟨same _, same _⟩)
        (.inr (.inr ⟨diff _ _ h, flip _⟩))).elim
  · by_cases h : c.2.2 = d.2.2
    · exact h
    · exact (collision (c.1, !d.2.1, c.2.2) (.inr (.inl ⟨same _, same _⟩))
        (.inr (.inr ⟨flip _, diff _ _ h⟩))).elim

end Calibration

/-! ## Does the same source have to be reliable on both readings?

For each scenario, reference and item failures may be linked in *any* way.
Choosing the same mask twice models a persistent faulty group. Permitting
an arbitrary pair models a group which can change between the readings. -/

namespace TwoReadings

variable {J : Type u} {S : Type v}

/-- Unknown fixed wiring and the item bit. The reference input is false. -/
def reading (w : (J → Bool) × Bool) (slot : J × Bool) : Bool :=
  if slot.2 then w.1 slot.1 ^^ w.2 else w.1 slot.1

def masked (reference item : S → J → Bool) (s : S) (slot : J × Bool) : Bool :=
  if slot.2 then item s slot.1 else reference s slot.1

def clear (reference item : S → J → Bool) (s t : S) (j : J) : Prop :=
  reference s j = false ∧ reference t j = false ∧ item s j = false ∧ item t j = false

/-- Two competing explanations must leave a common instrument reliable on
both readings. The converse builds the two wirings, it does not assume that
disagreement at the level of a decoded bit can occur on raw observations. -/
theorem pairedIff (reference item : S → J → Bool)
    (channels : List J) (cover : ∀ j, j ∈ channels) :
    Determines reading (masked reference item) Prod.snd ↔
      ∀ s t, ∃ j, clear reference item s t j := by
  refine (determinesIff reading (masked reference item) Prod.snd).trans ⟨?_, ?_⟩
  · intro unique s t
    let ok (j : J) := reference s j = false ∧ reference t j = false ∧
      item s j = false ∧ item t j = false
    cases findOrRefute ok channels with
    | inl hit => exact ⟨hit.val, hit.property.2⟩
    | inr miss =>
      let w := fun j => reference s j || reference t j
      apply False.elim
      apply Bool.noConfusion (unique (fun _ => false, false) (w, true) s t ?_)
      rintro ⟨j, _ | _⟩ a b
      · change reference s j = false at a
        change reference t j = false at b
        change false = (reference s j || reference t j)
        rw [a, b]
        rfl
      · change false = ((reference s j || reference t j) ^^ true)
        cases h : reference s j with
        | true => rfl
        | false =>
          cases k : reference t j with
          | true => rfl
          | false => exact (miss.down j (cover j) ⟨h, k, a, b⟩).elim
  · intro survives x y s t same
    obtain ⟨j, a, b, c, d⟩ := survives s t
    have ref : x.1 j = y.1 j := same (j, false) a b
    have eq : (x.1 j ^^ x.2) = (y.1 j ^^ y.2) := same (j, true) c d
    rw [ref] at eq
    have cancel (e u v : Bool) (h : (e ^^ u) = (e ^^ v)) : u = v := by
      cases e <;> cases u <;> cases v <;> first | rfl | exact (Bool.noConfusion h)
    exact cancel _ _ _ eq

end TwoReadings

end JointInquiry

end Dao.Alignment.Theory.DialogueAndAttention
