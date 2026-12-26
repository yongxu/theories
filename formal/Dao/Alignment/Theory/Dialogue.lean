import Dao.Alignment.Theory.Perspective

set_option genInjectivity false
set_option autoImplicit false

/-!
# What survives an encounter in which the other party may decline?

**Main theorem.** `coordinateIff`: After a valid dialogue transcript, a single move guarantees agreement on a pair of keys if and only if every consistent assignment forces it.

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

namespace Dao.Alignment.Theory.Dialogue

open Dao.Alignment.Theory.UnaskedResponse Dao.Alignment.Theory.Perspective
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

end Dao.Alignment.Theory.Dialogue
