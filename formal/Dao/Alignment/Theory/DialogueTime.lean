import Dao.Alignment.Theory.Dialogue
import Dao.Alignment.Theory.SharedAttention

set_option genInjectivity false
set_option autoImplicit false

/-!
# Does asking still leave time to respond?

**Main theorem.** `checkIff`: Given distinct channels and a consistent initial log, the executable checker accepts if and only if a timely responding policy exists.

A finite dialogue can be interleaved with work. Each transcript
determines the time spent and work already done. A row is a duty conditional on one pair
of readings, with an absolute deadline and channel minima. The same pair
can guard many duties, and different pairs need not be independent.
A duty that is still possible matters even if it is not certain.
-/

namespace Dao.Alignment.Theory.DialogueTime

open Dao.Alignment.Theory.Dialogue Dao.Alignment.Theory.UnaskedResponse
open Dao.Alignment.Theory.SharedAttention Dao.Core.Kernel.Arithmetic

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

end Dao.Alignment.Theory.DialogueTime
