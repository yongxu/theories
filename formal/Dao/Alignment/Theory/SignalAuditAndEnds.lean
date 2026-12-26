import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.FiniteResponse
import Dao.Alignment.Theory.DistinctionGenesis
import Dao.Core.Kernel.Arithmetic

set_option autoImplicit false
set_option genInjectivity false

/-!
# Signal Response, Silent Audits, and Changing Ends

**Main theorem.** `SignalResponse.sameIffEveryReceiver`: Two sender states are observationally equivalent if and only if no deterministic receiver script can ever trigger different interventions from them.
**Main theorem.** `SilentAudit.canDecideIff`: Exact condition for deciding whether total silent incidents cross the threshold within the given check budget.
**Main theorem.** `ChangingEnds.exactChanges`: When pointwise feasibility holds and interval feasibility is decidable, the minimum number of evaluation changes equals the maximum size of an incompatible interval packing.

Consolidated family module combining SignalResponse, SilentAudit, ChangingEnds.
-/

namespace Dao.Alignment.Theory.SignalAuditAndEnds

/-!
## SignalResponse: When can a signal change what a receiver eventually does?

*Key result:* `sameIffEveryReceiver`: Two sender states are observationally equivalent if and only if no deterministic receiver script can ever trigger different interventions from them.

A sender emits from private state and updates on a reply. A deterministic receiver
sees the emission and its own state. We observe only whether it ever initiates an
intervention. The receiver family matters: it includes the ability to send any
finite script of replies, then test one signal. No benefit of intervening or
origin of the receiver's rule is assumed or inferred.
-/

namespace SignalResponse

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

end SignalResponse

/-!
## SilentAudit: How many silent incidents still need attention?

*Key result:* `canDecideIff`: Exact condition for deciding whether total silent incidents cross the threshold within the given check budget.

Fix the record so far. For N initially reporting faults, r routine closures,
m independently checked and h of those still faulty, the known contribution
is N − r + h. The list u names the remaining r − m closures, once each.
No new faults or other changes occur. Every assignment of outcomes on u
is possible. Outside u the answers are held fixed, even on repeated queries.

One independent check tells the truth about one named incident. How the
system obtains such access remains open. The bounds concern certainty
over all completions, without a probability model.
-/

namespace SilentAudit

open Dao.Core.Kernel.Arithmetic (leDest leOfAddLeAddLeft natBleTrueIff)
open SignalResponse.Incident
open DistinctionGenesis (AdaptivePolicy)

variable {ι : Type}

/-- The independent check distinguishes actual states after routine closure. -/
def stillFaulty : State → Bool
  | .fixed => false
  | .major | .minor | .muted => true

/-- Interpret each bit of a completion in the original incident dynamics.
Every named fault reported at first. No further replies after closure recover
the distinction that an independent check would return. -/
theorem closureReadings (x : ι → Bool) (i : ι) (replies : List Bool) :
    let initial := if x i then State.major else State.minor
    let final := replies.foldl handle (handle initial false)
    report initial = true ∧ report final = false ∧ stillFaulty final = x i := by
  have h := silenceAfterClosure.2.2.2.1 replies
  cases x i
  · exact ⟨rfl, congrArg report h.1, congrArg stillFaulty h.1⟩
  · exact ⟨rfl, congrArg report h.2, congrArg stillFaulty h.2⟩

/-- Only the unchecked outcomes may vary. -/
def Compatible (u : List ι) (past x : ι → Bool) : Prop :=
  ∀ i, i ∉ u → x i = past i

def count (x : ι → Bool) : List ι → Nat
  | [] => 0
  | i :: u => count x u + (x i).toNat

private theorem countLe (x : ι → Bool) (u : List ι) : count x u ≤ u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons i u ih =>
    exact Nat.add_le_add ih (show (x i).toNat ≤ 1 by cases x i <;> decide)

variable [DecidableEq ι]

private def setBit (past : ι → Bool) (i : ι) (b : Bool) (j : ι) : Bool :=
  if j = i then b else past j

private theorem setHere (past : ι → Bool) (i : ι) (b : Bool) :
    setBit past i b i = b := if_pos rfl

private theorem extend {u v : List ι} {i : ι} {past x : ι → Bool} {b : Bool}
    (inside : i ∈ u) (sub : ∀ j, j ∈ v → j ∈ u)
    (h : Compatible v (setBit past i b) x) : Compatible u past x := by
  intro j out
  have ne : j ≠ i := fun eq => out (eq.symm ▸ inside)
  exact (h j (fun hj => out (sub j hj))).trans (if_neg ne)

private theorem realize (past : ι → Bool) {u : List ι} (nd : u.Nodup)
    {k : Nat} (le : k ≤ u.length) :
    ∃ x, Compatible u past x ∧ count x u = k := by
  induction nd generalizing past k with
  | nil => exact ⟨past, fun _ _ => rfl, (Nat.eq_zero_of_le_zero le).symm⟩
  | @cons i v fresh _ ih =>
    obtain ⟨b, n, hn, eq⟩ : ∃ (b : Bool) (n : Nat), n ≤ v.length ∧ n + b.toNat = k := by
      cases k with
      | zero => exact ⟨false, 0, Nat.zero_le _, rfl⟩
      | succ k => exact ⟨true, k, Nat.le_of_succ_le_succ le, rfl⟩
    obtain ⟨x, hx, hc⟩ := ih (setBit past i b) hn
    have hi := (hx i (fun m => fresh i m rfl)).trans (setHere past i b)
    refine ⟨x, extend (.head _) (fun _ => List.Mem.tail _) hx, ?_⟩
    rw [count, hi, hc, eq]

/-- The sharp range, including every intermediate integer. Take
known = N − r + h and u.length = r − m for the interval in the text. -/
theorem exactRange (past : ι → Bool) {u : List ι} (nd : u.Nodup) (known total : Nat) :
    (∃ x, Compatible u past x ∧ known + count x u = total) ↔
      known ≤ total ∧ total ≤ known + u.length := by
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (countLe x u) _⟩
  · rintro ⟨lo, hi⟩
    obtain ⟨k, rfl⟩ := leDest lo
    obtain ⟨x, hx, hc⟩ := realize past nd (leOfAddLeAddLeft hi)
    exact ⟨x, hx, congrArg (known + ·) hc⟩

omit [DecidableEq ι] in
/-- Remove the chosen identity, wherever it occurs, keeping the count split. -/
private theorem removeOne {i : ι} {u : List ι} (nd : u.Nodup) (mem : i ∈ u) :
    ∃ v : List ι, v.Nodup ∧ i ∉ v ∧ (∀ j, j ∈ v → j ∈ u) ∧
      u.length = v.length + 1 ∧ ∀ x, count x u = count x v + (x i).toNat := by
  induction nd with
  | nil => cases mem
  | @cons j u fresh nd ih =>
    cases mem with
    | head => exact ⟨u, nd, fun h => fresh _ h rfl, fun _ => List.Mem.tail _, rfl, fun _ => rfl⟩
    | tail _ m =>
      obtain ⟨v, nv, out, sub, len, split⟩ := ih m
      refine ⟨j :: v, .cons (fun k h => fresh k (sub k h)) nv, ?_, ?_,
        congrArg Nat.succ len, ?_⟩
      · intro h
        cases h with
        | head => exact fresh _ m rfl
        | tail _ h => exact out h
      · intro k h
        cases h with
        | head => exact .head _
        | tail _ h => exact .tail _ (sub _ h)
      · intro x
        rw [count, count, split x, Nat.add_right_comm]

/-- A check returns the true outcome for that identity as in `closureReadings`.
The same deterministic tree and answer list also fix the queried identities. -/
def answers (x : ι → Bool) : AdaptivePolicy ι Bool → List Bool
  | .stop => []
  | .act i next => x i :: answers x (next (x i))

/-- Even with adaptive selection, early stopping and repeat visits, any
policy that always uses fewer checks than there are unknowns has two
indistinguishable completions on opposite sides of *any* interior cut.
The bound is on actual runs, so inconsistent histories cost nothing. -/
theorem adjacentPair (π : AdaptivePolicy ι Bool) (past : ι → Bool)
    {u : List ι} (nd : u.Nodup) {k : Nat} (hk : k < u.length)
    (short : ∀ x, Compatible u past x → (answers x π).length < u.length) :
    ∃ x y, Compatible u past x ∧ Compatible u past y ∧
      count x u = k ∧ count y u = k + 1 ∧ answers x π = answers y π := by
  induction π generalizing past u k with
  | stop =>
    obtain ⟨x, hx, cx⟩ := realize past nd (Nat.le_of_lt hk)
    obtain ⟨y, hy, cy⟩ := realize past nd hk
    exact ⟨x, y, hx, hy, cx, cy, rfl⟩
  | act i next ih =>
    letI := Dao.Core.Kernel.FiniteResponse.decideMember i u
    by_cases mem : i ∈ u
    · obtain ⟨v, nv, out, sub, len, split⟩ := removeOne nd mem
      have pos : 0 < v.length := by
        have h := short past (fun _ _ => rfl)
        rw [len] at h
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_lt_succ h)
      -- Answer true while the lower of the two counts still needs a fault.
      obtain ⟨b, n, hn, eq⟩ : ∃ (b : Bool) (n : Nat), n < v.length ∧ n + b.toNat = k := by
        rw [len] at hk
        cases k with
        | zero => exact ⟨false, 0, pos, rfl⟩
        | succ k => exact ⟨true, k, Nat.lt_of_succ_lt_succ hk, rfl⟩
      have fixed (x : ι → Bool) (hx : Compatible v (setBit past i b) x) :
          x i = b := (hx i out).trans (setHere past i b)
      have bound (x : ι → Bool) (hx : Compatible v (setBit past i b) x) :
          (answers x (next b)).length < v.length := by
        have h := short x (extend mem sub hx)
        rw [len, answers, fixed x hx] at h
        exact Nat.lt_of_succ_lt_succ h
      obtain ⟨x, y, hx, hy, cx, cy, same⟩ := ih b _ nv hn bound
      refine ⟨x, y, extend mem sub hx, extend mem sub hy, ?_, ?_, ?_⟩
      · rw [split x, cx, fixed x hx, eq]
      · rw [split y, cy, fixed y hy, Nat.succ_add, eq]
      · rw [answers, answers, fixed x hx, fixed y hy, same]
    · have bound (x : ι → Bool) (hx : Compatible u past x) :
          (answers x (next (past i))).length < u.length := by
        have h := short x hx
        rw [answers, hx i mem] at h
        exact Nat.lt_trans (Nat.lt_succ_self _) h
      obtain ⟨x, y, hx, hy, cx, cy, same⟩ := ih (past i) past nd hk bound
      refine ⟨x, y, hx, hy, cx, cy, ?_⟩
      rw [answers, answers, hx i mem, hy i mem, same]

private def inspectAll : List ι → AdaptivePolicy ι Bool
  | [] => .stop
  | i :: u => .act i (fun _ => inspectAll u)

omit [DecidableEq ι] in
private theorem inspectAllSpec (x : ι → Bool) (u : List ι) :
    (answers x (inspectAll u)).length = u.length ∧
    count id (answers x (inspectAll u)) = count x u := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons i u ih =>
    exact ⟨congrArg Nat.succ ih.1, congrArg (· + (x i).toNat) ih.2⟩

/-- The policy, including how to read its answers, must be chosen before
knowing any of the unchecked outcomes. -/
def CanDecide (past : ι → Bool) (u : List ι) (known threshold budget : Nat) : Prop :=
  ∃ (π : AdaptivePolicy ι Bool) (judge : List Bool → Bool),
    ∀ x, Compatible u past x →
      (answers x π).length ≤ budget ∧
        (judge (answers x π) = true ↔ threshold ≤ known + count x u)

/-- Unless the record already settles the threshold, checking all unknowns
once attains the optimal worst-case budget. Some runs may finish earlier. -/
theorem canDecideIff (past : ι → Bool) {u : List ι} (nd : u.Nodup)
    (known threshold budget : Nat) :
    CanDecide past u known threshold budget ↔
      threshold ≤ known ∨ known + u.length < threshold ∨ u.length ≤ budget := by
  constructor
  · rintro ⟨π, judge, ok⟩
    cases Nat.lt_or_ge known threshold with
    | inr settled => exact .inl settled
    | inl lo =>
      right
      cases Nat.lt_or_ge (known + u.length) threshold with
      | inl settled => exact .inl settled
      | inr hi =>
        right
        apply Nat.le_of_not_gt
        intro short
        obtain ⟨k, cut⟩ := leDest lo
        rw [Nat.succ_add] at cut
        rw [cut] at hi
        have hk : k < u.length := leOfAddLeAddLeft (a := k + 1) hi
        obtain ⟨x, y, hx, hy, cx, cy, same⟩ := adjacentPair π past nd hk
          (fun z hz => Nat.lt_of_le_of_lt (ok z hz).1 short)
        have yes := (ok y hy).2.mpr (by rw [cy, cut]; exact Nat.le_refl _)
        rw [← same] at yes
        have impossible := (ok x hx).2.mp yes
        rw [cx, cut] at impossible
        exact Nat.not_succ_le_self _ impossible
  · rintro (settled | settled | enough)
    · refine ⟨.stop, fun _ => true, fun x _ => ⟨Nat.zero_le _, ?_⟩⟩
      exact ⟨fun _ => Nat.le_trans settled (Nat.le_add_right _ _), fun _ => rfl⟩
    · refine ⟨.stop, fun _ => false, fun x _ => ⟨Nat.zero_le _, ?_⟩⟩
      exact ⟨fun h => (Bool.noConfusion h), fun h =>
        (Nat.not_le_of_lt settled (Nat.le_trans h (Nat.add_le_add_left (countLe x u) _))).elim⟩
    · refine ⟨inspectAll u, fun a => Nat.ble threshold (known + count id a), ?_⟩
      intro x _
      obtain ⟨len, num⟩ := inspectAllSpec x u
      rw [len, ← num]
      exact ⟨enough, natBleTrueIff _ _⟩

end SilentAudit

/-!
## ChangingEnds: How often must an explanation of successive choices change?

*Key result:* `exactChanges`: When pointwise feasibility holds and interval feasibility is decidable, the minimum number of evaluation changes equals the maximum size of an incompatible interval packing.

Time runs from 0 through n. The admissible evaluations form a type V fixed
before interpreting the record. At each time, `fits t v` says that v would
explain that choice given the alternatives and information available then.
Every switch is permitted and costs one. There are no further restrictions
on which evaluations can follow each other.

Two certificates can be checked independently. An explanation counts actual
changes of evaluation. A packing counts intervals on which no one evaluation
works. They can share an observation, never a gap between observations.
With decidable interval feasibility and individually possible choices, the
smallest change count and largest packing size coincide. This is a retrospective
bound within a specified family. It does not identify the agent's motives.
-/

namespace ChangingEnds

open Dao.Core.Kernel.Arithmetic (upto memUpto)
open Dao.Core.Kernel.FiniteResponse (findOrRefute)

universe u
variable {V : Type u} {fits : Nat → V → Prop} {b n k m : Nat} {v : V}

/-- The same evaluation fits every observation on the closed interval. -/
def Throughout (fits : Nat → V → Prop) (b n : Nat) (v : V) : Prop :=
  ∀ i, b ≤ i → i ≤ n → fits i v

def Fixed (fits : Nat → V → Prop) (b n : Nat) : Prop :=
  ∃ v, Throughout fits b n v

/-- An explanation through n with exactly k changes, ending at v. -/
inductive Explains (fits : Nat → V → Prop) : Nat → Nat → V → Prop where
  | start {v : V} : fits 0 v → Explains fits 0 0 v
  | keep {n k : Nat} {v : V} : Explains fits n k v → fits (n + 1) v →
      Explains fits (n + 1) k v
  | change {n k : Nat} {v w : V} : Explains fits n k v → fits (n + 1) w → v ≠ w →
      Explains fits (n + 1) (k + 1) w

/-- All earlier conflicts end by b. The last conflict occupies the gaps
between b and e, and may leave unused observations after e. -/
inductive Packing (fits : Nat → V → Prop) : Nat → Nat → Prop where
  | empty {n : Nat} : Packing fits n 0
  | add {b e n k : Nat} : Packing fits b k → b < e → e ≤ n → ¬ Fixed fits b e →
      Packing fits n (k + 1)

private theorem Packing.extend (p : Packing fits b k) (h : b ≤ n) : Packing fits n k := by
  cases p with
  | empty => exact .empty
  | add earlier sep stop bad => exact .add earlier sep (Nat.le_trans stop h) bad

private theorem appendFit (h : Throughout fits b n v) (now : fits (n + 1) v) :
    Throughout fits b (n + 1) v := by
  intro i lo hi
  cases Nat.eq_or_lt_of_le hi with
  | inl eq => exact eq.symm ▸ now
  | inr lt => exact h i lo (Nat.le_of_lt_succ lt)

theorem unchangedIff : Explains fits n 0 v ↔ Throughout fits 0 n v := by
  constructor
  · intro p
    generalize hk : 0 = k at p
    induction p with
    | start first =>
      intro i _ hi
      exact (Nat.eq_zero_of_le_zero hi).symm ▸ first
    | keep _ now ih => exact appendFit (ih hk) now
    | change => cases hk
  · intro all
    induction n with
    | zero => exact .start (all 0 (Nat.zero_le _) (Nat.le_refl _))
    | succ n ih =>
      exact .keep (ih fun i l h => all i l (Nat.le_succ_of_le h))
        (all _ (Nat.zero_le _) (Nat.le_refl _))

/-- The induction extends even over later observations consistent with v.
At a switch, a last conflict cannot start in this extension. Delete it
and use the bound on all conflicts ending before the switch. -/
private theorem boundAfter (p : Explains fits n k v) :
    ∀ {last m}, Packing fits last m →
      (∀ i, n < i → i ≤ last → fits i v) → m ≤ k := by
  induction p with
  | @start v first =>
    intro last m pack later
    cases pack with
    | empty => exact Nat.zero_le _
    | add _ _ stop bad =>
      apply False.elim
      apply bad
      refine ⟨v, fun i _ hi => ?_⟩
      cases i with
      | zero => exact first
      | succ i => exact later _ (Nat.zero_lt_succ _) (Nat.le_trans hi stop)
  | keep _ now ih =>
    intro last m pack later
    apply ih pack
    intro i lo hi
    cases Nat.eq_or_lt_of_le lo with
    | inl eq => exact eq ▸ now
    | inr lt => exact later i lt hi
  | @change n _ _ w _ now _ ih =>
    intro last m pack later
    cases pack with
    | empty => exact Nat.zero_le _
    | @add b _ _ _ earlier _ stop bad =>
      cases Nat.lt_or_ge b (n + 1) with
      | inl lt =>
        exact Nat.succ_le_succ (ih earlier fun _ lo hi =>
          False.elim (Nat.not_lt_of_ge (Nat.le_trans hi (Nat.le_of_lt_succ lt)) lo))
      | inr ge =>
        apply False.elim
        apply bad
        refine ⟨w, fun i lo hi => ?_⟩
        cases Nat.eq_or_lt_of_le (Nat.le_trans ge lo) with
        | inl eq => exact eq ▸ now
        | inr lt => exact later i lt (Nat.le_trans hi stop)

/-- This direction requires neither decidability nor a search procedure. -/
theorem packingBound (pack : Packing fits n m) (p : Explains fits n k v) : m ≤ k :=
  boundAfter p pack fun _ lo hi => False.elim (Nat.not_lt_of_ge hi lo)

/-- A complete list of admissible evaluations and decidable individual
fits suffice to check interval feasibility. No equality test on V is used. -/
def finiteTest (fits : Nat → V → Prop) [∀ i v, Decidable (fits i v)]
    (menu : List V) (complete : ∀ v, v ∈ menu) (b e : Nat) : Decidable (Fixed fits b e) :=
  letI : ∀ v, Decidable (Throughout fits b e v) := fun v =>
    match findOrRefute (fun i => b ≤ i ∧ i ≤ e ∧ ¬ fits i v) (upto (e + 1)) with
    | .inl ⟨i, _, lo, hi, reject⟩ => .isFalse fun all => reject (all i lo hi)
    | .inr miss => .isTrue fun i lo hi =>
      if h : fits i v then h
      else False.elim (miss.down i (memUpto (Nat.lt_succ_of_le hi)) ⟨lo, hi, h⟩)
  match findOrRefute (Throughout fits b e) menu with
  | .inl hit => .isTrue ⟨hit.val, hit.property.2⟩
  | .inr miss => .isFalse fun ⟨v, all⟩ => miss.down v (complete v) all

/-- Keep all possible final evaluations of the current block. A failed
extension forces a switch from *every* one of them, and supplies the next
conflict. Its last observation starts the next block. -/
private def greedy (n : Nat) (possible : ∀ i, i ≤ n → ∃ v, fits i v)
    (test : ∀ b e, b < e → e ≤ n → Decidable (Fixed fits b e)) :
    { p : Nat × Nat // let (b, k) := p
      b ≤ n ∧ Packing fits b k ∧ Fixed fits b n ∧
      ∀ v, Throughout fits b n v → Explains fits n k v } :=
  match n with
  | 0 => ⟨(0, 0), by
    obtain ⟨v, first⟩ := possible 0 (Nat.zero_le _)
    exact ⟨Nat.zero_le _, .empty, ⟨v, unchangedIff.mp (.start first)⟩,
      fun _ all => unchangedIff.mpr all⟩⟩
  | n + 1 =>
    let prev := greedy n (fun i h => possible i (Nat.le_succ_of_le h))
      (fun a e lt h => test a e lt (Nat.le_succ_of_le h))
    let b := prev.val.1
    let k := prev.val.2
    have le : b ≤ n := prev.property.1
    match test b (n + 1) (Nat.lt_succ_of_le le) (Nat.le_refl _) with
    | .isTrue ok => ⟨(b, k), by
      obtain ⟨_, pack, _, realize⟩ := prev.property
      refine ⟨Nat.le_succ_of_le le, pack, ok, fun w all => ?_⟩
      exact .keep (realize w fun i l h => all i l (Nat.le_succ_of_le h))
        (all _ (Nat.le_succ_of_le le) (Nat.le_refl _))⟩
    | .isFalse bad => ⟨(n + 1, k + 1), by
      obtain ⟨_, pack, ⟨v, old⟩, realize⟩ := prev.property
      obtain ⟨w, now⟩ := possible (n + 1) (Nat.le_refl _)
      refine ⟨Nat.le_refl _, .add pack (Nat.lt_succ_of_le le) (Nat.le_refl _) bad,
        ⟨w, fun i l h => (Nat.le_antisymm l h) ▸ now⟩, fun z all => ?_⟩
      have last := all _ (Nat.le_refl _) (Nat.le_refl _)
      exact .change (realize v old) last fun eq => bad ⟨v, appendFit old (eq.symm ▸ last)⟩⟩

/-- Compute the number and certify both directions. Only the interval
tests are needed at run time. -/
def minimumChanges (n : Nat) (possible : ∀ i, i ≤ n → ∃ v, fits i v)
    (test : ∀ b e, b < e → e ≤ n → Decidable (Fixed fits b e)) :
    { k : Nat // (∃ v, Explains fits n k v) ∧ Packing fits n k } :=
  let result := greedy n possible test
  ⟨result.val.2, by
    obtain ⟨le, pack, ⟨v, final⟩, realize⟩ := result.property
    exact ⟨⟨v, realize v final⟩, pack.extend le⟩⟩

/-- The least number of changes equals the most conflicts with disjoint
gaps. If even one observation is impossible, repair of the model is due
before this count has an interpretation. -/
theorem exactChanges (n : Nat) (possible : ∀ i, i ≤ n → ∃ v, fits i v)
    (test : ∀ b e, b < e → e ≤ n → Decidable (Fixed fits b e)) :
    ∃ k, (∃ v, Explains fits n k v) ∧ Packing fits n k ∧
      (∀ m v, Explains fits n m v → k ≤ m) ∧ (∀ m, Packing fits n m → m ≤ k) := by
  obtain ⟨k, ⟨v, p⟩, q⟩ := minimumChanges n possible test
  exact ⟨k, ⟨v, p⟩, q, fun _ _ => packingBound q, fun _ r => packingBound r p⟩

/-! ## Choices among known alternatives

An application owes evidence for implementation, the menu, its perception,
and a common identification of outcomes across observations. Even with these
in place, strict maximization is an assumption. A tie with a variable tie
breaker need not reveal a strict preference.
-/

structure Choice (X : Type u) where
  picked : X
  enacted : X
  feasible : X → Prop
  perceived : X → Prop

variable {X : Type u}

def Choice.valid (c : Choice X) : Prop :=
  c.picked = c.enacted ∧ c.feasible c.picked ∧ ∀ x, c.feasible x ↔ c.perceived x

/-- `preferred x y` compares the chosen outcome x to the alternative y. -/
def Choice.rationalized (c : Choice X) (preferred : X → X → Prop) : Prop :=
  c.valid ∧ ∀ x, c.perceived x → x ≠ c.picked → preferred c.picked x

def strict (record : Nat → Choice X) (i : Nat) (score : X → Nat) : Prop :=
  (record i).rationalized (fun x y => score y < score x)

/-- With arbitrary tie breaking, even a constant evaluation explains
any such record of correctly perceived and implemented choices. -/
theorem tiesAllowConstant (record : Nat → Choice X)
    (valid : ∀ i, i ≤ n → (record i).valid) :
    Explains (fun i (s : X → Nat) =>
      (record i).rationalized (fun x y => s y ≤ s x)) n 0 (fun _ => 0) := by
  apply unchangedIff.mpr
  intro i _ hi
  exact ⟨valid i hi, fun _ _ _ => Nat.le_refl _⟩

namespace Workshop

/-- A hypothetical workshop has time for one of two available jobs.
These job names are treated as the entire outcomes in the first model. -/
inductive Job where
  | ship | inspect | repair

open Job

private def pair (x y : Job) : Choice Job :=
  ⟨x, x, fun z => z = x ∨ z = y, fun z => z = x ∨ z = y⟩

/-- Five observations. The first job of each pair was carried out. -/
def record : Nat → Choice Job
  | 0 | 3 => pair ship inspect
  | 1 | 4 => pair inspect repair
  | _ => pair repair ship

private theorem pairFits {x y : Job} {s : Job → Nat} (h : s y < s x) :
    (pair x y).rationalized (fun a b => s b < s a) := by
  refine ⟨⟨rfl, .inl rfl, fun _ => Iff.rfl⟩, fun z hz ne => ?_⟩
  cases hz with
  | inl eq => exact False.elim (ne eq)
  | inr eq => exact eq.symm ▸ h

private theorem cycle {s : Job → Nat} (a : strict record 0 s)
    (b : strict record 1 s) (c : strict record 2 s) : False :=
  have ab : s inspect < s ship := a.2 inspect (.inr rfl) (fun h => by cases h)
  have bc : s repair < s inspect := b.2 repair (.inr rfl) (fun h => by cases h)
  have ca : s ship < s repair := c.2 ship (.inr rfl) (fun h => by cases h)
  Nat.lt_irrefl _ (Nat.lt_trans ca (Nat.lt_trans bc ab))

/-- The conflicts [0,2] and [2,4] share only observation 2. The proof
ranges over all natural scores on jobs, including ones with ties. -/
theorem twoConflicts : Packing (strict record) 4 2 := by
  have first : ¬ Fixed (strict record) 0 2 := by
    rintro ⟨s, h⟩
    exact cycle (h 0 (by decide) (by decide)) (h 1 (by decide) (by decide))
      (h 2 (by decide) (by decide))
  have second : ¬ Fixed (strict record) 2 4 := by
    rintro ⟨s, h⟩
    exact cycle (h 3 (by decide) (by decide)) (h 4 (by decide) (by decide))
      (h 2 (by decide) (by decide))
  exact .add (.add .empty (by decide) (Nat.le_refl _) first)
    (by decide) (Nat.le_refl _) second

/-- A single conditional rule. A defect report raises the priority of repair.
Its timing is a possible additional fact, not inferred from the job record. -/
def priority (defect : Bool) : Job → Nat
  | ship => 2
  | inspect => 1
  | repair => if defect then 3 else 0

def report : Nat → Bool
  | 2 | 3 => true
  | _ => false

private theorem shipFirst (d : Bool) : strict record 0 (priority d) :=
  pairFits (x := ship) (y := inspect) (s := priority d) (Nat.le_refl 2)

private theorem inspectFirst : strict record 1 (priority false) :=
  pairFits (x := inspect) (y := repair) (s := priority false) (by decide)

private theorem repairFirst : strict record 2 (priority true) :=
  pairFits (x := repair) (y := ship) (s := priority true) (by decide)

/-- Exactly two changes suffice among job scores. The very same five
choices admit zero changes among rules that also see the defect report. -/
theorem twoChangesOrOneRule :
    (∀ k s, Explains (strict record) 4 k s → 2 ≤ k) ∧
    Explains (strict record) 4 2 (priority false) ∧
    Explains (fun i (rule : Bool → Job → Nat) => strict record i (rule (report i)))
      4 0 priority := by
  have diff : priority false ≠ priority true :=
    fun h => Nat.noConfusion (show 0 = 3 from congrFun h repair)
  refine ⟨fun _ _ => packingBound twoConflicts, ?_, ?_⟩
  · exact .change (.keep (.change (.keep (.start (shipFirst false)) inspectFirst)
      repairFirst diff) (shipFirst true)) inspectFirst (Ne.symm diff)
  · exact .keep (.keep (.keep (.keep (.start (shipFirst false)) inspectFirst)
      repairFirst) (shipFirst true)) inspectFirst

/-- Hypothetical sixth observation. Verify that no defect was reported
and that repair again beat shipping on the same menu as at index 2.
At indices 0, 1 and 5 the report is now the same. This excludes all
fixed strict scores using only that report. Other context may be missing. -/
theorem sixthExcludesReportRule (jobs : Nat → Choice Job) (seen : Nat → Bool)
    (firstFive : ∀ i, i < 5 → jobs i = record i ∧ seen i = report i)
    (again : jobs 5 = record 2) (quiet : seen 5 = false) :
    ¬ Fixed (fun i (rule : Bool → Job → Nat) => strict jobs i (rule (seen i))) 0 5 := by
  rintro ⟨rule, all⟩
  have row (i j : Nat) (hi : i ≤ 5) (same : jobs i = record j)
      (noReport : seen i = false) : strict record j (rule false) := by
    unfold strict
    rw [← same, ← noReport]
    exact all i (Nat.zero_le _) hi
  obtain ⟨a, ha⟩ := firstFive 0 (by decide)
  obtain ⟨b, hb⟩ := firstFive 1 (by decide)
  exact cycle (row 0 0 (by decide) a ha) (row 1 1 (by decide) b hb)
    (row 5 2 (by decide) again quiet)

end Workshop

end ChangingEnds

end Dao.Alignment.Theory.SignalAuditAndEnds
