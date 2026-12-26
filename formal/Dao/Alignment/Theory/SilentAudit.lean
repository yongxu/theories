import Dao.Core.Kernel.FiniteResponse
import Dao.Alignment.Theory.SignalResponse
import Dao.Alignment.Theory.DistinctionGenesis

set_option genInjectivity false
set_option autoImplicit false

/-!
# How many silent incidents still need attention?

**Main theorem.** `canDecideIff`: Exact condition for deciding whether total silent incidents cross the threshold within the given check budget.

Fix the record so far. For N initially reporting faults, r routine closures,
m independently checked and h of those still faulty, the known contribution
is N − r + h. The list u names the remaining r − m closures, once each.
No new faults or other changes occur. Every assignment of outcomes on u
is possible. Outside u the answers are held fixed, even on repeated queries.

One independent check tells the truth about one named incident. How the
system obtains such access remains open. The bounds concern certainty
over all completions, without a probability model.
-/

namespace Dao.Alignment.Theory.SilentAudit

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

end Dao.Alignment.Theory.SilentAudit
