import Becoming.Flow
import Becoming.Kernel.Modal
import Becoming.LegacyPrelude

/-!
Clearing receipts at each consolidation adds exactly one extra rate for every later
period in which the same liability is requested. Identities have decidable equality,
the stream is finite, and each identity has a fixed natural-number rate. Strict excess
occurs exactly when a positive-rate name recurs across periods. If two distinct
names have the same positive rate, an update reading only the carried total and the
next name must disagree with the retained assessment on one of two histories.

Huang Zongxi, 明夷待訪錄·田制三, V3Q02.txt:115, writes 「未嘗減庸、調於租內，而復斂丁身錢米」.
He describes renewed personal and household charges under the Song after Yang Yan's consolidation.
Line 116 describes renewed service after the Single Whip reform, then Ni Yuanlu's
merger of three military levies, 「倪元璐為戶部，合三餉為一」. The unit-rate example
represents the two renewed demands and carries the third merger into an empty period.
-/

namespace Becoming.NamesLostInATotal

variable {α : Type}

section Ledgers

variable [DecidableEq α]

local instance receiptMembership (x : α) (xs : List α) : Decidable (x ∈ xs) :=
  decidable_of_iff (xs.contains x = true) ListTests.contains_true_iff

/-- A name occurs at most once per period for the purpose of changing the assessment. -/
def periodCount (x : α) : List (List α) → Nat
  | [] => 0
  | p :: ps => if x ∈ p then periodCount x ps + 1 else periodCount x ps

/-- The requested identities. Init’s `List.eraseDups` lists each once. -/
def names (ps : List (List α)) : List α := ps.flatten.eraseDups

/-- A requested liability increases the standing rate when its receipt is absent. -/
def addedRate (w : α → Nat) (seen p : List α) (x : α) : Nat :=
  if x ∈ p then (if x ∈ seen then 0 else w x) else 0

/-- Sum each period's newly added rates. Only the receipt list changes at the
boundary. The registry enumerates liabilities and carries no receipt information. -/
def run (retain : Bool) (registry : List α) (w : α → Nat) (seen : List α) :
    List (List α) → Nat
  | [] => 0
  | p :: ps => total registry (addedRate w seen p) +
      run retain registry w (if retain then p ++ seen else []) ps

/-- The final standing rate starting from a common base and empty receipts. -/
def standing (retain : Bool) (base : Nat) (w : α → Nat) (ps : List (List α)) : Nat :=
  base + run retain (names ps) w [] ps

/-- With receipts cleared, each registry entry contributes its rate per requesting period. -/
theorem cleared_adds_per_period (registry : List α) (w : α → Nat) (ps : List (List α)) :
    run false registry w [] ps = total registry (fun x => w x * periodCount x ps) := by
  induction ps with
  | nil => exact (total_zero registry).symm
  | cons p ps ih =>
    change total registry (addedRate w [] p) + run false registry w [] ps = _
    rw [ih, ← total_add]
    apply total_congr
    intro x
    change addedRate w [] p x + w x * periodCount x ps =
      w x * (if x ∈ p then periodCount x ps + 1 else periodCount x ps)
    by_cases here : x ∈ p
    · rw [addedRate, if_pos here, if_neg ListTests.not_mem_nil, if_pos here,
          Nat.mul_succ, Nat.add_comm]
    · rw [addedRate, if_neg here, if_neg here, Nat.zero_add]

/-- With receipts retained, each requested registry entry contributes its rate once if unseen. -/
theorem retained_adds_once (registry : List α) (w : α → Nat) (seen : List α)
    (ps : List (List α)) :
    run true registry w seen ps = total registry (addedRate w seen ps.flatten) := by
  induction ps generalizing seen with
  | nil =>
    apply Eq.symm
    exact total_eq_zero fun x _ => if_neg (ListTests.not_mem_nil (a := x))
  | cons p ps ih =>
    change total registry (addedRate w seen p) + run true registry w (p ++ seen) ps =
      total registry (addedRate w seen (p ++ ps.flatten))
    rw [ih, ← total_add]
    apply total_congr
    intro x
    by_cases here : x ∈ p
    · have received := mem_append_of_left seen here
      have requested := mem_append_of_left ps.flatten here
      delta addedRate
      rw [if_pos here, if_pos requested]
      by_cases later : x ∈ ps.flatten
      · rw [if_pos later, if_pos received, Nat.add_zero]
      · rw [if_neg later, Nat.add_zero]
    · delta addedRate
      rw [if_neg here, Nat.zero_add]
      by_cases later : x ∈ ps.flatten
      · rw [if_pos later, if_pos (mem_append_of_right p later)]
        by_cases old : x ∈ seen
        · rw [if_pos old, if_pos (mem_append_of_right p old)]
        · rw [if_neg old, if_neg (fun m => (mem_append_cases m).elim here old)]
      · rw [if_neg later, if_neg (fun m => (mem_append_cases m).elim here later)]

/-- Counting periods gives a positive count exactly for names in the whole stream. -/
theorem periodCount_pos_iff (x : α) (ps : List (List α)) :
    0 < periodCount x ps ↔ x ∈ ps.flatten := by
  induction ps with
  | nil => exact ⟨(fun h => nomatch h), (fun m => nomatch m)⟩
  | cons p ps ih =>
    change 0 < (if x ∈ p then periodCount x ps + 1 else periodCount x ps) ↔ x ∈ p ++ ps.flatten
    by_cases here : x ∈ p
    · rw [if_pos here]
      exact ⟨fun _ => mem_append_of_left _ here, fun _ => Nat.succ_pos _⟩
    · rw [if_neg here]
      exact ⟨fun h => mem_append_of_right p (ih.mp h),
        fun h => ih.mpr ((mem_append_cases h).resolve_left here)⟩

/-- The cleared standing rate equals the retained rate plus each liability's rate
times its number of appearances in distinct periods after its first. -/
theorem cleared_eq_retained_add_repeats (base : Nat) (w : α → Nat) (ps : List (List α)) :
    standing false base w ps = standing true base w ps +
      total (names ps) (fun x => w x * (periodCount x ps - 1)) := by
  delta standing
  rw [cleared_adds_per_period, retained_adds_once, Nat.add_assoc, ← total_add]
  apply congrArg (base + ·)
  apply total_congr
  intro x
  delta addedRate
  cases count : periodCount x ps with
  | zero =>
    have absent : x ∉ ps.flatten := fun h =>
      Nat.not_lt_zero 0 (count ▸ (periodCount_pos_iff x ps).mpr h)
    rw [if_neg absent]
    rfl
  | succ n =>
    have present := (periodCount_pos_iff x ps).mp (count ▸ Nat.succ_pos n)
    rw [if_pos present, if_neg ListTests.not_mem_nil, Nat.mul_succ, Nat.add_comm]
    rfl

/-- Strict excess occurs exactly when a positive-rate name recurs in distinct periods. -/
theorem strict_excess_iff_recurrence (base : Nat) (w : α → Nat) (ps : List (List α)) :
    standing true base w ps < standing false base w ps ↔
      ∃ x ∈ names ps, 1 < periodCount x ps ∧ 0 < w x := by
  rw [cleared_eq_retained_add_repeats]
  constructor
  · intro h
    obtain ⟨x, mem, cost⟩ := total_pos _ (Nat.pos_of_lt_add_right h)
    change 0 < w x * (periodCount x ps - 1) at cost
    refine ⟨x, mem, Nat.gt_of_not_le fun atMostOne => ?_, Nat.pos_of_ne_zero fun zero => ?_⟩
    · rw [sub_eq_zero_of_le atMostOne, Nat.mul_zero] at cost
      exact Nat.not_lt_zero 0 cost
    · rw [zero, Nat.zero_mul] at cost
      exact Nat.not_lt_zero 0 cost
  · intro ⟨x, mem, repeats, positive⟩
    exact Nat.lt_add_of_pos_right (total_pos_of_mem mem (Nat.mul_pos positive
      (SupportGated.sub_pos_of_lt repeats)))

/-- With receipts retained, removing every boundary gives the same final assessment. -/
theorem retaining_eq_single_period (base : Nat) (w : α → Nat) (ps : List (List α)) :
    standing true base w ps = standing true base w [ps.flatten] := by
  delta standing names
  rw [retained_adds_once, retained_adds_once]
  change _ = base + total (ps.flatten ++ []).eraseDups (addedRate w [] (ps.flatten ++ []))
  rw [ListTests.append_nil]

/-- After a first request the retained assessment carries the base plus that name's rate. -/
theorem retained_single_request (base : Nat) (w : α → Nat) (x : α) :
    standing true base w [[x]] = base + w x := by
  delta standing
  rw [retained_adds_once]
  change base + addedRate w [] [x] x = _
  have present : x ∈ [x] := .head []
  rw [addedRate, if_pos present, if_neg ListTests.not_mem_nil]

/-- After two singleton requests a repeated name contributes zero on the second
request, and a fresh one contributes its rate. -/
theorem retained_two_requests (base : Nat) (w : α → Nat) (x y : α) :
    standing true base w [[x], [y]] =
      if y = x then base + w x else (base + w x) + w y := by
  have roster : names [[x], [y]] = (if y == x then [x] else [x, y]) := by
    change (match (y == x) || false with
      | true => [x]
      | false => [x, y]) = _
    cases (y == x) <;> rfl
  have added (z : α) (requested : z ∈ [x, y]) : addedRate w [] [x, y] z = w z := by
    rw [addedRate, if_pos requested, if_neg ListTests.not_mem_nil]
  delta standing
  rw [retained_adds_once, roster]
  by_cases same : y = x
  · have eqTest : (y == x) = true := decide_eq_true same
    rw [if_pos same, if_pos eqTest]
    change base + addedRate w [] [x, y] x = _
    rw [added x (.head _)]
  · have neqTest : (y == x) ≠ true := fun h => same (of_decide_eq_true h)
    rw [if_neg same, if_neg neqTest]
    change base + (addedRate w [] [x, y] x + addedRate w [] [x, y] y) = _
    rw [added x (.head _), added y (.tail _ (.head _)), Nat.add_assoc]

end Ledgers

/-- Even on the singleton histories [a] and [b], their common carried total cannot
decide membership of a when the distinct names have equal rate. -/
theorem total_cannot_decide_receipt (base : Nat) (w : α → Nat) {a b : α}
    (different : a ≠ b) (same : w a = w b) :
    ¬ ∃ read : Nat → Prop,
      (read (base + w a) ↔ a ∈ [a]) ∧ (read (base + w b) ↔ a ∈ [b]) := by
  let receipts (first : Bool) : List α := [if first then a else b]
  let carried (first : Bool) := base + total (receipts first) w
  let live (_ : Unit) (first : Bool) := a ∈ receipts first
  intro ⟨read, afterA, afterB⟩
  have decoder : Kernel.Modal.ExactSummary live carried :=
    ⟨fun _ => read, fun _ first => by cases first <;> assumption⟩
  have collision : carried true = carried false := congrArg (base + ·) same
  have agree := (Kernel.Modal.exactSummary_iff_fibers live carried).mp decoder true false collision ()
  exact different (ListTests.mem_singleton_iff.mp (agree.mp (.head [])))

/-- On the next request for a, every update using only the carried total and the
requested identity fails on at least one of the two streams when a and b are distinct
and equally costly at a positive rate. -/
theorem total_update_cannot_match_both [DecidableEq α] (base : Nat) (w : α → Nat) {a b : α}
    (different : a ≠ b) (same : w a = w b) (positive : 0 < w a) (update : Nat → α → Nat) :
    ¬ (update (standing true base w [[a]]) a = standing true base w [[a], [a]] ∧
       update (standing true base w [[b]]) a = standing true base w [[b], [a]]) := by
  intro ⟨afterA, afterB⟩
  rw [retained_single_request, retained_two_requests, if_pos rfl] at afterA
  rw [retained_single_request, retained_two_requests, if_neg different] at afterB
  apply total_cannot_decide_receipt base w different same
  refine ⟨fun z => update z a = z, ⟨fun _ => .head [], fun _ => afterA⟩, ?_⟩
  constructor
  · intro unchanged
    have rises : base + w b < (base + w b) + w a := Nat.lt_add_of_pos_right positive
    exact (Nat.ne_of_lt rises (unchanged.symm.trans afterB)).elim
  · intro receipt
    exact (different (ListTests.mem_singleton_iff.mp receipt)).elim

inductive Levy where
  | personAndHousehold | service | oldSupply | newSupply | trainingSupply
  deriving DecidableEq

/-- A unit-rate stream for the three mergers in 田制三 (V3Q02.txt:115–116).
The Song repeats the personal and household obligation, and the later Ming repeats the service
obligation. The final military merger is followed by no further request in the witness. -/
def threeMergers : List (List Levy) :=
  [[.personAndHousehold], [.personAndHousehold, .service],
   [.service, .oldSupply, .newSupply, .trainingSupply], []]

/-- Two renewed obligations across Huang's three mergers give seven units against
five with receipts (田制三, V3Q02.txt:115–116, illustrative unit rates). -/
theorem two_renewals_add_two :
    standing false 0 (fun _ => 1) threeMergers = 7 ∧
    standing true 0 (fun _ => 1) threeMergers = 5 := by decide

/-- A within-period repeat followed by a fresh name gives equal standing rates. -/
theorem within_period_repeat_adds_no_excess :
    let ps := [[false, false], [], [true]]
    standing false 3 (fun x => if x then 2 else 1) ps = 6 ∧
    standing true 3 (fun x => if x then 2 else 1) ps = 6 := by decide

/-- A recurring zero-rate liability gives no excess on its own. -/
theorem zero_rate_recurrence :
    let ps := [[true], [true]]
    1 < periodCount true ps ∧ standing false 3 (fun _ => 0) ps =
      standing true 3 (fun _ => 0) ps := by decide

end Becoming.NamesLostInATotal
