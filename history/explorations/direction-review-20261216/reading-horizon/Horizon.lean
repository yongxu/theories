import Dao.Core.Observation
import Change

/-! Exact summaries for the two families of earnings queries in §6. -/

namespace ReadingHorizon

open Dao.Core.Observation Dao.Core.Arithmetic

/-- A question reports the two actual gross receipts at an allowed relative time.
There is one state of affairs for each reachable training length m. -/
def query (k H : Nat) (question : Fin H × Income) (m : Nat) : Prop :=
  receipt k m question.1.val = question.2

theorem agree_iff (k H m n : Nat) :
    ContextEq (query k H) m n ↔ ∀ t, t < H → receipt k m t = receipt k n t := by
  constructor
  · intro h t ht
    exact (h (⟨t,ht⟩, receipt k n t)).mpr rfl
  · rintro h ⟨t,pay⟩
    change receipt k m t.val = pay ↔ receipt k n t.val = pay
    rw [h t.val t.isLt]

/-- The distance to the zero c field after the first update, from current weights.
Only used at histories where the left slot is occupied and the field negative. -/
def margin (s : Scene) : Nat :=
  match s.1 with
  | some r => 3*r.v - (r.u+1)
  | none => 0

theorem measured (m : Nat) : margin (history m) = 37+m := by
  rw [reached]
  simp only [margin, pair]
  omega

theorem earliest {m n : Nat} (h : m < n) :
    (∀ t, t < 37+m → receipt 3 m t = receipt 3 n t) ∧
    receipt 3 m (37+m) ≠ receipt 3 n (37+m) := by
  constructor
  · intro t ht
    rw [ordinary ht, ordinary (by omega)]
  · rw [(after_change m).1, ordinary (by omega)]
    decide

/-- Measure the present state. Collapse margins only beyond the last allowed query. -/
def keep (H m : Nat) : Nat := min H (margin (history m))

theorem fibers (H m n : Nat) :
    ContextEq (query 3 H) m n ↔ keep H m = keep H n := by
  rw [agree_iff, keep, keep, measured, measured]
  constructor
  · intro agree
    have left (h : m < n) (seen : 37+m < H) : False := (earliest h).2 (agree _ seen)
    have right (h : n < m) (seen : 37+n < H) : False := (earliest h).2 (agree _ seen).symm
    rcases Nat.lt_trichotomy m n with h | h | h
    · have := Nat.le_of_not_gt (left h)
      omega
    · rw [h]
    · have := Nat.le_of_not_gt (right h)
      omega
  · intro same t ht
    by_cases h : m = n
    · rw [h]
    rw [ordinary (m := m) (by omega), ordinary (m := n) (by omega)]

/-- This is both sufficiency and necessity, also for nonnumeric labels. -/
theorem exact_iff {Q : Type _} (H : Nat) (q : Nat → Q) :
    ExactSummary (query 3 H) q ↔ ∀ m n, q m = q n → keep H m = keep H n := by
  rw [exactSummaryIffFibers]
  exact ⟨fun h m n e => (fibers H m n).mp (h m n e),
    fun h m n e => (fibers H m n).mpr (h m n e)⟩

theorem sufficient (H : Nat) : ExactSummary (query 3 H) (keep H) :=
  (exact_iff H _).mpr (fun _ _ h => h)

/-- Every smaller alphabet fails. At the bound we give explicit finite labels. -/
theorem capacity (H N : Nat) :
    (∃ q : Nat → Fin N, ExactSummary (query 3 H) q) ↔ max 1 (H-36) ≤ N := by
  constructor
  · rintro ⟨q,ok⟩
    obtain ⟨i,j,lt,bound,same⟩ :=
      revisitsWithin (List.finRange N) q (fun _ _ => List.mem_finRange _)
    rw [List.length_finRange] at bound
    have eq := (exact_iff H q).mp ok i j same
    rw [keep, keep, measured, measured] at eq
    omega
  · intro enough
    refine ⟨fun m => ⟨min m (H-37), by omega⟩, (exact_iff H _).mpr ?_⟩
    intro m n e
    have eq : min m (H-37) = min n (H-37) := congrArg Fin.val e
    rw [keep, keep, measured, measured]
    omega

/-- A shared code for every horizon has to identify the entire length. -/
theorem all_horizons {Q : Type _} (q : Nat → Q) :
    (∀ H, ExactSummary (query 3 H) q) ↔ ∀ m n, q m = q n → m = n := by
  constructor
  · intro ok m n e
    have h := (exact_iff _ _).mp (ok (38+m+n)) m n e
    rw [keep, keep, measured, measured] at h
    omega
  · intro inj H
    exact (exact_iff H _).mpr fun m n e => congrArg (keep H) (inj m n e)

theorem no_finite_code (N : Nat) :
    ¬ ∃ q : Nat → Fin N, ∀ H, ExactSummary (query 3 H) q := by
  rintro ⟨q,ok⟩
  have := (capacity (37+N) N).mp ⟨q, ok _⟩
  omega

/-- Leave the training rule alone. The same single symbol always suffices. -/
theorem no_switch (H : Nat) : ExactSummary (query 1 H) (fun _ => ()) := by
  apply (exactSummaryIffFibers _ _).mpr
  intro m n _
  apply (agree_iff 1 H m n).mpr
  intro t _
  rw [unchanged, unchanged]

/-- A one-round obstruction to using this margin with arbitrary partners. -/
theorem partner_matters :
    let both : Scene := (birth alternating, birth alternating)
    initial.1 = both.1 ∧ margin initial = margin both ∧
    income initial = (20,20) ∧ income both = (15,15) := by
  decide +kernel

end ReadingHorizon
