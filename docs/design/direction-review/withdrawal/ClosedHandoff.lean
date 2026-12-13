import RememberAct

/-!
Three readers for one installation, one withdrawal and one test bench.
The terminal check is the actual local decoder of the selected protocol.
These are prices of specified protocols, not a lower bound for all possible
ways of storing a record or a requirement to risk a further exposure.
-/

namespace ClosedHandoff

open EncounterEntry PendingEntry ActingNames ReturnVisit LivingRecord GuidedVisit
open RepeatedRead RememberAct
open AfterLoss (Pair)
open LaterNotice (fourth trialBill)
open Retest (Input Mask left both)
open KeptAfterLoss (start startEq cut)

def paid (how : Protocol) (p : Pair) (r s : Nat) (h phase : Bool) (ds : List Nat) :=
  ∀ x : Input, ∃ y, start p r s h true phase x = some y ∧ faithful how ds y x

private theorem compare (how : Protocol) (p : Pair) (r s : Nat) (h phase : Bool)
    (ds : List Nat) (a b : Nat) (fuel : 1 ≤ a) (clock : 1 ≤ b)
    (withA : ∀ x : Input, false ∈ x.val → ∀ st, able st → missed st = false →
      ∀ q, faithful how ds (st, shape x q) x ↔
        9 + ds.length ≤ st.reserve ∧ 4 + ds.length ≤ st.stepsLeft)
    (onlyB : ∀ st, able st → ∀ q, faithful how ds (st, shape Retest.right q) Retest.right ↔
        9 + a * ds.length ≤ st.reserve ∧ 4 + b * ds.length ≤ st.stepsLeft) :
    paid how p r s h phase ds ↔
      27 + trialBill h + a * ds.length ≤ r + 29 ∧ 18 + b * ds.length ≤ s + 15 := by
  let st := cut true (common p r s h)
  have ok := readyAfter p r s h
  have money : st.reserve + 18 + trialBill h = r + 29 := by
    cases p <;> cases h <;> rfl
  have time : st.stepsLeft = s + 1 := rfl
  have enough : 9 + a * ds.length ≤ st.reserve ∧ 4 + b * ds.length ≤ st.stepsLeft ↔
      27 + trialBill h + a * ds.length ≤ r + 29 ∧ 18 + b * ds.length ≤ s + 15 := by omega
  rw [← enough]
  constructor
  · intro done
    obtain ⟨y, initial, works⟩ := done Retest.right
    rw [startEq] at initial
    cases Option.some.inj initial
    exact (onlyB st ok (!phase)).mp works
  · intro budgets x
    refine ⟨_, startEq p r s h true phase x, ?_⟩
    by_cases on : false ∈ x.val
    · have more := Nat.mul_le_mul_right ds.length fuel
      have long := Nat.mul_le_mul_right ds.length clock
      rw [one_mul] at more long
      exact (withA x on st ok rfl (!phase)).mpr (by omega)
    · have e : x = Retest.right := by
        rcases profiles x with rfl | rfl | rfl
        · exact False.elim (on (by simp [left]))
        · rfl
        · exact False.elim (on (by simp [both]))
      subst x
      exact (onlyB st ok (!phase)).mpr budgets

theorem repaired (p : Pair) (r s : Nat) (h phase : Bool) (ds : List Nat) :
    paid (plain true) p r s h phase ds ↔
      27 + trialBill h + 7 * ds.length ≤ r + 29 ∧ 18 + 2 * ds.length ≤ s + 15 := by
  apply compare _ _ _ _ _ _ _ 7 2 (by decide) (by decide)
  · intro x on st ok _ q
    simpa only [one_mul] using price (litA true x on) ds (st, shape x q) ⟨ok, q, rfl⟩
  · exact fun st ok q => price litB ds (st, shape Retest.right q) ⟨ok, q, rfl⟩

theorem remembered (p : Pair) (r s : Nat) (h phase : Bool) (ds : List Nat) :
    paid history p r s h phase ds ↔
      27 + trialBill h + 6 * ds.length ≤ r + 29 ∧ 18 + ds.length ≤ s + 15 := by
  simpa only [one_mul] using
    compare history p r s h phase ds 6 1 (by decide) (by decide)
      (fun x on st ok prev q => by
        simpa only [one_mul] using
          price (staysA x on) ds (st, shape x q) ⟨⟨ok, q, rfl⟩, prev⟩)
      (fun st ok q => price staysB ds (st, shape Retest.right q) ⟨ok, Or.inr ⟨q, rfl⟩⟩)

def twice (how : Protocol) (r s : Nat) :
    Option (List Mask × Mask × Nat × Nat × Option (Act × Nat × Nat)) := do
  let y ← start .zeroTwo r s false true false Retest.right
  let (ms, z) ← perform how [0,0] y
  let result := (runOps z.1 (accept fourth)).map fun lastState =>
    (lastState.lastAct, lastState.reserve, lastState.stepsLeft)
  return (ms, how.read z, z.1.reserve, z.1.stepsLeft, result)

theorem casesAtTurn :
    twice (plain false) 11 5 = some ([Retest.right.val, both.val], both.val, 9, 4, some (.protect,5,0)) ∧
    twice history 11 5 = some ([Retest.right.val, Retest.right.val], Retest.right.val, 4, 4, none) ∧
    twice history 16 5 = some ([Retest.right.val, Retest.right.val], Retest.right.val, 9, 4, some (.protect,5,0)) ∧
    twice (plain true) 18 7 = some ([Retest.right.val, Retest.right.val], Retest.right.val, 9, 4, some (.protect,5,0)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms repaired
#print axioms remembered
#print axioms casesAtTurn

end ClosedHandoff
