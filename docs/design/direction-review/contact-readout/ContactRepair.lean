import BitLimit
import ContactEcho

/-! The old witness's sample selects a phase before any loss. The new
reader chooses the measurement from two receipts. The score tests the
actual final action and stock, not agreement with a stored label. -/
namespace ContactRepair

open ContactEcho AfterLoss RepairVisit
noncomputable section

def mark (x : Signals) : Phase :=
  if x 0 then ⟨1, 0, by norm_num⟩
  else if x 2 then ⟨-3/5, 4/5, by norm_num⟩
  else ⟨-3/5, -4/5, by norm_num⟩

def axis : List Nat → Phase
  | [0,2] => ⟨4/5, -3/5, by norm_num⟩
  | [0,3] => ⟨4/5, 3/5, by norm_num⟩
  | _ => ⟨0, 1, by norm_num⟩

def written (p : Pair) (h : Bool) := mark (AfterLoss.first p h).probeRisk.channels

theorem beforeLoss (p : Pair) (h : Bool) :
    written p h = mark (alone (cause p h)) := rfl

def readout (k : ℝ) (p : Pair) (h : Bool) :=
  probability k (axis (candidates p 10 4)) (written p h)

def success (k : ℝ) (p : Pair) (h : Bool) :=
  let y := readout k p h
  (if win p h true then y else 0) + (if win p h false then 1 - y else 0)

theorem byBranch (k : ℝ) (p : Pair) (h : Bool) :
    success k p h = if h then 1 - readout k p h else readout k p h := by
  have e := win_eq p h
  cases h <;> simp_all [success]

/-- All six entries use the same first-contact entropies. -/
theorem sameTotals (p : Pair) (h : Bool) :
    let v := written p h
    QuantumOperatorLayer.partialTraceB_density (ContactEcho.first v) = bath ∧
    QuantumOperatorLayer.partialTraceA_density (ContactEcho.first v) = bath ∧
    CausalFlowPhysics.quantumMutualInfo (ContactEcho.first v) = Real.log 2 ∧
    production v = Real.log 2 := accounting _

def slope : Pair → Bool → ℝ
  | .zeroTwo, true | .zeroThree, true => 12/25
  | _, _ => 2/5

theorem rate (k : ℝ) (p : Pair) (h : Bool) :
    success k p h = 1/2 + k * slope p h := by
  rw [byBranch, readout, law, (question p 10 4).1, beforeLoss]
  cases p <;> cases h <;>
    norm_num [cause, Pair.left, Pair.right, axis, mark, alone, slope] <;> ring

theorem range (k : ℝ) (hk : 0 ≤ k) (top : k ≤ 1) (p : Pair) (h : Bool) :
    0 ≤ readout k p h ∧ readout k p h ≤ 1 := by
  have eq := (byBranch k p h).symm.trans (rate k p h)
  cases p <;> cases h <;> simp only [slope, Bool.false_eq_true, if_false, if_true] at eq <;>
    constructor <;> linarith

theorem average (k : ℝ) : meanSix (success k) = 1/2 + 32*k/75 := by
  simp only [meanSix, rate, slope]
  ring

theorem threshold (k : ℝ) :
    (∀ (w : Nat → Bool) (r : Pair → Bool → Bool),
      meanSix (score w r) < meanSix (success k)) ↔ 25/32 < k := by
  rw [average]
  constructor
  · intro better
    have h := better (fun i => i == 0) (fun _ y => y)
    rw [attained] at h
    linarith
  · intro hk w r
    linarith [oneBit w r]

end
#print axioms beforeLoss
#print axioms byBranch
#print axioms sameTotals
#print axioms rate
#print axioms range
#print axioms average
#print axioms threshold
end ContactRepair
