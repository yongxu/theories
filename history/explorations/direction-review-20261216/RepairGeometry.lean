import RepairCalibration
import LineAndPlane
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# The square lattice in fibre coordinates

An ordinary lattice site (a,b) has coordinates (k,i) = (b,a+2b).
Reindexing loses no sites. The two given calibration experiments forget k.
The evolution result applies to arbitrary real initial fields.
-/

namespace RepairGeometry

open FibreRepair LineAndPlane

def planeShift : Shift ℤ where
  up k := k + 1
  down k := k - 1
  up_down k := by omega
  down_up k := by omega

noncomputable section

def cut (z : ℝ) (v : Plane) : FibreRepair.Field ℤ :=
  fun k i => decide (z ≤ v (i - 2*k) k)

theorem cutAt (z : ℝ) (v : Plane) (a b : ℤ) :
    cut z v b (index a b) = decide (z ≤ v a b) := by
  simp [cut, index]

/-- North and south change k by one. East and west preserve k. -/
theorem oneStep (z : ℝ) (v : Plane) :
    cut z (update v) = step planeShift (cut z v) := by
  funext k i
  rw [Bool.eq_iff_iff]
  simp only [cut, update, step, planeShift, decide_eq_true_eq, FieldThreshold.above]
  simp only [show i - 2 - 2*(k-1) = i - 2*k by omega,
      show i - 1 - 2*k = i - 2*k - 1 by omega,
      show i + 1 - 2*k = i - 2*k + 1 by omega,
      show i + 2 - 2*(k+1) = i - 2*k by omega]

theorem evolution (z : ℝ) (v : Plane) (t : ℕ) :
    cut z (runPlane v t) = run planeShift (cut z v) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runPlane, oneStep, ih, run]

theorem atSite (z : ℝ) (v : Plane) (t : ℕ) (a b : ℤ) :
    run planeShift (cut z v) t b (index a b) = true ↔ z ≤ runPlane v t a b := by
  rw [← evolution, cutAt, decide_eq_true_eq]

/-- Any Boolean preparation, including one that varies along a fibre, is
realized by the same 0/1 embedding and threshold 1. -/
def embed (f : FibreRepair.Field ℤ) : Plane :=
  fun a b => if f b (index a b) then 1 else 0

theorem realize (f : FibreRepair.Field ℤ) : cut 1 (embed f) = f := by
  funext k i
  simp only [cut, embed, index, sub_add_cancel]
  cases f k i <;> norm_num

theorem realizeRun (f : FibreRepair.Field ℤ) (t : ℕ) :
    cut 1 (runPlane (embed f) t) = run planeShift f t := by
  rw [evolution, realize]

/-- Under the two original calibration preparations exactly the index i is
identifiable, even if they can be observed for arbitrarily many ticks. -/
theorem calibrationIff (i j k l : ℤ) :
    (∀ t, (seen (-1) (i-2*k) k t ↔ seen (-1) (j-2*l) l t) ∧
          (seen 1 (i-2*k) k t ↔ seen 1 (j-2*l) l t)) ↔ i = j := by
  rw [samePoint]
  simp [index]

/-! Count the rows for an arbitrary unknown permutation. The square
lattice above is just one particular infinite wiring. -/

open RepairCalibration

theorem codesIff (K : Type) [Fintype K] (m : ℕ) :
    (∃ bits : Fin m → K → Bool, Separates bits) ↔ Fintype.card K ≤ 2^m := by
  have count : Fintype.card (Fin m → Bool) = 2^m := by simp
  rw [← count, ← Function.Embedding.nonempty_iff_card_le]
  constructor
  · rintro ⟨bits, sep⟩
    exact ⟨⟨fun k i => bits i k, fun {a b} h => sep a b (congrFun h)⟩⟩
  · rintro ⟨e⟩
    exact ⟨fun i k => e k i, fun _ _ h => e.injective (funext h)⟩

theorem finiteTrials (K : Type) [Fintype K] [DecidableEq K] (m : ℕ) :
    (∃ trials : Fin m → Lamps K, (∀ i, Safe (trials i)) ∧ Adequate trials) ↔
      Fintype.card K ≤ 2^m :=
  capacity.trans (codesIff K m)

theorem adaptiveLimit {K : Type} [Fintype K] [DecidableEq K]
    (p : Shift K → ℕ → Lamps K) (m : ℕ)
    (causal : ∀ s t j, j < m → History p s t j → p s j = p t j)
    (safe : ∀ s j, j < m → Returns s (p s j))
    (works : ∀ s t, History p s t m → ∀ d : K → Dao.Core.RepairEvidence.Damage,
      Restored s (linked d) 0 ↔ Restored t (linked d) 0) :
    Fintype.card K ≤ 2^m :=
  (codesIff K m).mp ⟨_, adaptiveLower p m causal safe works⟩

#print axioms finiteTrials
#print axioms adaptiveLimit
#print axioms cutAt
#print axioms oneStep
#print axioms evolution
#print axioms atSite
#print axioms realize
#print axioms realizeRun
#print axioms calibrationIff

end
end RepairGeometry
