import RoomToCorrect
import Dao.Core.FiniteLog

/-!
Can the recipient get the missing guarantee from past readings? Even free
calibration with known inputs can fail to justify a selective repair. The
actual contact law supplies the split needed by Dao.Core.FiniteLog.
-/
namespace ReadCalibration
open ContactEcho RoomToCorrect EncounterEntry Dao.Core.FiniteLog
noncomputable section

/-- A labelled test of the same apparatus. Choose any input phase and any
equatorial binary projection. The receipt has no flag for bath replacement. -/
structure Check where
  input : Phase
  axis : Phase
  seen : Bool

def chance (k : ℝ) (c : Check) :=
  let q := probability k c.axis c.input
  if c.seen then q else 1 - q

/-- Independent retention from use to use at the same fixed k. For adaptive
controls this is the likelihood along the given branch. -/
def likelihood (k : ℝ) (xs : List Check) := (xs.map (chance k)).prod

/-- With any nonzero replacement probability both answers have positive
likelihood, even on a calibration input specially chosen by the observer. -/
theorem positive {k : ℝ} (lo : 0 ≤ k) (lt : k < 1) (c : Check) : 0 < chance k c := by
  rcases c with ⟨s, a, m⟩
  have low : -1 ≤ a.x*s.x + a.y*s.y := by
    nlinarith [a.circle, s.circle, sq_nonneg (a.x+s.x), sq_nonneg (a.y+s.y)]
  have high : a.x*s.x + a.y*s.y ≤ 1 := by
    nlinarith [a.circle, s.circle, sq_nonneg (a.x-s.x), sq_nonneg (a.y-s.y)]
  have l := mul_le_mul_of_nonneg_left low lo
  have u := mul_le_mul_of_nonneg_left high lo
  cases m <;> simp only [chance, law, Bool.false_eq_true, if_true, if_false] <;> linarith

theorem anyFile {k : ℝ} (lo : 0 ≤ k) (lt : k < 1) (xs : List Check) :
    0 < likelihood k xs := by
  induction xs with
  | nil => simp [likelihood]
  | cons c xs ih =>
    simp only [likelihood, List.map_cons, List.prod_cons]
    exact mul_pos (positive lo lt c) ih

/-- An observation can disprove perfect retention. The converse fails. -/
theorem falsify (v : Phase) : chance 1 ⟨v,v,false⟩ = 0 := by
  simp [chance, law, v.circle]

/-- Is there *any* positive-probability opportunity to restore the original
actions while keeping admission open for every possible next visit? The
instrument in use is the alternative projection testing the first candidate. -/
def opportunity (t : Submission) (k : ℝ) :=
  ∃ a, Safe (binary (shifted k)) t a ∧
    ∃ p h m, 0 < binary (shifted k) p h m ∧ Restores p h (a p m)

theorem opportunityIff (t : Submission) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) :
    opportunity t k ↔ k = 1 := by
  constructor
  · rintro ⟨a, ok, p, h, m, pos, exactNow⟩
    by_contra ne
    have rival : 0 < binary (shifted k) p (!h) m :=
      positive lo (lt_of_le_of_ne hi ne) ⟨ContactRepair.written p (!h), testLeft p, m⟩
    exact shared (ok p h m pos) (ok p (!h) m rival) (ops := []) rfl exactNow
  · intro eq
    subst k
    let p := AfterLoss.Pair.zeroTwo
    have pos : 0 < binary (shifted 1) p true false := by
      rw [binary, shifted, law, (accessible p true).2,
        ContactRepair.beforeLoss, ContactRepair.beforeLoss]
      norm_num [p, AfterLoss.cause, AfterLoss.Pair.left, AfterLoss.Pair.right,
        ContactRepair.mark, AfterLoss.alone]
    have ok := response (binary (shifted 1)) t
    refine ⟨_, ok.1, p, true, false, pos, (ok.2 p true false pos).mpr ?_⟩
    intro e
    change 0 < binary (shifted 1) p false false at e
    rw [binary, shifted, ← (accessible p true).2] at e
    exact (not_lt_of_ge (falsify (testLeft p)).le) e

abbrev Run := ℝ × List Check
def paper (n : Nat) (r : Run) := r.2.take n
def possible (k : ℝ) (r : Run) :=
  (r.1 = 1 ∨ r.1 = k) ∧ 0 < likelihood r.1 r.2

/-- Even if only two rates are allowed, the exact same labelled tests
and outcomes may require different answers about a future repair. -/
theorem indistinguishable {k : ℝ} (lo : 0 ≤ k) (lt : k < 1)
    (xs : List Check) (good : 0 < likelihood 1 xs) (t : Submission) :
    PrefixSplit paper (possible k) (fun r => opportunity t r.1) xs.length := by
  refine ⟨(1,xs), (k,xs), ⟨Or.inl rfl,good⟩, ⟨Or.inr rfl,anyFile lo lt xs⟩,
    rfl, (opportunityIff t zero_le_one le_rfl).mpr rfl, ?_⟩
  exact fun yes => lt.ne ((opportunityIff t lo lt.le).mp yes)

/-- A sound permission based only on the file never grants the option,
even on the perfectly retained run, as long as k is also admitted. -/
theorem noClearance {k : ℝ} (lo : 0 ≤ k) (lt : k < 1) (t : Submission)
    (xs : List Check) (permit : List Check → Bool)
    (ok : SoundAlarm paper (possible k) (fun r => ¬ opportunity t r.1) xs.length permit) :
    permit xs = false := by
  have bad : ¬ opportunity t k := fun h => lt.ne ((opportunityIff t lo lt.le).mp h)
  have other : possible k (k,xs) := ⟨Or.inr rfl, anyFile lo lt xs⟩
  have eq : paper xs.length (k,xs) = paper xs.length (1,xs) := rfl
  simpa [paper] using soundAlarmPassesMate other bad eq permit ok

end
#print axioms positive
#print axioms anyFile
#print axioms falsify
#print axioms opportunityIff
#print axioms indistinguishable
#print axioms noClearance
end ReadCalibration
