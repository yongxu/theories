import WhenKnown
import BornTogether

/-! A separate, specified clock input x = 0 or 1 reserves x of two
slots. It says nothing about the partner. Each record is from the actual
contact history of the four sites. Delivery to the meter is an extra resource. -/
set_option autoImplicit false
namespace InTime
open Composite JointDecision.Attempts LateRead
open JointDecision.Raw (Trace localTrace early lateChange)
open JointDecision.Raw.Four (J split fromA first last fork)
noncomputable section

def receipt (site : J) (v : Division.Values J) (x : ℤ) :=
  localTrace split fromA first last site v x

def readBoth (b c : Trace) := meter (decide (lateChange c - early b = 1))

theorem reads (v : Division.Values J) (x : ℤ) :
    readBoth (receipt first v x) (receipt last v x) = meter (decide (x = 1)) := by
  rw [readBoth, receipt, receipt, fork.together]

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {Y : Type} [Fintype Y]

/-- Both histories use the same source of three equiprobable partners.
The background of the clock may vary. The rule needs no knowledge of it. -/
theorem withBoth (fr : d.Free) (k : ℝ) :
    ∃ f g, ∀ v w, mixed d
      (readBoth (receipt first v 1) (receipt last v 1))
      (readBoth (receipt first w 0) (receipt last w 0)) k f g = informed k := by
  obtain ⟨f, g, eq⟩ := earlyExact fr k
  refine ⟨f, g, fun v w => ?_⟩
  rw [reads, reads]
  exact eq

/-- With either single record, every background in the short case admits
a background in the long case giving the same reading. For this pair even
allowing different actions after measurement leaves the late upper bound.
This does not impose a probability distribution on backgrounds. -/
theorem withOne (fr : d.Free) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1)
    (site : J) (which : site = first ∨ site = last) (v : Division.Values J) :
    ∃ w, ∀ (choose : Trace → Fixed Y) (f g : Y → Plan G),
      mixed d (choose (receipt site v 1)) (choose (receipt site w 0)) k f g ≤ optimum k := by
  have same : ∃ w, receipt site v 1 = receipt site w 0 := by
    rcases which with rfl | rfl
    · exact ⟨v, fork.firstSame v 1⟩
    · exact ⟨_, fork.lastSame v 1⟩
  obtain ⟨w, e⟩ := same
  refine ⟨w, fun choose f g => ?_⟩
  rw [e]
  exact lateUpper fr _ lo hi f g

/-- Waiting an extra slot in both cases leaves zero or one attempt.
Zero attempts cannot already have removed A. -/
theorem waiting (fr : d.Free) (A B : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1)
    (f g : Y → Plan G) :
    (score d A k 0 f + score d B k 1 g) / 2 < optimum k := by
  have empty (o : Y) : wins d 0 (f o) = ∅ := Finset.card_eq_zero.mp
    (Nat.eq_zero_of_le_zero (capacity fr 0 _))
  have z : score d A k 0 f = 0 := by simp [score, empty]
  have h := knownUpper fr B lo hi true g
  norm_num [slots] at h
  rw [z]
  unfold optimum
  have pos : 0 ≤ Real.sqrt 5 * k := by positivity
  linarith

/-- A counterexample to treating the late site as uninformative. A known
initial reading at the source suffices to calibrate just this site. -/
def calibrated (n : ℤ) (t : Trace) := meter (decide (lateChange t - n = 1))

theorem knownBackground (n : ℤ) (v : Division.Values J) (known : v fromA = n) (x : ℤ) :
    calibrated n (receipt last v x) = meter (decide (x = 1)) := by
  rw [calibrated, receipt, fork.later, known, add_sub_cancel_left]

/-- Waiting can have a cost even when the number of attempts is unchanged. -/
theorem waitThreshold (now later : ℝ) :
    optimum now < informed later ↔ 2 * Real.sqrt 5 * now < 5 * later := by
  unfold optimum informed
  constructor <;> intro h <;> linarith

/-- With deadlines 5 and 6, three slots for the vote and one for a read,
the informed bound uses one and two attempts respectively. Skipping the
read lets the same agent cover two and three histories with no message. -/
theorem skipRead (fr : d.Free) (A B : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1)
    (f g : Y → Plan G) :
    ∃ short long : Plan G,
      let blindMean : ℝ := ((wins d (5-3) short).card + (wins d (6-3) long).card : ℝ) / 6
      blindMean = 5/6 ∧ mixed d A B k f g ≤ blindMean ∧
        (k < 1 → mixed d A B k f g < blindMean) := by
  obtain ⟨short, s⟩ := implement fr (5-3) (targets false 0) (by rw [fits]; decide)
  obtain ⟨long, l⟩ := implement fr (6-3) Finset.univ (by norm_num)
  have b := earlyUpper fr A B lo hi f g
  unfold informed at b
  refine ⟨short, long, ?_⟩
  have mean : ((wins d (5-3) short).card + (wins d (6-3) long).card : ℝ) / 6 = 5/6 := by
    rw [s, l, fits]
    norm_num [slots]
  exact ⟨mean, b.trans (by rw [mean]; linarith),
    fun h => lt_of_le_of_lt b (by rw [mean]; linarith)⟩

end
end InTime
