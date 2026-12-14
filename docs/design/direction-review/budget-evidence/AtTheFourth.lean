import AtTheReceiver
import BeforeSetting

/-! No archive of either local increment. Give only the final receiver
the setting control. Its own fresh offset may hide the budget again. -/
set_option autoImplicit false
namespace InTime.Receiver
open Composite LateRead JointDecision.Attempts JointDecision.Raw.Four JointDecision.Field.Four
noncomputable section

open InTime.AtTheReceiver (reading received atTen message)

/-- The possible offsets U are the same for both budgets and unrelated
to the encounter partner. The offset itself is not reported. -/
def readingsAtD (forward : Bool) (U : Set ℤ) (x : ℤ) : Set ℤ :=
  {s | ∃ y ∈ U, ∃ w, reading forward x y w = s}

theorem distinguishes (forward : Bool) {U : Set ℤ} (hu : U.Nonempty) :
    separated (readingsAtD forward U 1) (readingsAtD forward U 0) ↔
      forward = true ∧ ∀ y ∈ U, y + 1 ∉ U := by
  constructor
  · intro sep
    cases forward
    · obtain ⟨y, hy⟩ := hu
      apply False.elim
      apply sep y
      · exact ⟨y, hy, 0, by simp [received]⟩
      · exact ⟨y, hy, 0, by simp [received]⟩
    · refine ⟨rfl, fun y hy h => sep y ⟨y + 1, h, 0, ?_⟩ ⟨y, hy, 0, ?_⟩⟩ <;>
        simp [received]
  · rintro ⟨rfl, apart⟩ s ⟨y, hy, w, rfl⟩ ⟨z, hz, u, same⟩
    simp only [received, if_true, sub_zero] at same
    exact apart z hz (by rw [same, sub_add_cancel]; exact hy)

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G}

private theorem seen (forward : Bool) {U : Set ℤ} (hu : U.Nonempty) (x : ℤ) :
    (readingsAtD forward U x).Nonempty := by
  obtain ⟨y, hy⟩ := hu
  exact ⟨_, y, hy, 0, rfl⟩

open Classical in
/-- Same number of contacts, votes and readout ticks in both routes.
Only the middle direction and the allowed offsets enter the criterion. -/
theorem valueAtD (fr : d.Free) (forward : Bool) {U : Set ℤ} (hu : U.Nonempty)
    {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) :
    IsGreatest {r | feasible d (readingsAtD forward U 1) (readingsAtD forward U 0) k r}
      (if forward = true ∧ ∀ y ∈ U, y + 1 ∉ U then informed k else optimum k) := by
  simpa only [distinguishes forward hu] using
    signalValue fr _ _ (seen forward hu 1) (seen forward hu 0) lo hi

open Classical in
theorem secureAtD (fr : d.Free) (forward : Bool) {U : Set ℤ} (hu : U.Nonempty) :
    IsGreatest {r | secure d (readingsAtD forward U 1) (readingsAtD forward U 0) 1 r}
      (if forward = true ∧ ∀ y ∈ U, y + 1 ∉ U then 5/6 else 23/30) := by
  simpa only [distinguishes forward hu] using
    secureValue fr _ _ (seen forward hu 1) (seen forward hu 0)

/-- Two different experiments on the same receiver. A budget signal
can improve the uniform mean precisely when the corresponding hit/miss
signal can support a one-attempt reversal, provided k is positive. -/
theorem twoUses (fr : d.Free) {p q : Past} (ne : p ≠ q)
    (forward : Bool) {U : Set ℤ} (hu : U.Nonempty) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) :
    (∃ r, feasible d (readingsAtD forward U 1) (readingsAtD forward U 0) k r ∧ optimum k < r) ↔
      0 < k ∧ canReturn d powers (message d p q forward (fun y => y ∈ U)) (fun _ => 1) := by
  rw [gainFromSignal fr _ _ (seen forward hu 1) (seen forward hu 0) lo hi, distinguishes forward hu]
  exact and_congr_right fun _ => (atTen fr ne forward (allow := fun y => y ∈ U) hu).symm

/-- Two contacts around the input, one to D, three voting slots and
one read. An input changes the deadline, not the price of a contact. -/
def remaining (forward : Bool) (due : Nat) :=
  due - (pre.length + (if forward then postPlan else otherPlan).length + 1 + 3 + 1)

variable {Y : Type} [Fintype Y]

theorem chargeContacts (fr : d.Free) (forward : Bool) (A B : Fixed Y) (k : ℝ)
    (f g : Y → Plan G) :
    let rate := fun short long =>
      (score d A k (remaining forward short) f + score d B k (remaining forward long) g) / 2
    rate 8 9 = mixed d A B k f g ∧ rate 5 6 = 0 := by
  have noAttempts (M : Fixed Y) (p : Y → Plan G) : score d M k 0 p = 0 := by
    have empty (o : Y) : wins d 0 (p o) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (capacity fr 0 _))
    simp [score, empty]
  intro rate
  constructor
  · cases forward <;> rfl
  · change (score d A k (remaining forward 5) f + score d B k (remaining forward 6) g) / 2 = 0
    rw [show remaining forward 5 = 0 by cases forward <;> rfl,
        show remaining forward 6 = 0 by cases forward <;> rfl, noAttempts, noAttempts]
    norm_num

end
end InTime.Receiver
