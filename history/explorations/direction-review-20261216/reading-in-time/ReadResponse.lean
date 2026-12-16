import LastRecipient

/-! Recover the prior contact gain from either successor's local vector alone,
without knowing direction, contact count, or initial values. -/
set_option autoImplicit false

namespace InTime.WhoActs
open Division

private def nextVal (g : ℤ) : ℤ := g * (g - 1)^2

private theorem nextVal_lt {a b : ℤ} (ha : 4 ≤ a) (hab : a < b) :
    nextVal a < nextVal b := by
  dsimp [nextVal]
  rw [sq, sq]
  have hsq : (a - 1) * (a - 1) ≤ (b - 1) * (b - 1) :=
    mul_self_le_mul_self (show (0 : ℤ) ≤ a - 1 by omega) (show a - 1 ≤ b - 1 by omega)
  have h1 : (1 : ℤ) ≤ (b - 1) * (b - 1) := by
    simpa using mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 1) (show (1 : ℤ) ≤ b - 1 by omega)
  have h2 : a * ((a - 1) * (a - 1)) ≤ a * ((b - 1) * (b - 1)) :=
    mul_le_mul_of_nonneg_left hsq (show (0 : ℤ) ≤ a by omega)
  have h3 : ((b - 1) * (b - 1)) * (a + 1) ≤ ((b - 1) * (b - 1)) * b :=
    mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega) (show (0 : ℤ) ≤ (b - 1) * (b - 1) by omega)
  have h4 : ((b - 1) * (b - 1)) * (a + 1) = a * ((b - 1) * (b - 1)) + (b - 1) * (b - 1) := by
    ring
  have h5 : ((b - 1) * (b - 1)) * b = b * ((b - 1) * (b - 1)) := by
    ring
  omega

-- Search an interval containing the previous gain. Its width bounds
-- the recursion. Exact integer arithmetic is part of the model.
private def locate (q lo hi : ℤ) : ℕ → ℤ
  | 0 => lo
  | n+1 =>
    if hi ≤ lo then lo else
    let mid := (lo + hi) / 2
    if q ≤ nextVal mid then locate q lo mid n else locate q (mid+1) hi n

private theorem locate_ok {g : ℤ} (n : ℕ) {lo hi : ℤ}
    (low : 4 ≤ lo) (a : lo ≤ g) (b : g ≤ hi) (width : hi - lo ≤ n) :
    locate (nextVal g) lo hi n = g := by
  induction n generalizing lo hi with
  | zero => rw [locate]; omega
  | succ n ih =>
    rw [locate]
    split
    · omega
    · dsimp only
      split
      next h =>
        have bound : g ≤ (lo + hi) / 2 := by
          by_contra! bad
          exact (nextVal_lt (by omega) bad).not_ge h
        exact ih low a bound (by omega)
      next h =>
        have bound : (lo + hi) / 2 < g := by
          by_contra! bad
          rcases eq_or_lt_of_le bad with eq | lt
          · exact h (by rw [← eq])
          · exact h (nextVal_lt (by omega) lt).le
        exact ih (by omega) (by omega) b (by omega)

def priorGain (q : ℤ) := locate q 4 q q.toNat

theorem priorGain_ok {g : ℤ} (big : 4 ≤ g) : priorGain (g * (g - 1)^2) = g := by
  have h : g < nextVal g := growsAt big
  exact locate_ok (nextVal g).toNat (by decide : (4 : ℤ) ≤ 4) big h.le (by unfold nextVal; omega)

theorem fromSize {window : ℕ → Prop} {g : ℤ} (big : 4 ≤ g) : recovers window g id priorGain :=
  fun n _ => priorGain_ok (levelLarge big n)

/-- Optional local diagnostic. Feed the site's current number, even if
zero, through two operations on a scratch packet. This is not a legal
self edge of the exchange graph. Access to both operations is extra. -/
def response {K : Type} [Fintype K] (r : K → ℤ) (z : ℤ) :=
  -(cycle r r ⟨z, fun _ => 0, 0⟩).y

theorem response_eq {K : Type} [Fintype K] (r : K → ℤ) (z : ℤ) :
    response r z = z * localSize r := by
  simp [response, pulse, localSize]

def fromResponse {X : Type*} (a b : X) (y z : ℤ) : Option X :=
  if z = 0 then none else reassign priorGain a b (y / z, z)

/-- No division by zero. Whenever the diagnostic vanishes because the
input vanished, silence was required by the size-based rule anyway. -/
theorem sameDecision {K : Type} [Fintype K] {X : Type*} (a b : X) (r : K → ℤ) (z : ℤ) :
    fromResponse a b (response r z) z = reassign priorGain a b (localSize r, z) := by
  by_cases h : z = 0
  · simp [h, fromResponse, reassign]
  · rw [fromResponse, if_neg h, response_eq, Int.mul_ediv_cancel_left _ h]

end InTime.WhoActs
