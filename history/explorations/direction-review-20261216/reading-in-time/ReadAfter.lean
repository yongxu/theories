import FirstReceipt

/-! Search for the first nonzero remainder in the local value.
The initial strength is public. There is no clock or row-size query. -/
set_option autoImplicit false
namespace InTime.WhoActs
open Division

def scanValue (g z : ℤ) : ℕ → ℤ
  | 0 => (z+1) % (g-1) - 1
  | k+1 => if g-1 ∣ z then scanValue (g*(g-1)^2) z k else (z+1) % (g-1) - 1

def readAfter (g z : ℤ) := if z = 0 then 0 else scanValue g z z.natAbs

private theorem position {g : ℤ} (big : 4 ≤ g) (k : ℕ) : 4 + (k : ℤ) ≤ level g k := by
  induction k with
  | zero => simpa [level]
  | succ k ih =>
    rw [level]
    have := growsAt (levelLarge big k)
    omega

private theorem notZero {g t : ℤ} (big : 4 ≤ g) (ok : fits g t) : ¬g-1 ∣ t := by
  obtain ⟨a,b,nz⟩ := ok
  intro d
  rcases lt_or_gt_of_ne nz with neg | pos
  · have := Int.le_of_dvd (by omega : 0 < -t) (dvd_neg.mpr d)
    omega
  · have := Int.le_of_dvd pos d
    omega

private theorem early {g z t : ℤ} (big : 4 ≤ g) (ok : fits g t)
    (d : g-1 ∣ z-t) : ¬g-1 ∣ z ∧ (z+1) % (g-1) - 1 = t := by
  constructor
  · intro divides
    have h := dvd_sub divides d
    rw [sub_sub_cancel] at h
    exact notZero big ok h
  · obtain ⟨k, hk⟩ := d
    rw [show z+1 = (t+1) + (g-1)*k by omega, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by have := ok.1; omega) ok.2.1]
    omega

private theorem scanOk {g z t : ℤ} {n fuel : ℕ} (big : 4 ≤ g) (ok : fits g t)
    (m : markAt g z t n) (room : n ≤ fuel) : scanValue g z fuel = t := by
  induction n generalizing g fuel with
  | zero =>
    have h := early (z := z) big ok m.2
    cases fuel <;> simp [scanValue, h.1, h.2]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      rw [scanValue, if_pos (show g-1 ∣ z from m.1 0 (by omega))]
      apply ih (big.trans (growsAt big).le) (moreRoom big ok) _ (by omega : n ≤ k)
      exact ⟨fun i hi => by rw [levelShift]; exact m.1 _ (by omega), by rw [levelShift]; exact m.2⟩

theorem readMark {g z t : ℤ} {n : ℕ} (big : 4 ≤ g) (ok : fits g t)
    (m : markAt g z t n) : readAfter g z = t := by
  have room := position big n
  have nz : z ≠ 0 := by
    intro bad
    have d := m.2
    rw [bad, zero_sub, dvd_neg] at d
    exact notZero (levelLarge big n) ⟨ok.1, by
      have := ok.2.1
      have lift (k) : g ≤ level g k := by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact ih.trans (growsAt (levelLarge big k)).le
      have := lift n
      omega, ok.2.2⟩ d
  rw [readAfter, if_neg nz]
  apply scanOk big ok m
  cases n with
  | zero => omega
  | succ k =>
    have d := m.1 k (by omega)
    have bound := position big k
    rcases lt_or_gt_of_ne nz with neg | pos
    · have := Int.le_of_dvd (by omega : 0 < -z) (dvd_neg.mpr d)
      omega
    · have := Int.le_of_dvd pos d
      omega

theorem readAtEither {I K : Type} [Fintype K] [DecidableEq I]
    {s : Stock I K} {i j : I} (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 4 ≤ gain (s i) (s j)) (v : Values I) (L : Plan I)
    (inside : internalTo i j L) (both : (i,j) ∈ L ∧ (j,i) ∈ L)
    (ok : fits (gain (s i) (s j)) (v i + v j)) :
    Allowed s L ∧
    readAfter (gain (s i) (s j)) (exchange s v L i) = v i + v j ∧
    readAfter (gain (s i) (s j)) (exchange s v L j) = v i + v j := by
  obtain ⟨_, right⟩ := firstIncoming ne opp big v L inside both.1
  obtain ⟨_, left⟩ := firstIncoming ne.symm (s := s) (fun k => (add_comm ..).trans (opp k))
    (by rw [swap]; exact big) v L (fun p hp => (inside p hp).symm) both.2
  rw [swap (s j) (s i), add_comm (v j)] at left
  exact ⟨(along ne opp big v L inside).1, readMark big ok left, readMark big ok right⟩

end InTime.WhoActs
