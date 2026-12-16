import Available

/-! Remove both the transverse condition and the orientation. Keep
only the two balances and access by integer linear combinations.
This isolates what is forced before any branch selection. -/
namespace Division.Return
variable {K : Type} [Fintype K] {x y : Row K}

def pair (x y : Row K) (p q : ℤ) := mix y x q p

def shell (x y : Row K) (p q : ℤ) :=
  size (pair x y p q) + size (pair x y (1-p) (1-q)) = size x + size y

omit [Fintype K] in
theorem pair_sum (x y : Row K) (p q : ℤ) :
    total x y = total (pair x y p q) (pair x y (1-p) (1-q)) := by
  funext k; simp only [total,pair,mix,shift,scale]; ring

theorem expand (g : gain x y = 1) (p q : ℤ) :
    gain (pair x y p q) (pair x y (1-p) (1-q)) =
      (p-q)^2 + p*(p-1)*(size x-1) + q*(q-1)*(size y-1) := by
  simp only [pair,mix,shift_gain,scale_gain]
  rw [swap x (shift _ _ _),swap y (shift _ _ _)]
  simp only [shift_gain,scale_gain,swap y x,g,size]
  ring

theorem gap (p : ℤ) : 0 ≤ p*(p-1) ∧ (p*(p-1) ≠ 0 → 2 ≤ p*(p-1)) := by
  have a : 0 ≤ p*(p-1) := by
    by_cases h : p ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    exact mul_nonneg (by omega) (by omega)
  refine ⟨a,fun nz => ?_⟩
  by_cases h : p ≤ 0
  · have q : p ≤ -1 := by by_contra! e; rw [show p = 0 by omega] at nz; simp at nz
    have t := mul_le_mul_of_nonpos_left (show p-1 ≤ -2 by omega) h
    omega
  have q : 2 ≤ p := by by_contra! e; rw [show p = 1 by omega] at nz; simp at nz
  have t := mul_le_mul_of_nonneg_left (show 1 ≤ p-1 by omega) (by omega : 0 ≤ p)
  omega

theorem discrete (p n : ℤ) (pos : 0 < n) :
    0 ≤ p*(p-1)*(n-1) ∧
      (p*(p-1)*(n-1) ≤ 1 → n = 1 ∨ p = 0 ∨ p = 1) := by
  refine ⟨mul_nonneg (gap p).1 (by omega),fun small => ?_⟩
  by_cases z : p*(p-1) = 0
  · have := mul_eq_zero.mp z; omega
  have b := (gap p).2 z
  by_contra! bad
  have t := mul_le_mul_of_nonneg_left (show 1 ≤ n-1 by omega) (gap p).1
  omega

theorem shell_iff (g : gain x y = 1) (p q : ℤ) :
    shell x y p q ↔ (p-q = 1 ∨ p-q = -1) ∧
      (size x = 1 ∨ p = 0 ∨ p = 1) ∧ (size y = 1 ∨ q = 0 ∨ q = 1) := by
  have d := defect _ _ (pair_sum x y p q)
  rw [expand g,g] at d
  have a := discrete p (size x) (positive (show gain y x ≠ 0 by rw [swap,g]; decide))
  have b := discrete q (size y) (positive (show gain x y ≠ 0 by omega))
  have z := sq_nonneg (p-q)
  unfold shell
  constructor
  · intro h
    have c := a.2 (by omega)
    have e := b.2 (by omega)
    refine ⟨?_,c,e⟩
    have l : p*(p-1)*(size x-1) = 0 := by
      rcases c with c|c|c <;> simp [c]
    have r : q*(q-1)*(size y-1) = 0 := by
      rcases e with e|e|e <;> simp [e]
    have m : (p-q)*(p-q) = 1 := by rw [← pow_two]; omega
    have := Int.mul_eq_one_iff_eq_one_or_neg_one.mp m
    omega
  · rintro ⟨sign,c,e⟩
    have l : p*(p-1)*(size x-1) = 0 := by
      rcases c with c|c|c <;> simp [c]
    have r : q*(q-1)*(size y-1) = 0 := by
      rcases e with e|e|e <;> simp [e]
    have t : (p-q)^2 = 1 := by rcases sign with h|h <;> rw [h] <;> decide
    omega

/-- No late completion even without the two direction requirements:
both outputs would have to be integer multiples of the net response. -/
theorem no_net_only (g : gain x y = 1) (q : ℤ) : ¬shell x y q q := by
  rw [shell_iff g]; omega

theorem no_internal_mix (g : gain x y = 1) (a : size x ≠ 1) (b : size y ≠ 1)
    (p q : ℤ) : shell x y p q ↔ (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by
  rw [shell_iff g]; omega

/-- A surviving integer mixture is invertible with integer coefficients.
Thus the outgoing pair generates precisely the original integer span. -/
theorem recover_pair (g : gain x y = 1) (p q : ℤ) (h : shell x y p q) :
    let u := pair x y p q
    let v := pair x y (1-p) (1-q)
    pair u v ((p-q)*(1-q)) (-(p-q)*q) = x ∧
    pair u v ((p-q)*(p-1)) ((p-q)*p) = y := by
  have s := ((shell_iff g p q).mp h).1
  have d : (p-q)^2 = 1 := by rcases s with t|t <;> rw [t] <;> decide
  constructor
  · funext k; simp only [pair,mix,shift,scale]
    calc
      _ = (p-q)^2 * x k := by ring
      _ = x k := by rw [d,one_mul]
  · funext k; simp only [pair,mix,shift,scale]
    calc
      _ = (p-q)^2 * y k := by ring
      _ = y k := by rw [d,one_mul]

/-- Relate the actual in-flight packet to the weaker classification.
With only the completed packet the two coefficients coincide. -/
theorem packet_shell {u v : Row K} (g : gain x y = 1)
    (h : Exit (total x y) (during x y) u v) :
    ∃ p q, u = pair x y p q ∧ v = pair x y (1-p) (1-q) ∧ shell x y p q := by
  obtain ⟨a,b,e⟩ := h.available
  rw [(trace x y).1] at e
  have l : u = pair x y (b+a) a := by
    rw [e]; funext k; simp only [pair,mix,total,shift,scale]; ring
  have r : v = pair x y (1-(b+a)) (1-a) := by
    have t := h.sum
    rw [l] at t
    have p := t.trans (pair_sum x y (b+a) a)
    funext k
    have w := congrFun p k
    simp [total,shift] at w
    exact w
  refine ⟨_,_,l,r,?_⟩
  have p := h.account
  rw [(trace x y).1,l,r,weight,g] at p
  simpa [shell] using p

end Division.Return
