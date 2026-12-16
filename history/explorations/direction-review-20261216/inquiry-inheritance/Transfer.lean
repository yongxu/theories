import Samples

/-!
# A receiver can choose a new question after reading the estimates

The empirical vector can leave the physical disk, so its affine evaluations
are scores, not necessarily probability laws. Only the true vector is used
for actual expected rewards. A single pointwise bound holds for any choice
of measurement and menu, even if chosen after reading the message.
-/
namespace Transfer
open ContactEcho LateRead Dao.Analysis.Probability EchoPrediction
noncomputable section

variable {Y A : Type} [Fintype Y]

/-- The old support bound for positive effects extends off the unit circle.
The expression on the right vanishes even for a null effect. -/
theorem control (E : Effect) (pos : QuantumOperatorLayer.IsPosSemidef E) (u v : ℝ) :
    |x E*u + y E*v| ≤ a E * Real.sqrt (u^2+v^2) := by
  let d := Real.sqrt (u^2+v^2)
  have ds : d^2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  have dn : 0 ≤ d := Real.sqrt_nonneg _
  by_cases h : d = 0
  · rw [h] at ds
    have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    simp [hu,hv]
  · let p : Phase := ⟨u/d,v/d,by field_simp; nlinarith⟩
    have eq : x E*u + y E*v = dot E p*d := by
      change _ = (x E*(u/d)+y E*(v/d))*d
      field_simp
    rw [eq,abs_mul,abs_of_nonneg dn]
    exact mul_le_mul_of_nonneg_right (support E pos p) dn

def weights (M : Fixed Y) (u v : ℝ) (i : Y) :=
  a (M.E i) + x (M.E i)*u + y (M.E i)*v

theorem totalError (M : Fixed Y) (X Y₀ u v : ℝ) :
    (∑ i, |weights M X Y₀ i - weights M u v i|) ≤ Real.sqrt (Samples.sqError X Y₀ u v) := by
  have h (i : Y) : |weights M X Y₀ i - weights M u v i| ≤
      a (M.E i)*Real.sqrt (Samples.sqError X Y₀ u v) := by
    rw [abs_sub_comm,show weights M u v i - weights M X Y₀ i =
      x (M.E i)*(u-X) + y (M.E i)*(v-Y₀) by unfold weights; ring]
    exact control _ (M.psd i) _ _
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.sum_mul,show ∑ i, a (M.E i) = 1 from totalMass M _, one_mul] at sum
  exact sum

def score (w : Y → ℝ) (utility : A → Y → ℝ) (b : A) :=
  ∑ i, w i * utility b i

def unitRange (utility : A → Y → ℝ) :=
  ∀ b i, 0 ≤ utility b i ∧ utility b i ≤ 1

theorem decision (p q : Y → ℝ) (utility : A → Y → ℝ) (unit : unitRange utility)
    (b c : A) (choose : score q utility b ≤ score q utility c) :
    max 0 (score p utility b - score p utility c) ≤ ∑ i, |p i - q i| := by
  apply max_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h (i : Y) : (p i - q i)*(utility b i - utility c i) ≤ |p i - q i| := by
    have h' : |utility b i - utility c i| ≤ 1 := abs_le.mpr (by
      obtain ⟨l,r⟩ := unit b i
      obtain ⟨l',r'⟩ := unit c i
      constructor <;> linarith)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h'
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib] at sum
  unfold score at *
  linarith only [sum,choose]

/-- A receiver needs no access to the true coordinates to select an action.
The finite maximizer can be replaced by any tie-breaking convention. -/
theorem available [Fintype A] [Nonempty A] (M : Fixed Y) (utility : A → Y → ℝ)
    (u v : ℝ) : ∃ c, ∀ b, score (weights M u v) utility b ≤ score (weights M u v) utility c := by
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ
    (score (weights M u v) utility) Finset.univ_nonempty
  exact ⟨c,fun b => hc b (Finset.mem_univ _)⟩

variable {I R : Type} [Fintype I] [Fintype R]
  (μ : FinDist I) (prep : I → Phase) (K : FinKernel I R) (s : Retention) (r : R)

def loss (M : Fixed Y) (utility : A → Y → ℝ) (b c : A) :=
  (max 0 (score (predict μ prep K s M r).w utility b -
          score (predict μ prep K s M r).w utility c)) ^ 2

theorem regret (M : Fixed Y) (utility : A → Y → ℝ) (unit : unitRange utility)
    (b c : A) (u v : ℝ)
    (choose : score (weights M u v) utility b ≤ score (weights M u v) utility c) :
    loss μ prep K s r M utility b c ≤
      Samples.sqError (mean μ prep K s Phase.x r) (mean μ prep K s Phase.y r) u v := by
  have h := decision (predict μ prep K s M r).w _ utility unit b c choose
  have eq : (predict μ prep K s M r).w =
      weights M (mean μ prep K s Phase.x r) (mean μ prep K s Phase.y r) := by
    funext i
    exact linear μ prep K s M r i
  refine (pow_le_pow_left₀ (le_max_left 0 _) (h.trans ?_) 2).trans
    (le_of_eq (Real.sq_sqrt (by unfold Samples.sqError; positivity)))
  rw [eq]
  exact totalError _ _ _ _ _

/-- The question, utilities and even the comparator may depend on the
message, whereas the test outcome still comes from a fresh preparation
under the old conditional law. No union bound over possible questions.
The loss is the squared positive shortfall in *expected* reward. -/
theorem afterReading (M : ℝ → ℝ → Fixed Y) (utility : ℝ → ℝ → A → Y → ℝ)
    (unit : ∀ u v, unitRange (utility u v)) (alt pick : ℝ → ℝ → A)
    (choose : ∀ u v b, score (weights (M u v) u v) (utility u v) b ≤
      score (weights (M u v) u v) (utility u v) (pick u v))
    {n : ℕ} (hn : 0 < n) :
    Samples.estimate (predict μ prep K s Ternary.meter r) n
      (fun u v => loss μ prep K s r (M u v) (utility u v) (alt u v) (pick u v)) ≤
        (625/144)/(n:ℝ) := by
  have h := Samples.compare (predict μ prep K s Ternary.meter r) n
    (fun u v => loss μ prep K s r (M u v) (utility u v) (alt u v) (pick u v))
    (Samples.sqError (mean μ prep K s Phase.x r) (mean μ prep K s Phase.y r)) 1
    (fun u v => by rw [one_mul]; exact regret μ prep K s r _ _ (unit u v) _ _ _ _ (choose u v _))
  rw [one_mul] at h
  exact h.trans (Samples.predictBound μ prep K s r hn)

/-- Conservative price of a fixed-size sample. This is a bound on squared
decision loss plus a stipulated fee, not an optimal Bayes risk. -/
def charge (fee : ℝ) (n : ℕ) := (625/144)/(n:ℝ) + fee*n

private theorem compareCharge (fee : ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    charge fee n ≤ charge fee m ↔
    ((m:ℝ)-n) * (fee*n*m-625/144) ≥ 0 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have eq : ((m:ℝ)-n) * (fee*n*m-625/144) =
      ((n:ℝ)*m) * (charge fee m - charge fee n) := by
    unfold charge
    field_simp
    ring
  rw [eq, ge_iff_le, mul_nonneg_iff_of_pos_left (mul_pos hn' hm'), sub_nonneg]

/-- No need to know the phase or future tests to minimize this certificate.
An already available action with certified squared loss L can instead be
retained at cost zero whenever L is lower. -/
theorem sampleNumber (fee : ℝ) (hf : 0 ≤ fee) {n : ℕ} (hn : 0 < n) :
    (∀ m : ℕ, 0 < m → charge fee n ≤ charge fee m) ↔
      fee*n*((n:ℝ)-1) ≤ 625/144 ∧ 625/144 ≤ fee*n*((n:ℝ)+1) := by
  constructor
  · intro best
    constructor
    · by_cases one : n = 1
      · subst n
        norm_num
      have sm : 0 < n-1 := by omega
      have h := (compareCharge fee hn sm).mp (best _ sm)
      rw [Nat.cast_sub hn, Nat.cast_one, sub_right_comm, sub_self] at h
      linarith
    · have h := (compareCharge fee hn (Nat.succ_pos n)).mp (best _ (Nat.succ_pos n))
      rw [Nat.cast_succ, add_sub_cancel_left] at h
      linarith
  · rintro ⟨lo,hi⟩ m hm
    rw [compareCharge fee hn hm]
    rcases lt_trichotomy m n with lt|eq|gt
    · have lt' : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      have top := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ n-1 by linarith)
        (show 0 ≤ fee*n by positivity)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · subst m
      simp
    · have gt' : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
      have bot := mul_le_mul_of_nonneg_left gt' (show 0 ≤ fee*n by positivity)
      exact mul_nonneg (by linarith) (by linarith)

end
#print axioms control
#print axioms totalError
#print axioms decision
#print axioms available
#print axioms regret
#print axioms afterReading
#print axioms sampleNumber
end Transfer
