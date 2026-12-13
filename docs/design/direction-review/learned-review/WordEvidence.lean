import ThreeWords

/-! Learning whether to use the extra distinction from observations.
    Repeated trials redraw the common source and both contacts independently.
    The comparison rule receives no hidden source, retention rate or law. -/
namespace WordEvidence
open Dao.Analysis.Probability Dao.Analysis.ActionValue EchoPrediction ThreeWords LearnedWords
noncomputable section

variable {X : Type} [Fintype X] (p : FinDist X) (gain : X → ℝ)

/-- Expectation of a test applied to accumulated scores of independent draws. -/
def replay : ℕ → ℝ → (ℝ → ℝ) → ℝ
  | 0, bank, test => test bank
  | n+1, bank, test => ∑ x, p.w x * replay n (bank + gain x) test

theorem moment (u v : ℝ) (m : ∑ x, p.w x * gain x = u)
    (sq : ∑ x, p.w x * gain x ^ 2 = v) (n : ℕ) (start c : ℝ) :
    replay p gain n start (fun a => (a-c)^2) =
      (start+n*u-c)^2 + n*(v-u^2) := by
  induction n generalizing start with
  | zero => simp [replay]
  | succ n ih =>
    simp only [replay,ih]
    let z := start + n*u - c
    calc
      _ = ∑ x, (p.w x * (z^2 + n*(v-u^2)) + p.w x * gain x * (2*z) +
            p.w x * gain x ^ 2) :=
        Finset.sum_congr rfl fun _ _ => by unfold z; ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
          ← Finset.sum_mul,p.sumEqOne,m,sq,Nat.cast_succ]
        unfold z
        ring

theorem compare (f g : ℝ → ℝ) (a : ℝ) (bound : ∀ z, a * f z ≤ g z) (n : ℕ) (start : ℝ) :
    a * replay p gain n start f ≤ replay p gain n start g := by
  induction n generalizing start with
  | zero => exact bound _
  | succ n ih =>
    rw [replay,replay,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih _) (p.nonneg x)

def splitWord (n : ℕ) (fee total : ℝ) : Bool := decide ((n:ℝ)*fee < total)

def wrong (n : ℕ) (fee u total : ℝ) : ℝ :=
  if splitWord n fee total = decide (fee < u) then 0 else 1

theorem errorBound (u v fee : ℝ) (m : ∑ x, p.w x * gain x = u)
    (sq : ∑ x, p.w x * gain x ^ 2 = v) {n : ℕ} (hn : 0 < n) :
    n * (u-fee)^2 * replay p gain n 0 (wrong n fee u) ≤ v-u^2 := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have point (z : ℝ) : ((n:ℝ)*(u-fee))^2 * wrong n fee u z ≤ (z-n*u)^2 := by
    unfold wrong splitWord
    split
    · rw [mul_zero]
      exact sq_nonneg _
    · rename_i ne
      rw [mul_one]
      by_cases a : fee < u
      · have b : z ≤ n*fee := le_of_not_gt fun h => ne (by simp [a,h])
        rw [← neg_sq (z - n*u)]
        exact pow_le_pow_left₀ (mul_nonneg pos.le (sub_nonneg.mpr a.le)) (by linarith) _
      · have b : n*fee < z := by
          by_contra h
          exact ne (by simp [a,h])
        rw [← neg_sq ((n:ℝ)*(u-fee))]
        exact pow_le_pow_left₀ (by nlinarith [le_of_not_gt a]) (by linarith) _
  have h := compare p gain _ _ _ point n 0
  rw [moment p gain u v m sq,zero_add,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  apply (mul_le_mul_iff_right₀ pos).mp
  convert h using 1
  ring

abbrev Trial := Seen × Bool

/-- A first record and the actual later result on the vertical axis. -/
def trials (s : Retention) : FinDist Trial where
  w e := (records s).w e.1 * (forecast s true e.1).w e.2
  nonneg e := mul_nonneg (FinDist.nonneg _ _) (FinDist.nonneg _ _)
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,FinDist.sumEqOne,mul_one]

/-- Spell the extra distinction without knowing k. -/
def transmit (adopt : Bool) (r : Seen) : Fin 3 × Option Bool :=
  (group r, if adopt && r.1 then some r.2 else none)

theorem actualWord (s : Retention) (live : 0 < s.k) (r : Seen) :
    transmit true r = (four s).say r := by
  have h : price (forecast s) (true,false) (true,true) true true = 1/2 := by
    norm_num [price,forecastTable]
    ring
  have hm : ¬ (1:ℝ)/2 < (forecast s true (true,false)).w true := by
    norm_num [forecastTable]
    linarith [sq_nonneg s.k]
  have hp : (1:ℝ)/2 < (forecast s true (true,true)).w true := by
    norm_num [forecastTable]
    linarith [sq_pos_of_pos live]
  rcases r with ⟨b,o⟩
  cases b <;> cases o <;> simp [transmit,four,revise,LivingLanguageDynamics.CoLexicalization.splitByTok,
    vote,three,group,h]
  · simpa using le_of_not_gt hm
  · simpa using hp

/-- Versus a fair guess: on the previously pooled records try repeating
    the observed sign. This score uses only the two accessible readings. -/
def extra (e : Trial) : ℝ :=
  if e.1.1 then (if e.1.2 = e.2 then 1/2 else -1/2) else 0

def benefit (s : Retention) :=
  value (stake s false) (stake s true) -
    value (through (speak three) (stake s false)) (through (speak three) (stake s true))

theorem statistics (s : Retention) :
    (∑ e, (trials s).w e * extra e) = benefit s ∧
    (∑ e, (trials s).w e * extra e ^ 2) = 1/8 := by
  unfold benefit
  rw [exactPrice]
  constructor <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,trials,extra,fair,falseWeight,forecastTable] <;>
    ring

theorem priceTest (s : Retention) (fee : ℝ) {n : ℕ} (hn : 0 < n) :
    n * (s.k^2/10 - fee)^2 *
      replay (trials s) extra n 0 (wrong n fee (benefit s)) ≤ 1/8 - (s.k^2/10)^2 := by
  have h := errorBound (trials s) extra _ _ fee (statistics s).1 (statistics s).2 hn
  unfold benefit at *
  rw [exactPrice] at h ⊢
  exact h

/-- A fixed finite training file is compatible with every retention rate. -/
theorem possible (s : Retention) (xs : List Trial) :
    0 < (xs.map (trials s).w).prod := by
  have top : s.k^2 ≤ 1 := by nlinarith [s.low,s.high]
  have pos (e : Trial) : 0 < (trials s).w e := by
    rcases e with ⟨⟨u,v⟩,z⟩
    apply mul_pos (by rw [fair]; norm_num)
    cases u <;> cases v <;> cases z <;>
      norm_num [falseWeight,forecastTable] <;> linarith [sq_nonneg s.k]
  induction xs with
  | nil => simp
  | cons e xs ih => exact mul_pos (pos e) ih

/-- Write only the old word and the eventual vertical result. -/
def logEntry (e : Trial) := (group e.1,e.2)

/-- The entire joint law of that record is independent of retention.
    This is stronger than non-certification from finitely many trials. -/
theorem pooled (s t : Retention) :
    pushMap logEntry (trials s) = pushMap logEntry (trials t) := by
  apply FinDist.ext
  rintro ⟨i,b⟩
  cases b <;>
    norm_num [pushMap,Fintype.sum_prod_type,Fintype.sum_bool,logEntry,group,trials,fair,
      falseWeight,forecastTable] <;> split_ifs <;> ring

theorem sameFiles (s t : Retention) (xs : List (Fin 3 × Bool)) :
    (xs.map (pushMap logEntry (trials s)).w).prod =
    (xs.map (pushMap logEntry (trials t)).w).prod := by rw [pooled s t]

#print axioms moment
#print axioms compare
#print axioms errorBound
#print axioms actualWord
#print axioms statistics
#print axioms priceTest
#print axioms possible
#print axioms pooled
#print axioms sameFiles
end
end WordEvidence
