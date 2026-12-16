import MatchedOrigins

/-!
# Choosing preparation correlations to tell two mechanisms apart

A fresh pair is prepared for each trial. Only whether exactly one inner
light was withdrawn is reported. The next preparation may use all earlier
answers. Neither the actual hidden phases nor a later work site is read.
The conclusion is an optimum for these trials and these two hypotheses.
-/

namespace OriginTest

open MatchedOrigins
noncomputable section

/-- Probability of declaring the first hypothesis at a leaf. -/
inductive Plan (A : Type) : Nat → Type where
  | report (q : ℝ) (h : q ∈ Set.Icc (0:ℝ) 1) : Plan A 0
  | ask {n : Nat} (a : A) (yes no : Plan A n) : Plan A (n+1)
  | coin {n : Nat} (p : ℝ) (h : p ∈ Set.Icc (0:ℝ) 1) (l r : Plan A n) : Plan A n

variable {A : Type} {n : Nat} {F G : A → ℝ}

def mix (p l r : ℝ) := p*l + (1-p)*r

def predict (F : A → ℝ) : {n : Nat} → Plan A n → ℝ
  | _, .report q _ => q
  | _, .ask a yes no => mix (F a) (predict F yes) (predict F no)
  | _, .coin p _ l r => mix p (predict F l) (predict F r)

def Rates (F : A → ℝ) := ∀ a, F a ∈ Set.Icc (0:ℝ) 1

private theorem convex {p l r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hl : l ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    mix p l r ∈ Set.Icc (0:ℝ) 1 := by
  have q := sub_nonneg.mpr hp.2
  refine ⟨add_nonneg (mul_nonneg hp.1 hl.1) (mul_nonneg q hr.1),?_⟩
  unfold mix
  linarith [mul_le_of_le_one_right hp.1 hl.2,mul_le_of_le_one_right q hr.2]

theorem bounded (ok : Rates F) (z : Plan A n) : predict F z ∈ Set.Icc (0:ℝ) 1 := by
  induction z with
  | report _ h => exact h
  | ask a _ _ l r => exact convex (ok a) l r
  | coin _ h _ _ l r => exact convex h l r

/-- Branchwise likelihood domination multiplies even if the protocol
chooses the next experiment adaptively and uses private coins. -/
theorem domination {c : ℝ} (nonneg : 0 ≤ c) (ok : Rates F) (law : Rates G)
    (step : ∀ a, c*F a ≤ G a ∧ c*(1-F a) ≤ 1-G a) (z : Plan A n) :
    c^n * predict F z ≤ predict G z := by
  induction z with
  | report q _ => simp [predict]
  | @ask n a yes no l r =>
    have x := mul_le_mul_of_nonneg_right (step a).1
      (mul_nonneg (pow_nonneg nonneg n) (bounded ok yes).1)
    have y := mul_le_mul_of_nonneg_right (step a).2
      (mul_nonneg (pow_nonneg nonneg n) (bounded ok no).1)
    rw [pow_succ,predict,predict]
    unfold mix
    linarith only [x,y,mul_le_mul_of_nonneg_left l (law a).1,
      mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (law a).2)]
  | coin _ h _ _ l r =>
    rw [predict,predict]
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left l h.1,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr h.2)]

def score (prior : ℝ) (F G : A → ℝ) (p : Plan A n) :=
  prior * predict F p + (1-prior) * (1-predict G p)

def fixed := splitRate
def voluntary (_ : Trial) : ℝ := 4/9

theorem noChange (prior : ℝ) (z : Plan Unit n) :
    score prior (fun _ => fixed separate) (fun _ => voluntary separate) z ≤
      max prior (1-prior) := by
  have q : (fun _ : Unit => fixed separate) = (fun _ => voluntary separate) := by
    funext
    norm_num [fixed,splitRate,voluntary,separate]
  unfold score
  rw [q]
  have p := bounded (F := fun _ : Unit => voluntary separate)
    (fun _ => by norm_num [Set.mem_Icc,voluntary]) z
  have l := mul_le_mul_of_nonneg_right (le_max_left prior (1-prior)) p.1
  have r := mul_le_mul_of_nonneg_right (le_max_right prior (1-prior)) (sub_nonneg.mpr p.2)
  linarith only [l,r]

def reject : (n : Nat) → Plan Trial n
  | 0 => .report 0 ⟨le_rfl,zero_le_one⟩
  | n+1 => .ask MatchedOrigins.common (reject n) (reject n)

def synchronize : (n : Nat) → Plan Trial n
  | 0 => .report 1 ⟨zero_le_one,le_rfl⟩
  | n+1 => .ask MatchedOrigins.common (reject n) (synchronize n)

theorem rejected (f : Trial → ℝ) (n : Nat) : predict f (reject n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [reject,predict,mix,ih]

theorem likelihood (n : Nat) :
    predict fixed (synchronize n) = 1 ∧ predict voluntary (synchronize n) = (5/9)^n := by
  induction n with
  | zero => simp [synchronize,predict]
  | succ n ih =>
    rw [synchronize,predict,predict,rejected,rejected,ih.1,ih.2,pow_succ]
    norm_num [mix,fixed,splitRate,MatchedOrigins.common,voluntary]
    ring

private theorem law : Rates fixed := by
  intro a
  exact ⟨(interval a).1,(interval a).2.trans (by norm_num)⟩

theorem lower (z : Plan Trial n) : (5/9)^n * predict fixed z ≤ predict voluntary z := by
  refine domination (by norm_num) law (fun _ => by norm_num [Set.mem_Icc,voluntary]) ?_ z
  intro a
  unfold voluntary fixed
  constructor <;> linarith [(interval a).1,(interval a).2]

/-- Arbitrary prior on the fixed mechanism. At a very small prior the
best rule always declares the second model. -/
theorem best (n : Nat) (prior : ℝ) (p : prior ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (Set.range (fun z : Plan Trial n => score prior fixed voluntary z))
      (max (1-prior) (1-(1-prior)*(5/9)^n)) := by
  constructor
  · rcases max_choice (1-prior) (1-(1-prior)*(5/9)^n) with e | e
    · exact ⟨reject n,by simp [score,rejected,e]⟩
    · refine ⟨synchronize n,?_⟩
      simp only [e,score,(likelihood n).1,(likelihood n).2]
      ring
  · rintro _ ⟨z,rfl⟩
    have k := mul_le_mul_of_nonneg_left (lower z) (sub_nonneg.mpr p.2)
    have u := bounded law z
    have l := mul_le_mul_of_nonneg_right
      (le_max_left (1-prior) (1-(1-prior)*(5/9)^n)) (sub_nonneg.mpr u.2)
    have r := mul_le_mul_of_nonneg_right
      (le_max_right (1-prior) (1-(1-prior)*(5/9)^n)) u.1
    unfold score
    linarith only [k,l,r]

theorem fair (n : Nat) :
    IsGreatest (Set.range (fun z : Plan Trial n => score (1/2) fixed voluntary z))
      (1-(5/9)^n/2) ∧ 1-(5/9:ℝ)^n/2 < 1 := by
  have upper : (5/9:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have eq : max (1-(1/2:ℝ)) (1-(1-1/2)*(5/9)^n) = 1-(5/9)^n/2 := by
    rw [max_eq_right (by linarith)]
    ring
  exact ⟨eq ▸ best n (1/2) (by norm_num [Set.mem_Icc]),sub_lt_self _ (by positivity)⟩

#print axioms domination
#print axioms noChange
#print axioms likelihood
#print axioms lower
#print axioms best
#print axioms fair

end
end OriginTest
