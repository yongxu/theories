import ActionValue
import PairValue

/-! In the late experiment the same POVM is installed for both budgets.
The action may still depend on the budget and on its classical result. -/
set_option autoImplicit false
namespace InTime
open JointDecision.Attempts Composite LateRead Finset
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {Y : Type} [Fintype Y]

def rank (pick : Bool) (p : Fin 3 → ℝ) :=
  if pick then max (p 0) (max (p 1) (p 2)) else
    (∑ i, p i) - min (p 0) (min (p 1) (p 2))

private theorem bestColumn (M : Fixed Y) (k : ℝ) (pick : Bool) (o : Y) :
    (∀ i, column M k pick o i ≤ rank pick (chances M k o)) ∧
    ∃ i, column M k pick o i = rank pick (chances M k o) := by
  let p := chances M k o
  cases pick
  · refine ⟨fun i => sub_le_sub_left ?_ _, ?_⟩
    · change min (p 0) (min (p 1) (p 2)) ≤ p i
      fin_cases i <;> simp
    · rcases min_choice (p 0) (min (p 1) (p 2)) with e | e
      · exact ⟨0, congrArg ((∑ i, p i) - ·) e.symm⟩
      rcases min_choice (p 1) (p 2) with f | f
      · exact ⟨1, congrArg ((∑ i, p i) - ·) (e.trans f).symm⟩
      · exact ⟨2, congrArg ((∑ i, p i) - ·) (e.trans f).symm⟩
  · refine ⟨fun i => ?_, ?_⟩
    · change p i ≤ max (p 0) (max (p 1) (p 2))
      fin_cases i <;> simp
    · rcases max_choice (p 0) (max (p 1) (p 2)) with e | e
      · exact ⟨0, e.symm⟩
      rcases max_choice (p 1) (p 2) with f | f
      · exact ⟨1, (e.trans f).symm⟩
      · exact ⟨2, (e.trans f).symm⟩

def value (M : Fixed Y) (k : ℝ) (pick : Bool) :=
  (∑ o, rank pick (chances M k o)) / 3

theorem ranked (fr : d.Free) (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) (pick : Bool) :
    IsGreatest {r : ℝ | ∃ act, score d M k (slots pick) act = r} (value M k pick) := by
  constructor
  · choose f ok using fun o => (bestColumn M k pick o).2
    obtain ⟨act, _, eq⟩ := execute fr M k pick f
    exact ⟨act, by simpa only [ok] using eq⟩
  · rintro _ ⟨act, rfl⟩
    exact envelope fr M lo hi pick act _ fun o => (bestColumn M k pick o).1

/-- Equality of two optimal numbers for each fixed measurement, with
different terminal events on the two sides. -/
theorem reduction (M : Fixed Y) (k : ℝ) :
    (value M k true + value M k false) / 2 = pairValue M k := by
  unfold value pairValue
  rw [← add_div, ← sum_add_distrib, div_div, show (3 : ℝ) * 2 = 6 by norm_num]
  congr 1
  apply sum_congr rfl
  intro o _
  simp only [rank, Bool.false_eq_true, if_false, if_true, Fin.sum_univ_three]
  exact pairRank _ _ _

def mixed (d : Two G) (one two : Fixed Y) (k : ℝ) (f g : Y → Plan G) :=
  (score d one k 1 f + score d two k 2 g) / 2

theorem lateUpper (fr : d.Free) (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1)
    (f g : Y → Plan G) : mixed d M M k f g ≤ optimum k := by
  refine le_trans ?_ (pairUpper M lo)
  rw [← reduction]
  exact div_le_div_of_nonneg_right (add_le_add
    ((ranked fr M lo hi true).2 ⟨f, rfl⟩) ((ranked fr M lo hi false).2 ⟨g, rfl⟩)) (by norm_num)

theorem lateExact (fr : d.Free) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) :
    ∃ f g, mixed d (project far) (project far) k f g = optimum k := by
  obtain ⟨f, ef⟩ := (ranked fr (project far) lo hi true).1
  obtain ⟨g, eg⟩ := (ranked fr (project far) lo hi false).1
  refine ⟨f, g, ?_⟩
  rw [← pairExact lo, ← reduction, ← ef, ← eg]
  rfl

def informed (k : ℝ) := 1/2 + k/3

theorem earlyUpper (fr : d.Free) (A B : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1)
    (f g : Y → Plan G) : mixed d A B k f g ≤ informed k := by
  have h := knownUpper fr A lo hi true f
  have j := knownUpper fr B lo hi false g
  norm_num [slots] at h j
  unfold mixed informed
  linarith

theorem earlyExact (fr : d.Free) (k : ℝ) :
    ∃ f g, mixed d (meter true) (meter false) k f g = informed k := by
  obtain ⟨f, _, ef⟩ := knownExact fr k true
  obtain ⟨g, _, eg⟩ := knownExact fr k false
  refine ⟨f, g, ?_⟩
  norm_num [slots] at ef eg
  unfold mixed informed
  rw [ef, eg]
  ring

theorem gainIff {k : ℝ} (lo : 0 ≤ k) : optimum k < informed k ↔ 0 < k := by
  unfold optimum informed
  have small : Real.sqrt 5 < 5/2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  constructor
  · intro h
    exact lt_of_le_of_ne lo (fun e => by rw [← e] at h; norm_num at h)
  · intro h
    linarith only [mul_lt_mul_of_pos_right small h]

end
end InTime
