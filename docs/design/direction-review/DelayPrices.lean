import DelayDecision

/-!
# Three sharp prices for the very same question

At q=1/4 the best attainable success probabilities for testing D are
25/32, 26/32 and 27/32. The first menu preserves the old three optima.
The second allows all columns and requires noiseless identification.
The third allows all columns without that requirement. The first upper
bound applies even to plans that need not identify.
-/

namespace DelayPrices

open LampOrder ProbeReport ProbeMenu AdaptiveTrials NoisyTrials GapProbe
open Method BranchChoices OneName DelayDecision
noncomputable section

def same (a : Four) (i : Method) : ℝ :=
  if get a i = get a delay then 1 else 0
def ties (a : Four) := same a reverse + same a hold + same a pass
def shared (p : Plan) := ties p.first + ties (p.second (get p.first delay))

def margin (q k : ℝ) := high q - 3*low q - k * (mid q - low q)
def limit (q k : ℝ) := (3 + max 0 (margin q k)) / 4

variable {q k : ℝ} {p : Plan}

private theorem gap (h : Rate q) : 0 ≤ mid q - low q := by
  unfold low mid
  rw [sq]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by linarith only [h.2]) h.1)

private theorem weight (q : ℝ) (p : Plan) (i : Method) :
    low q + (mid q - low q) *
      (same p.first i + same (p.second (get p.first delay)) i) ≤
    mass q p i (raw p delay) := by
  unfold low mid same mass raw
  dsimp only
  unfold bit
  split_ifs <;> nlinarith only [sq_nonneg (1-2*q)]

theorem upper (h : Rate q) (t : k ≤ 2) (z : k ≤ shared p) :
    isD p q ≤ limit q k := by
  apply DelayDecision.ceiling h p (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    unfold margin
    linarith only [mul_le_mul_of_nonneg_right t (gap h)]
  · apply le_trans _ (le_max_right _ _)
    have own : mass q p delay (raw p delay) = high q := by
      rw [TwoErrors.table,if_pos rfl]
      rfl
    have w := mul_le_mul_of_nonneg_left z (gap h)
    unfold shared ties at w
    unfold advantage others margin
    linarith only [own,weight q p reverse,weight q p hold,weight q p pass,w]

theorem answer (h : Rate q) (ok : advantage p q (raw p delay) = margin q k) :
    limit q k ≤ isD p q := by
  have zero : 0 ≤ 4 * isD p q - 3 := (best h p).2 ⟨∅,by simp [gain]⟩
  have one : margin q k ≤ 4 * isD p q - 3 := (best h p).2 ⟨{raw p delay},by simp [gain,ok]⟩
  have le := max_le zero one
  unfold limit
  linarith only [le]

private theorem nonnegative (a : Four) : 0 ≤ ties a := by
  unfold ties same
  split_ifs <;> norm_num

private theorem sharesFirst (f : full p) : 1 ≤ ties p.first := by
  let y : Word := (get p.first delay,!(raw p delay).2)
  obtain ⟨i,e⟩ := TwoErrors.onto f y
  have sameBit : get p.first i = get p.first delay := congrArg Prod.fst e
  have ne : i ≠ delay := by
    intro h
    subst i
    have a : (raw p delay).2 = !(raw p delay).2 := congrArg Prod.snd e
    cases z : (raw p delay).2 <;> rw [z] at a <;> contradiction
  cases i
  case delay => contradiction
  all_goals
    unfold ties same
    rw [if_pos sameBit]
    split_ifs <;> norm_num

private theorem required (k : permits minimal p) : 2 ≤ shared p := by
  have one (a : Four) (x : minimal a) : 1 ≤ ties a := by
    rcases x with rfl|rfl|rfl|rfl <;> norm_num [ties,same,A,B,Z,V,AdaptiveTrials.get]
  unfold shared
  linarith only [one _ k.1,one _ (k.2 (get p.first delay))]

theorem four (h : Rate q) (k : permits minimal p) :
    isD p q ≤ limit q 2 :=
  upper h le_rfl (required k)

theorem identifying (h : Rate q) (f : full p) : isD p q ≤ limit q 1 :=
  upper h (by norm_num) ((sharesFirst f).trans
    (le_add_of_nonneg_right (nonnegative _)))

theorem any (h : Rate q) (p : Plan) : isD p q ≤ limit q 0 :=
  upper h (by norm_num) (add_nonneg (nonnegative _) (nonnegative _))

theorem winners (h : Rate q) :
    isD late q = limit q 2 ∧
    isD alternate q = limit q 1 ∧
    isD (fixed U U) q = limit q 0 := by
  have k : permits minimal late := by
    refine ⟨Or.inl rfl,fun _ => Or.inr (Or.inl rfl)⟩
  refine ⟨le_antisymm (four h k) (answer h ?_),
    le_antisymm (identifying h noiseless.2.2.2) (answer h ?_),
    le_antisymm (any h _) (answer h ?_)⟩
  all_goals
    simp [advantage,others,mass,bit,raw,late,alternate,LampRecords.plan,A,V,U,otherU,
      fixed,AdaptiveTrials.get,margin,high,mid,low]
    ring

theorem attainment (h : Rate q) :
    IsGreatest {x : ℝ | ∃ p, permits minimal p ∧ isD p q = x} (limit q 2) ∧
    IsGreatest {x : ℝ | ∃ p, permits ordered p ∧ full p ∧ isD p q = x} (limit q 1) ∧
    IsGreatest {x : ℝ | ∃ p, permits ordered p ∧ isD p q = x} (limit q 0) := by
  obtain ⟨a,b,c⟩ := winners h
  refine ⟨⟨⟨late,⟨Or.inl rfl,fun _ => Or.inr (Or.inl rfl)⟩,a⟩,?_⟩,
    ⟨⟨alternate,⟨by decide,fun i => ?_⟩,noiseless.2.2.2,b⟩,?_⟩,
    ⟨⟨fixed U U,⟨by decide,fun _ => (by decide : ordered U)⟩,c⟩,?_⟩⟩
  · rintro _ ⟨s,x,rfl⟩
    exact four h x
  · cases i <;> decide
  · rintro _ ⟨s,_,x,rfl⟩
    exact identifying h x
  · rintro _ ⟨s,_,rfl⟩
    exact any h s

theorem numbers :
    limit (1/4) 2 = 25/32 ∧ limit (1/4) 1 = 26/32 ∧ limit (1/4) 0 = 27/32 := by
  norm_num [limit,margin,high,mid,low,max_def]

theorem steps (h : Rate q) (v : 0 ≤ margin q 2) :
    limit q 1 - limit q 2 = q*(1-2*q)/4 ∧ limit q 0 - limit q 1 = q*(1-2*q)/4 := by
  have m : 0 ≤ margin q 1 := by unfold margin at *; linarith only [v,gap h]
  have l : 0 ≤ margin q 0 := by unfold margin at *; linarith only [v,gap h]
  simp only [limit,max_eq_right v,max_eq_right m,max_eq_right l]
  unfold margin high mid low
  constructor <;> ring

#print axioms upper
#print axioms four
#print axioms identifying
#print axioms any
#print axioms winners
#print axioms attainment
#print axioms numbers
#print axioms steps

end
end DelayPrices
