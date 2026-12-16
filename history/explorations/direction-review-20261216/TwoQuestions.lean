import NoisyTrials

/-!
# Equal best identification, opposite choices for a later reader

Both questions concern real, noiseless running lights at the same
two preparations. One asks for the later result. One asks whether
the two results agree. The later reader receives only the two noisy
bits and knows which experiment produced them. No new trials.
-/

namespace TwoQuestions

open WornPaths Restart GapProbe ProbeReport NoisyTrials
open Dao.Analysis.Probability Dao.Analysis.ActionValue
noncomputable section

inductive Question where
  | later | agree

def yesPartner : Question → Method
  | .later => .hold
  | .agree => .pass
def noPartner : Question → Method
  | .later => .pass
  | .agree => .hold

def truth (u : Device) (s : Question) (m : Method) :=
  match s with
  | .later => seen u 5 m 9
  | .agree => (seen u 2 m 5 == seen u 5 m 9)

theorem groups {u : Device} (h : Ready u false) (s : Question) :
    truth u s .reverse = true ∧ truth u s (yesPartner s) = true ∧
    truth u s .delay = false ∧ truth u s (noPartner s) = false := by
  have a (m : Method) : seen u 2 m 5 = answer 2 m 5 :=
    ProbeReport.report h (by decide) _ (by decide)
  have b (m : Method) : seen u 5 m 9 = answer 5 m 9 :=
    ProbeReport.report h (by decide) _ (by decide)
  cases s
  · unfold truth
    rw [b,b,b,b]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · unfold truth
    rw [b,b,b,b,a,a,a,a]
    exact ⟨rfl,rfl,rfl,rfl⟩

def weight (q : ℝ) (p : Plan) (m n : Method) (w : Word) :=
  mass q p m w + mass q p n w

def best (q : ℝ) (p : Plan) (s : Question) :=
  value (weight q p .delay (noPartner s)) (weight q p .reverse (yesPartner s)) / 4

/-- The upper bound and the actual decision attaining it. -/
theorem optimum (q : ℝ) (p : Plan) (s : Question) :
    let u := weight q p .delay (noPartner s)
    let v := weight q p .reverse (yesPartner s)
    (∀ d, score u v d / 4 ≤ best q p s) ∧ score u v (choose u v) / 4 = best q p s := by
  intro u v
  exact ⟨fun d => div_le_div_of_nonneg_right (scoreLeValue _ _ _) (by norm_num),
    congrArg (· / 4) (scoreChoose u v)⟩

variable {q : ℝ}
def direct (q : ℝ) := 1-q
def parity (q : ℝ) := (1-q)^2+q^2
def middle (q : ℝ) := (direct q + parity q) / 2

theorem four (h : Rate q) :
    best q responsive .later = middle q ∧ best q responsive .agree = middle q ∧
    best q late .later = direct q ∧ best q late .agree = parity q := by
  have a : q*(1-q) ≤ (1-q)*(1-q) :=
    mul_le_mul_of_nonneg_right (by linarith [h.2]) (by linarith [h.2])
  have c : q*q ≤ q*(1-q) := mul_le_mul_of_nonneg_left (by linarith [h.2]) h.1
  have b : q*(1-q)+q*(1-q) ≤ q*q+(1-q)*(1-q) := by nlinarith [sq_nonneg (1-2*q)]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp [best,weight,value,yesPartner,noPartner,Fintype.sum_prod_type,
      mass,bit,responsive,late,AdaptiveTrials.get,middle,direct,parity]
    repeat first | rw [max_eq_left (by linarith only [a,b,c])]
                 | rw [max_eq_right (by linarith only [a,b,c])]
    ring

def Simulates (q : ℝ) (p r : Plan) :=
  ∃ K : FinKernel Word Word, ∀ m, through K (mass q p m) = mass q r m

/-- The existing two-action data-processing theorem also rules out
postprocessing with arbitrary independent randomization. -/
theorem monotone {p r : Plan} (e : Simulates q p r) (s : Question) :
    best q r s ≤ best q p s := by
  obtain ⟨K,d⟩ := e
  have sum (m n : Method) : through K (weight q p m n) = weight q r m n := by
    funext w
    unfold weight
    rw [← d,← d]
    unfold through
    simp only [add_mul, Finset.sum_add_distrib]
  have v := valueThroughLe K (weight q p .delay (noPartner s))
    (weight q p .reverse (yesPartner s))
  rw [sum,sum] at v
  exact div_le_div_of_nonneg_right v (by norm_num)

theorem crossed (lo : 0 < q) (hi : q < 1/2) :
    best q responsive .later < best q late .later ∧
    best q late .agree < best q responsive .agree ∧
    ¬ Simulates q responsive late ∧ ¬ Simulates q late responsive := by
  obtain ⟨r,s,a,b⟩ := four ⟨lo.le,hi.le⟩
  have gap : parity q < direct q := by
    unfold parity direct
    nlinarith [mul_pos lo (show 0 < 1-2*q by linarith)]
  have left : best q responsive .later < best q late .later := by
    rw [r,a]
    unfold middle
    linarith
  have right : best q late .agree < best q responsive .agree := by
    rw [s,b]
    unfold middle
    linarith
  exact ⟨left,right,fun d => left.not_ge (monotone d _),fun d => right.not_ge (monotone d _)⟩

theorem exampleValues :
    best (1/4) responsive .later = 11/16 ∧ best (1/4) responsive .agree = 11/16 ∧
    best (1/4) late .later = 3/4 ∧ best (1/4) late .agree = 5/8 := by
  obtain ⟨r,s,a,b⟩ := four (q := 1/4) (by unfold Rate; norm_num)
  rw [r,s,a,b]
  norm_num [middle,direct,parity]

#print axioms groups
#print axioms optimum
#print axioms four
#print axioms monotone
#print axioms crossed
#print axioms exampleValues

end
end TwoQuestions
