import LampOrder
import StoredFrontier
import ThreeRecords

/-!
# The two indispensable pairs of a complete menu

Every permitted question lies in the order P ≤ H ≤ R. Two fixed
questions can attain the best possible naming score at interior
noise only if they are A and B. To attain the class optimum instead,
the only fixed pair is Z and V. The order of a pair is immaterial.
-/

namespace ProbePairs

open LampOrder ProbeReport AdaptiveTrials NoisyTrials FixedPair TwoQuestions
open AgreementLimit StrategyFrontier GapProbe Dao.Analysis.ActionValue
noncomputable section

def unordered (a b x y : Four) := (a=x ∧ b=y) ∨ (a=y ∧ b=x)

def collision (a b : Four) :=
  code a b .reverse = code a b .delay ∨ code a b .reverse = code a b .hold ∨
  code a b .pass = code a b .delay ∨ code a b .pass = code a b .hold

variable {a b : Four} {q : ℝ}

theorem close (h : ordered a) : near a := by
  rcases a with ⟨r,j,k,p⟩
  unfold near
  revert h
  revert r j k p
  decide

local instance (a b : Four) : Decidable (Separate a b) := by
  unfold Separate
  infer_instance
local instance (a b : Four) : Decidable (collision a b) := by
  unfold collision
  infer_instance
local instance (a b x y : Four) : Decidable (unordered a b x y) := by
  unfold unordered
  infer_instance

private theorem check (a b : Four) :
    ordered a → ordered b →
    (Separate a b ↔ unordered a b A B) ∧
    (Separate a b ∨ collision a b ∨ unordered a b Z V) := by
  intro x y
  rcases (eight a).mp x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    rcases b with ⟨l,m,n,o⟩
    revert y l m n o
    decide

theorem identities (x : ordered a) (y : ordered b) :
    Separate a b ↔ unordered a b A B := (check a b x y).1

theorem requiredNames (x : ordered a) (y : ordered b) (h : Rate q) (r : q < 1/2)
    {dec : Word → Method} (ok : (1-q)^2 ≤ accuracy q (fixed a b) dec) :
    unordered a b A B := by
  apply (identities x y).mp
  by_contra bad
  have s : (1-q)*(1-2*q) > 0 :=
    mul_pos (by linarith only [r]) (by linarith only [r])
  linarith only [s,ok,missingBound bad h dec]

private def law (q : ℝ) (x w : Word) := bit q x.1 w.1 * bit q x.2 w.2

private theorem total (q : ℝ) (x : Word) : ∑ w, law q x w = 1 := by
  have single (a) : ∑ b, bit q a b = 1 := by cases a <;> simp [bit]
  simp only [law,Fintype.sum_prod_type,← Finset.mul_sum,single,mul_one]

private theorem pair (h : Rate q) (x y : Word) :
    ∑ w, max (law q x w) (law q y w) ≤ 2*(1-q) := by
  have a := mul_le_mul_of_nonneg_right (show q ≤ 1-q by linarith [h.2]) h.1
  have b := mul_le_mul_of_nonneg_right (show q ≤ 1-q by linarith [h.2])
    (show 0 ≤ 1-q by linarith [h.2])
  rw [mul_comm (1-q) q] at a
  have c := a.trans b
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [law,bit,Fintype.sum_prod_type,mul_comm (1-q) q,
      max_eq_left a,max_eq_right a,max_eq_left b,max_eq_right b,max_eq_left c,max_eq_right c]
      <;> linarith only [h.2]

private theorem common (h : Rate q) (x y z : Word) :
    (∑ w, max (law q x w + law q y w) (law q x w + law q z w)) / 4 ≤
    (1+2*(1-q))/4 := by
  simp only [max_add_add_left,Finset.sum_add_distrib,total]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (pair h _ _)) (by norm_num)

theorem shared (h : Rate q) (c : collision a b) :
    best q (fixed a b) .agree ≤ (1+2*(1-q))/4 := by
  let r := code a b .reverse
  let k := code a b .hold
  let p := code a b .pass
  let j := code a b .delay
  change r=j ∨ r=k ∨ p=j ∨ p=k at c
  change (∑ w, max (law q j w+law q k w) (law q r w+law q p w))/4 ≤ _
  rcases c with e|e|e|e
  · rw [e]
    exact common h _ _ _
  · rw [e]
    simp_rw [add_comm (law q j _) (law q k _)]
    exact common h _ _ _
  · rw [e]
    simp_rw [add_comm (law q r _) (law q j _)]
    exact common h _ _ _
  · rw [e]
    simp_rw [add_comm (law q r _) (law q k _),add_comm (law q j _) (law q k _)]
    exact common h _ _ _

theorem requiredAnswer (x : ordered a) (y : ordered b) (l : 0 < q) (r : q < 1/2)
    (ok : middle q ≤ best q (fixed a b) .agree) : unordered a b Z V := by
  have h : Rate q := ⟨l.le,r.le⟩
  have g : 0 < 1-2*q := by linarith only [r]
  rcases (check a b x y).2 with sep|bad|k
  · rw [complete (close x) (close y) sep h] at ok
    unfold middle TwoQuestions.direct parity at ok
    linarith only [mul_pos l g,ok]
  · have v := ok.trans (shared h bad)
    unfold middle TwoQuestions.direct parity at v
    linarith only [pow_pos g 2,v]
  · exact k

#print axioms identities
#print axioms requiredNames
#print axioms shared
#print axioms requiredAnswer

end
end ProbePairs
