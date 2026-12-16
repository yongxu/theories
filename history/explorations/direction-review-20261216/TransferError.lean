import PublicLottery
import DelayPrices

/-!
# A sharp lower bound on approximate transfer

Use only the four columns that preserve all three score curves.
A finite independent lottery can choose the plan, and each draw
can use any stochastic recoding of the two words. For each delivered
word there is a linear constraint on its four likelihoods. Every
omitted full class violates one of these constraints.
-/

namespace TransferError

open ProbeMenu LampOrder GapProbe Method NoisyTrials BranchChoices DelayDecision
open Dao.Analysis.Probability Dao.Analysis.ActionValue AdaptiveTrials ProbeReport
noncomputable section

structure Scheme where
  seeds : Type
  finite : Fintype seeds
  coins : @FinDist seeds finite
  test : seeds → Plan
  allowed : ∀ a, permits minimal (test a)
  post : seeds → FinKernel Word Word

variable {q : ℝ}

def output (h : Rate q) (s : Scheme) (i : Method) : FinDist Word :=
  letI := s.finite
  pushKernel (fun a => pushKernel (s.post a) (NoisyTrials.report h (s.test a) i)) s.coins

def cost (h : Rate q) (p : Plan) (s : Scheme) (i : Method) :=
  tvDist (NoisyTrials.report h p i) (output h s i)

def error (h : Rate q) (p : Plan) (s : Scheme) :=
  (cost h p s reverse + cost h p s delay + cost h p s hold + cost h p s pass) / 4

def price (q : ℝ) := min q (high q) * (1-2*q) / 4

def left (side : Bool) := if side then pass else reverse
def right (side : Bool) := if side then reverse else pass

private theorem levels (h : Rate q) :
    0 ≤ low q ∧ low q ≤ mid q ∧ mid q ≤ high q ∧ mid q ≤ q := by
  have k : q ≤ 1-q := by linarith only [h.2]
  unfold low mid high
  rw [sq,sq]
  exact ⟨mul_nonneg h.1 h.1,mul_le_mul_of_nonneg_left k h.1,
    mul_le_mul_of_nonneg_right k (h.1.trans k),
    mul_le_of_le_one_right h.1 (by linarith [h.1])⟩

private theorem bounds (h : Rate q) (p : Plan) (i : Method) (w : Word) :
    low q ≤ mass q p i w ∧ mass q p i w ≤ high q := by
  obtain ⟨_,a,b,_⟩ := levels h
  rw [TwoErrors.table]
  unfold high mid low at *
  split_ifs <;> constructor <;> linarith

private theorem oneMatch (h : Rate q) (x y a b c : Bool) :
    q * (bit q a x * bit q b y) ≤ (1-q) * (bit q c x * bit q b y) := by
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · unfold bit
    have k : q ≤ 1-q := by linarith only [h.2]
    have z := mul_le_mul_of_nonneg_left k h.1
    have v := mul_le_mul_of_nonneg_right k (h.1.trans k)
    split_ifs <;> nlinarith
  · unfold bit
    split <;> linarith [h.1,h.2]

private theorem firstSame (h : Rate q) (p : Plan) (w : Word) (i : Method)
    (k : get p.first i = get p.first delay) :
    q * mass q p delay w ≤ (1-q) * mass q p i w := by
  unfold mass
  rw [k,mul_comm (bit q _ w.1),mul_comm (bit q _ w.1)]
  exact oneMatch h _ _ _ _ _

private theorem secondSame (h : Rate q) (p : Plan) (w : Word) (i : Method)
    (k : get (p.second w.1) i = get (p.second w.1) delay) :
    q * mass q p delay w ≤ (1-q) * mass q p i w := by
  unfold mass
  rw [k]
  exact oneMatch h _ _ _ _ _

private theorem alike (side : Bool) {a : Four} (k : minimal a) :
    get a (left side) = get a delay ∨ get a (right side) = get a delay := by
  rcases k with rfl|rfl|rfl|rfl <;> cases side <;> decide

theorem rawBound (h : Rate q) {p : Plan} (k : permits minimal p) (w : Word) (side : Bool) :
    q * mass q p delay w ≤
      mid q * mass q p (left side) w + high q * mass q p (right side) w := by
  obtain ⟨a,b,c,_⟩ := levels h
  have x := (bounds h p delay w).2
  have l := (bounds h p (left side) w).1
  have r := (bounds h p (right side) w).1
  have qsplit : q = low q + mid q := by unfold low mid; ring
  have y := mul_le_mul_of_nonneg_left x a
  rcases alike side k.1 with j|j <;> rcases alike side (k.2 w.1) with e|e
  · rw [show mass q p (left side) w = mass q p delay w by unfold mass; rw [j,e]]
    linarith only [congrArg (fun z => z * mass q p delay w) qsplit,y,
      mul_le_mul_of_nonneg_left r ((a.trans b).trans c)]
  · have g := mul_le_mul_of_nonneg_left (firstSame h p w _ j) h.1
    have d := mul_le_mul_of_nonneg_left (secondSame h p w _ e) (show 0 ≤ 1-q by linarith [h.2])
    unfold high mid
    linarith only [g,d]
  · have g := mul_le_mul_of_nonneg_left (secondSame h p w _ e) h.1
    have d := mul_le_mul_of_nonneg_left (firstSame h p w _ j) (show 0 ≤ 1-q by linarith [h.2])
    unfold high mid
    linarith only [g,d]
  · rw [show mass q p (right side) w = mass q p delay w by unfold mass; rw [j,e]]
    have cmp := mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr (bounds h p delay w).1)
    linarith only [congrArg (fun z => z * mass q p delay w) qsplit,
      y,
      mul_le_mul_of_nonneg_left l (a.trans b),cmp]

theorem restriction (h : Rate q) (s : Scheme) (y : Word) (side : Bool) :
    q * (output h s delay).w y ≤ mid q * (output h s (left side)).w y +
      high q * (output h s (right side)).w y := by
  letI := s.finite
  unfold output
  simp only [pushKernel,NoisyTrials.report,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  refine Finset.sum_le_sum fun x _ => ?_
  have v := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (rawBound h (s.allowed a) x side) ((s.post a x).nonneg y)) (s.coins.nonneg a)
  linarith only [v]

theorem oneWord (μ ν : FinDist Word) (w : Word) : μ.w w - ν.w w ≤ tvDist μ ν := by
  have k : ∑ x, (max (μ.w x) (ν.w x) - ν.w x) = tvDist μ ν := by
    rw [Finset.sum_sub_distrib,ν.sumEqOne]
    change value μ.w ν.w - 1 = _
    rw [valueEq]
    ring
  rw [← k]
  refine le_trans (sub_le_sub (le_max_left _ (ν.w w)) le_rfl) ?_
  exact Finset.single_le_sum (f := fun x => max (μ.w x) (ν.w x) - ν.w x)
    (fun _ _ => sub_nonneg.mpr (le_max_right _ _)) (Finset.mem_univ w)

def witness (p : Plan) (q : ℝ) (side : Bool) (y : Word) :=
  mass q p delay y = high q ∧ mass q p (left side) y = mid q ∧
  mass q p (right side) y = low q

theorem lower (h : Rate q) {p : Plan} {side : Bool} {y : Word}
    (e : witness p q side y) (s : Scheme) : price q ≤ error h p s := by
  obtain ⟨d,i,j⟩ := e
  have k := restriction h s y side
  let M := max q (high q)
  have mq : q ≤ M := le_max_left _ _
  have mf : high q ≤ M := le_max_right _ _
  have mp : 0 < M := lt_of_lt_of_le (pow_pos (show 0 < 1-q by linarith [h.2]) 2) mf
  have z (a) : 0 ≤ cost h p s a := tvDistNonneg _ _
  have w (a) :
      (output h s a).w y - mass q p a y ≤ cost h p s a := by
    rw [cost,tvDistSymm]
    exact oneWord (output h s a) (NoisyTrials.report h p a) y
  have v : mass q p delay y - (output h s delay).w y ≤ cost h p s delay :=
    oneWord (NoisyTrials.report h p delay) (output h s delay) y
  obtain ⟨a,b,c,_⟩ := levels h
  have imp : q * high q - mid q * mid q - high q * low q ≤
      M * (cost h p s delay + cost h p s (left side) + cost h p s (right side)) := by
    have p₀ := (mul_le_mul_of_nonneg_left v h.1).trans
      (mul_le_mul_of_nonneg_right mq (z _))
    have p₁ := (mul_le_mul_of_nonneg_left (w (left side)) (a.trans b)).trans
      (mul_le_mul_of_nonneg_right (c.trans mf) (z _))
    have p₂ := (mul_le_mul_of_nonneg_left (w (right side)) ((a.trans b).trans c)).trans
      (mul_le_mul_of_nonneg_right mf (z _))
    rw [d] at p₀
    rw [i] at p₁
    rw [j] at p₂
    linarith only [p₀,p₁,p₂,k]
  have ident : M * (4 * price q) = q * high q - mid q * mid q - high q * low q := by
    unfold M price high mid low
    rcases le_total q ((1-q)^2) with l|l
    · rw [max_eq_right l,min_eq_left l]; ring
    · rw [max_eq_left l,min_eq_right l]; ring
  have all : cost h p s delay + cost h p s (left side) + cost h p s (right side) ≤
      4 * error h p s := by
    cases side <;> simp only [left,right,error,Bool.false_eq_true,if_true,if_false] <;>
      linarith only [z hold]
  have bound := (mul_le_mul_iff_right₀ mp).mp (ident.le.trans imp)
  linarith only [all,bound]

#print axioms rawBound
#print axioms restriction
#print axioms oneWord
#print axioms lower

end
end TransferError
