import FixedPair

/-!
# Ask which question only after the two records have been collected

With probability w the next reader must name the mechanism. Otherwise
the reader is asked whether two specific noiseless responses agree.
The question is independent of the mechanism and unknown during
collection. We compute the exact upper envelope for every fixed pair
and its finite randomizations, and attain both individual optima
with one feedback experiment. Classical symmetric reporting noise.
-/

namespace StrategyFrontier

open GapProbe ProbeReport AdaptiveTrials NoisyTrials TwoQuestions
open WornPaths Restart AgreementLimit FixedPair Dao.Analysis.ActionValue
open Dao.Analysis.Probability
noncomputable section

variable {q w : ℝ}

private def law (q : ℝ) (x y : Word) := bit q x.1 y.1 * bit q x.2 y.2

private theorem onSquare {a b : Four} (x : near a) (y : near b) (sep : Separate a b)
    (q : ℝ) (z : Word) :
    max (weight q (fixed a b) .delay .hold z) (weight q (fixed a b) .reverse .pass z) =
      max (weight q late .delay .hold z) (weight q late .reverse .pass z) := by
  have f (m) : mass q (fixed a b) m z = law q (code a b m) z := rfl
  have r : code a b .reverse = (get a .reverse,get b .reverse) := rfl
  obtain ⟨c,s⟩ := square x y sep
  change max (mass _ _ _ _ + mass _ _ _ _) (mass _ _ _ _ + mass _ _ _ _) =
    max (law q (true,false) z + law q (false,true) z)
        (law q (true,true) z + law q (false,false) z)
  simp only [f,r,c]
  rcases s with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] <;>
    cases get a .reverse <;> cases get b .reverse <;>
      simp only [Bool.not_false,Bool.not_true,add_comm,max_comm]

theorem complete {a b : Four} (x : near a) (y : near b) (sep : Separate a b)
    (r : Rate q) : best q (fixed a b) .agree = parity q := by
  rw [← (four r).2.2.2]
  unfold best value
  exact congrArg (· / 4) (Finset.sum_congr rfl (fun z _ => onSquare x y sep _ z))

def loss (q : ℝ) := (3*(1-q)^2+q*(1-q))/4
def scoreAt (q w : ℝ) (p : Plan) (d : Word → Method) :=
  w*accuracy q p d + (1-w)*best q p .agree
def joint (q w : ℝ) := w*(1-q)^2 + (1-w)*middle q
def fixedMax (q w : ℝ) := max (w*(1-q)^2 + (1-w)*parity q) (w*loss q + (1-w)*middle q)

/-- On the dedicated channel both middle origins give the same word.
One representative suffices to attain the largest possible success. -/
def pick (z : Word) : Method :=
  if z.1 then .reverse else (if z.2 then .delay else .pass)

theorem dedicatedValue (q : ℝ) : accuracy q dedicated pick = loss q := by
  simp [accuracy,Fintype.sum_prod_type,mass,bit,dedicated,pick,AdaptiveTrials.get,loss]
  ring

theorem endpoints (r : Rate q) (w : ℝ) :
    max (scoreAt q w late usingFixed) (scoreAt q w dedicated pick) = fixedMax q w ∧
    scoreAt q w responsive usingFeedback = joint q w := by
  unfold scoreAt fixedMax joint
  rw [(attains q).2.1,(attains q).1,dedicatedValue,(four r).2.2.2,
    attainable r,(four r).2.1]
  exact ⟨rfl,rfl⟩

theorem fixedBound {a b : Four} (x : near a) (y : near b)
    (r : Rate q) (k : w ∈ Set.Icc (0:ℝ) 1) (d : Word → Method) :
    scoreAt q w (fixed a b) d ≤ fixedMax q w := by
  by_cases sep : Separate a b
  · apply le_trans _ (le_max_left _ _)
    unfold scoreAt
    rw [complete x y sep r]
    exact add_le_add (mul_le_mul_of_nonneg_left (NoisyTrials.ceiling r _ _) k.1) le_rfl
  · apply le_trans _ (le_max_right _ _)
    exact add_le_add (mul_le_mul_of_nonneg_left (missingBound sep r _) k.1)
      (mul_le_mul_of_nonneg_left (AgreementLimit.ceiling r ⟨x,fun _ => y⟩)
        (sub_nonneg.mpr k.2))

theorem feedbackBound {u : Device} (start : Ready u false)
    (r : Rate q) (k : w ∈ Set.Icc (0:ℝ) 1) {x : Probe} {y : Bool → Probe}
    (a : 0 < x.1) (b : ∀ z, 0 < (y z).1) (d : Word → Method) :
    scoreAt q w (prepare u x y) d ≤ scoreAt q w responsive usingFeedback :=
  add_le_add (mul_le_mul_of_nonneg_left
    ((NoisyTrials.ceiling r _ _).trans_eq (attains q).1.symm) k.1)
    (mul_le_mul_of_nonneg_left (AgreementLimit.physical start a b r) (sub_nonneg.mpr k.2))

/-- The preselected pair is drawn independently of the mechanism.
The index remains available to the decoder. -/
theorem randomFixed {u : Device} (start : Ready u false)
    (r : Rate q) (k : w ∈ Set.Icc (0:ℝ) 1) {I : Type} [Fintype I] (coins : FinDist I)
    (x y : I → Probe) (a : ∀ i, 0 < (x i).1) (b : ∀ i, 0 < (y i).1)
    (d : I → Word → Method) :
    ∑ i, coins.w i * scoreAt q w (prepare u (x i) (fun _ => y i)) (d i) ≤ fixedMax q w := by
  have bound (i : I) :
      coins.w i * scoreAt q w (prepare u (x i) (fun _ => y i)) (d i) ≤
      coins.w i * fixedMax q w :=
    mul_le_mul_of_nonneg_left (fixedBound (SingleGap.neverThird start (a i) _)
      (SingleGap.neverThird start (b i) _) r k _) (coins.nonneg i)
  have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rwa [← Finset.sum_mul,coins.sumEqOne,one_mul] at all

theorem advantage (q w : ℝ) : joint q w - fixedMax q w =
    min ((1-w)*q*(1-2*q)/2) (w*(1-q)*(1-2*q)/4) := by
  unfold joint fixedMax middle direct parity loss
  have subtract (a b c : ℝ) : a - max b c = min (a-b) (a-c) := by
    rcases le_total b c with e|e
    · rw [max_eq_right e,min_eq_right (by linarith)]
    · rw [max_eq_left e,min_eq_left (by linarith)]
  rw [subtract]
  congr 1 <;> ring

theorem strict (l : 0 < q) (h : q < 1/2) (wl : 0 < w) (wh : w < 1) :
    fixedMax q w < joint q w := by
  rw [← sub_pos,advantage]
  have s : 0 < 1-2*q := by linarith
  have t : 0 < 1-q := by linarith
  have v : 0 < 1-w := by linarith
  exact lt_min (by positivity) (by positivity)

theorem exampleValues :
    joint (1/4) (1/2) = 5/8 ∧ fixedMax (1/4) (1/2) = 19/32 := by
  norm_num [joint,fixedMax,middle,direct,parity,loss]

#print axioms complete
#print axioms dedicatedValue
#print axioms endpoints
#print axioms fixedBound
#print axioms feedbackBound
#print axioms randomFixed
#print axioms advantage
#print axioms strict
#print axioms exampleValues

end
end StrategyFrontier
