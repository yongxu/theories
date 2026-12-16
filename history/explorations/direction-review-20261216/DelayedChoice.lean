import MissingCorner
import StrategyFrontier

/-!
# Can two preselected quantum carriers wait for the reader's question?

Take q = 1/4 and put equal probability on each of the two questions.
Keep the carriers until the question is known, then allow *different*
joint measurements for identification and agreement. Even a relaxation
of this advantage loses to the classical feedback plan. The rational
bounds for the quantum case are sufficient, not claimed sharp.

For agreement we need only these consequences of a binary effect.
Let v_i be the real product ket of word i and E the effect for answering
"no". The real part K_ij of <v_i,E v_j> satisfies the two quadratic
bounds below on all superpositions of three such vectors, since
0 ≤ E ≤ I. Its diagonal gives the actual probabilities of "no".
-/

namespace DelayedChoice

open NoisyTrials ProbeReport AdaptiveTrials GapProbe FixedPair MissingCorner
open QubitReport AgreementLimit WornPaths Restart Dao.Analysis.Probability

noncomputable section

def s := Real.sqrt 3 / 2
def overlap (x y : Bool) := if x = y then (1:ℝ) else s
def gram (x y : Word) := overlap x.1 y.1 * overlap x.2 y.2

theorem squareS : s^2 = 3/4 := by
  unfold s
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem inner (x y : Bool) :
    ∑ i, (ket (1/4) x i).re * (ket (1/4) y i).re = overlap x y := by
  have a : Real.sqrt (1/4) = 1/2 := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
    norm_num
  have b : Real.sqrt (1-1/4) = s := by
    rw [show (1:ℝ)-1/4 = 3/4 by norm_num,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
    norm_num [s]
  cases x <;> cases y <;>
    simp only [Fintype.sum_bool,ket,bit,overlap,Complex.ofReal_re,Bool.false_eq_true,
      Bool.true_eq_false,if_true,if_false,a,b] <;> linarith only [squareS]

def amplitude (x i : Word) := (ket (1/4) x.1 i.1).re * (ket (1/4) x.2 i.2).re

theorem product (x y : Word) :
    ∑ i, amplitude x i * amplitude y i = gram x y := by
  unfold gram
  rw [← inner,← inner,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold amplitude
  ring

def form (K : Word → Word → ℝ) (x y z : Word) (a b c : ℝ) :=
  a^2*K x x + b^2*K y y + c^2*K z z + 2*a*b*K x y + 2*a*c*K x z + 2*b*c*K y z

structure Test (e : Event) where
  K : Word → Word → ℝ
  diag : ∀ x, K x x = 1-valueAt (1/4) e x
  positive : ∀ x y z a b c, 0 ≤ form K x y z a b c
  below : ∀ x y z a b c, form K x y z a b c ≤ form gram x y z a b c

variable {e : Event}

private theorem same (x : Word) : gram x x = 1 := by simp [gram,overlap]

private theorem closeness (x y : Word) : 3/4 ≤ gram x y := by
  have l : 0 ≤ s := by unfold s; positivity
  have m : 3/4 ≤ s := by nlinarith [squareS]
  unfold gram overlap
  split_ifs <;> nlinarith [squareS]

private theorem pair (f : Test e) (x y : Word) : f.K x x - f.K y y ≤ 2/3 := by
  have a := f.below x y y 1 (-1/2) 0
  have b := f.positive x y y (-1/2) 1 0
  unfold form at a b
  rw [same,same] at a
  linarith only [a,b,closeness x y]

def corner (x y z : Word) := gram x y = s ∧ gram x z = s ∧ gram y z = 3/4

private theorem geometry (x y z : Word) (a : y.1 ≠ z.1) (b : y.2 ≠ z.2)
    (p : x ≠ y) (r : x ≠ z) : corner x y z := by
  have g : (x.1 = y.1 ∧ x.2 = z.2) ∨ (x.1 = z.1 ∧ x.2 = y.2) := by
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases z with ⟨m,n⟩
    revert i j k l m n
    decide
  rcases g with ⟨i,j⟩|⟨i,j⟩ <;> simp [corner,gram,overlap,i,j,a,b,Ne.symm a,Ne.symm b]
  all_goals exact (sq s).symm.trans squareS

/-- Put v = 2x and u = y+z. Bound the difference of their quadratic
forms by evaluating v−c u and u−c v at c=3s/4, and use positivity on
y−z. This avoids any optimization routine. -/
private theorem triangle (f : Test e) (x y z : Word) (h : corner x y z) :
    2*f.K x x - f.K y y - f.K z z ≤ 125/148 := by
  let c := 3*s/4
  have k : c^2 = 27/64 := by unfold c; linarith only [squareS]
  have m : c*s = 9/16 := by unfold c; linarith only [squareS]
  have a := f.below x y z 2 (-c) (-c)
  have b := f.positive x y z (-2*c) 1 1
  have d := f.positive x y z 0 1 (-1)
  unfold form at a b d
  rw [same,same,same,h.1,h.2.1,h.2.2] at a
  linarith only [a,b,d,k,m,congrArg (· * f.K x x) k,congrArg (· * f.K y y) k,
    congrArg (· * f.K z z) k,congrArg (· * f.K y z) k]

private theorem corners (f : Test e) (x y z : Word) (a : y.1 ≠ z.1) (b : y.2 ≠ z.2) :
    2*f.K x x - f.K y y - f.K z z ≤ 125/148 := by
  by_cases p : x = y
  · subst x; linarith only [pair f y z]
  by_cases r : x = z
  · subst x; linarith only [pair f z y]
  exact triangle f _ _ _ (geometry _ _ _ a b p r)

theorem comparison {a b : Four} (x : near a) (y : near b) (f : Test e) :
    rate (1/4) e a b ≤ 421/592 := by
  let r := code a b .reverse
  let p := code a b .pass
  let d := code a b .delay
  let h := code a b .hold
  have alt : h = r ∨ h = p ∨ (r.1 ≠ p.1 ∧ r.2 ≠ p.2) := by
    have l : r.1 = h.1 ∨ h.1 = p.1 := x
    have k : r.2 = h.2 ∨ h.2 = p.2 := y
    have step (i j l : Word) (u : i.1 = j.1 ∨ j.1 = l.1)
        (v : i.2 = j.2 ∨ j.2 = l.2) :
        j = i ∨ j = l ∨ (i.1 ≠ l.1 ∧ i.2 ≠ l.2) := by
      rcases i with ⟨a,b⟩
      rcases j with ⟨c,d⟩
      rcases l with ⟨e,f⟩
      revert a b c d e f
      decide
    exact step r h p l k
  have lim : f.K d d + f.K h h - f.K r r - f.K p p ≤ 125/148 := by
    rcases alt with u|u|⟨l,k⟩
    · rw [u]; linarith only [pair f d p]
    · rw [u]; linarith only [pair f d r]
    · linarith only [corners f h r p l k,corners f d r p l k]
  rw [f.diag,f.diag,f.diag,f.diag] at lim
  unfold rate
  unfold d h r p at lim
  linarith only [lim]

variable {Y : Type} [Fintype Y]

/-- Two *different* measurements, chosen after the question is known. -/
theorem jointBound {a b : Four} (x : near a) (y : near b)
    (z : Protocol (1/4) Y) (more : ∀ i, extra (1/4) (z.event i)) (d : Y → Method)
    (ok : JointReadout.PhysicalRange e) (f : Test e) :
    (identify (1/4) z a b d + rate (1/4) e a b) / 2 ≤ 1471/2368 := by
  have h : Rate (1/4) := by unfold Rate; norm_num
  by_cases sep : Separate a b
  · have i : identify (1/4) z a b d ≤ (1-1/4)^2 :=
      QubitReport.bound h z (fun j => get a (d j)) (fun j => get b (d j))
    have j := FixedPair.bound x y sep (1/4) ok
    unfold TwoQuestions.parity at j
    linarith only [i,j]
  · linarith only [deficit h z more sep d,comparison x y f]

theorem physical {u : Device} (start : Ready u false) {x y : Probe}
    (a : 0 < x.1) (b : 0 < y.1)
    (z : Protocol (1/4) Y) (more : ∀ i, extra (1/4) (z.event i)) (d : Y → Method)
    (ok : JointReadout.PhysicalRange e) (f : Test e) :
    let l := column u x.1 x.2
    let r := column u y.1 y.2
    (identify (1/4) z l r d + rate (1/4) e l r) / 2 + 9/2368 ≤
      StrategyFrontier.scoreAt (1/4) (1/2) responsive usingFeedback := by
  rw [(StrategyFrontier.endpoints (by unfold Rate; norm_num : Rate (1/4)) (1/2)).2,
    StrategyFrontier.exampleValues.1]
  have above := jointBound (SingleGap.neverThird start a x.2)
    (SingleGap.neverThird start b y.2) z more d ok f
  dsimp only
  linarith only [above]

#print axioms product
#print axioms comparison
#print axioms jointBound
#print axioms physical

end
end DelayedChoice
