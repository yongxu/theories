import AgreementLimit
import JointReadout

/-!
# Two fixed probes which preserve all four origins

If their noiseless responses identify the mechanism, the agreement
question necessarily lies on opposite corners of the square of
outputs. The bound for the reference pair therefore holds for *every*
such fixed pair, even with an arbitrary joint binary effect.
-/

namespace FixedPair

open GapProbe ProbeReport AdaptiveTrials WornPaths Restart AgreementLimit
open QubitReport JointReadout TwoQuestions NoisyTrials
noncomputable section

def code (a b : Four) (m : Method) : Word := (get a m,get b m)

private theorem diagonal {a b : Four} (aa : near a) (bb : near b) (sep : Separate a b) :
    (get a .pass = !get a .reverse) ∧ (get b .pass = !get b .reverse) := by
  have apart : code a b .reverse ≠ code a b .hold ∧
      code a b .reverse ≠ code a b .pass ∧ code a b .hold ≠ code a b .pass :=
    ⟨sep.2.1,sep.2.2.1,sep.2.2.2.2.2⟩
  have step (x y z i j k : Bool) (h : x = y ∨ y = z)
      (r : (x,i) ≠ (y,j)) (p : (x,i) ≠ (z,k)) (q : (y,j) ≠ (z,k)) : z = !x := by
    by_cases e : z = x
    · have f : y = x := by rcases h with h|h; exact h.symm; exact h.trans e
      rw [f] at r
      rw [e] at p
      rw [f,e] at q
      cases i <;> cases j <;> cases k <;> simp_all
    · cases z <;> cases x <;> simp_all
  have swap (m n : Method) (e : code a b m ≠ code a b n) :
      code b a m ≠ code b a n := fun c => e (congrArg Prod.swap c)
  exact ⟨step _ _ _ _ _ _ aa apart.1 apart.2.1 apart.2.2,
    step _ _ _ _ _ _ bb (swap _ _ apart.1) (swap _ _ apart.2.1) (swap _ _ apart.2.2)⟩

private theorem remaining (x y : Bool) (w : Word)
    (e : (x,y) ≠ w) (f : w ≠ (!x,!y)) :
    w = (x,!y) ∨ w = (!x,y) := by
  rcases w with ⟨i,j⟩
  revert x y i j
  decide

theorem square {a b : Four} (aa : near a) (bb : near b) (sep : Separate a b) :
    let x := get a .reverse
    let y := get b .reverse
    code a b .pass = (!x,!y) ∧
    (code a b .delay = (x,!y) ∧ code a b .hold = (!x,y) ∨
     code a b .delay = (!x,y) ∧ code a b .hold = (x,!y)) := by
  obtain ⟨l,r⟩ := diagonal aa bb sep
  have corners : code a b .pass = (!get a .reverse,!get b .reverse) := Prod.ext l r
  have d := remaining _ _ (code a b .delay) sep.1
    (fun v => sep.2.2.2.2.1 (v.trans corners.symm))
  have h := remaining _ _ (code a b .hold) sep.2.1
    (fun v => sep.2.2.2.2.2 (v.trans corners.symm))
  refine ⟨corners,?_⟩
  rcases d with d|d <;> rcases h with h|h
  · exact False.elim (sep.2.2.2.1 (d.trans h.symm))
  · exact Or.inl ⟨d,h⟩
  · exact Or.inr ⟨d,h⟩
  · exact False.elim (sep.2.2.2.1 (d.trans h.symm))

def valueAt (q : ℝ) (e : Event) (w : Word) := e (rho q w.1) (rho q w.2)
def rate (q : ℝ) (e : Event) (a b : Four) :=
  (valueAt q e (code a b .reverse) + valueAt q e (code a b .pass) +
    (1-valueAt q e (code a b .delay)) + (1-valueAt q e (code a b .hold)))/4

private theorem eitherRate {a b : Four} (aa : near a) (bb : near b)
    (sep : Separate a b) (q : ℝ) (e : Event) :
    rate q e a b = JointReadout.accuracy q e ∨
      rate q e a b = 1 - JointReadout.accuracy q e := by
  obtain ⟨k,w⟩ := square aa bb sep
  have r : code a b .reverse = (get a .reverse,get b .reverse) := rfl
  unfold rate
  rcases w with ⟨s,t⟩|⟨s,t⟩ <;> rw [r,k,s,t] <;>
    cases get a .reverse <;> cases get b .reverse <;>
    simp only [valueAt,JointReadout.accuracy,Bool.not_false,Bool.not_true,true_or]
  all_goals first | (left; ring1) | (right; ring1)

private theorem flip (q : ℝ) {e : Event} (ok : PhysicalRange e) :
    1 - JointReadout.accuracy q e ≤ parity q := by
  rw [JointReadout.exact]
  have lo : -2 ≤ e (basis false) (basis false) + e (basis true) (basis true) -
      e (basis false) (basis true) - e (basis true) (basis false) := by
    linarith only [(ok false false).1,(ok true true).1,(ok false true).2,(ok true false).2]
  unfold parity
  linarith only [mul_le_mul_of_nonneg_left lo (sq_nonneg (1-2*q))]

theorem bound {a b : Four} (aa : near a) (bb : near b) (sep : Separate a b)
    (q : ℝ) {e : Event} (ok : PhysicalRange e) : rate q e a b ≤ parity q := by
  rcases eitherRate aa bb sep q e with h|h
  · rw [h]; exact JointReadout.optimum _ ok
  · rw [h]; exact flip _ ok

/-- Read both carriers after the last experiment. The later question
is agreement under the original two reference preparations. -/
theorem gap {u : Device} (start : Ready u false) {x y : Probe}
    (a : 0 < x.1) (b : 0 < y.1) (all : Tests u x (fun _ => y))
    {q : ℝ} (lo : 0 < q) (hi : q < 1/2) {e : Event} (ok : PhysicalRange e) :
    rate q e (column u x.1 x.2) (column u y.1 y.2) < best q responsive .agree := by
  have sep := needed all
  have gt := (crossed lo hi).2.1
  rw [(four ⟨lo.le,hi.le⟩).2.2.2] at gt
  exact (bound (SingleGap.neverThird start a _) (SingleGap.neverThird start b _)
    sep q ok).trans_lt gt

#print axioms square
#print axioms bound
#print axioms gap

end
end FixedPair
