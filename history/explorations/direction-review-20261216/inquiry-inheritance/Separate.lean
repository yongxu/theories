import Transfer

/-!
# One side of the file cannot distinguish alignment from erasure

Both witnesses see the same outcome. Each keeps its own private input.
Given everything before applying two independent fair signs to the two
inputs, reversing either sign negates both phase vectors. The signs apply
to fresh settings on each trial. Mix the two preparations classically
and perform one POVM, with no access to its hidden mixture label.
-/
namespace Separate
open ContactEcho LateRead EchoPrediction Dao.Analysis.Probability
noncomputable section

structure Encounter where
  u : Phase
  v : Phase
  rate : Retention
  share : Set.Icc (0:ℝ) 1

def turn (s : Bool) (u : Phase) := if s then u else opp u

variable {Y : Type} [Fintype Y]

def read (w : Encounter) (M : Fixed Y) (joint : Bool) : FinDist Y where
  w i := w.share.val * Ternary.law w.rate.k M (turn joint w.u) i +
    (1-w.share.val) * Ternary.law w.rate.k M (turn joint w.v) i
  nonneg i := add_nonneg
    (mul_nonneg w.share.property.1 (LateRead.nonneg _ (M.psd i) _ w.rate.low w.rate.high))
    (mul_nonneg (sub_nonneg.mpr w.share.property.2)
      (LateRead.nonneg _ (M.psd i) _ w.rate.low w.rate.high))
  sumEqOne := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,Ternary.law,totalProb]
    ring

/-- Each private sign may be known to its holder. The hidden partner's
sign is still a fresh fair coin. This works for every finite POVM, not
only the ternary meter. -/
theorem oneFile (w : Encounter) (M : Fixed Y) (own : Bool) (i : Y) :
    ((read w M (own == false)).w i + (read w M (own == true)).w i)/2 =
      a (M.E i) := by
  cases own <;> simp [read,turn,Ternary.law,probForm,dot,opp] <;> ring

/-- Along a given observed path the chosen measurements may vary. The
condition is that each unobserved sign remains fair conditional on that
past and current setting. This is the likelihood of the outcomes along
the path. Any extra public fields must themselves have the same law. -/
def path : List (Encounter × Fixed Y × Bool × Y) → ℝ
  | [] => 1
  | (w,M,b,i) :: rest =>
    (((read w M (b == false)).w i + (read w M (b == true)).w i)/2) * path rest

def erased (items : List (Fixed Y × Y)) :=
  (items.map fun item => a (item.1.E item.2)).prod

theorem sameFiles (items : List (Encounter × Fixed Y × Bool × Y)) :
    path items = erased (items.map fun it => (it.2.1,it.2.2.2)) := by
  induction items with
  | nil => simp [erased,path]
  | cons h t ih =>
    obtain ⟨w,M,b,i⟩ := h
    rw [path,oneFile,ih]
    simp [erased]

def coord (w : Encounter) (b : Bool) (f : Phase → ℝ) :=
  w.rate.k * (w.share.val * f (turn b w.u) + (1-w.share.val)*f (turn b w.v))

private theorem single (k : ℝ) (p : Phase) (i : Fin 3) :
    Ternary.law k Ternary.meter p i = Ternary.code (k*p.x) (k*p.y) i := by
  obtain ⟨h,j,l⟩ := Ternary.table k p
  fin_cases i <;> norm_num [Ternary.code] <;> assumption

theorem both (w : Encounter) (b : Bool) (i : Fin 3) :
    (read w Ternary.meter b).w i = Ternary.code (coord w b Phase.x) (coord w b Phase.y) i := by
  simp only [read,single,coord]
  fin_cases i <;> norm_num [Ternary.code] <;> ring

/-- Analyst and learner can score the same frozen vector. The analyst
uses the means, the learner sees only the single measured outcome i. -/
def gain (u v X Y₀ : ℝ) := 2*(u*X + v*Y₀) - (u^2+v^2)

theorem observed (w : Encounter) (b : Bool) (u v : ℝ) :
    (∑ i, (read w Ternary.meter b).w i * gain u v (Samples.dx i) (Samples.dy i)) =
    gain u v (coord w b Phase.x) (coord w b Phase.y) := by
  let p := read w Ternary.meter b
  obtain ⟨hx,hy,_⟩ := Samples.moments p _ _ (both w b)
  calc
    _ = 2 * (u * (∑ i, p.w i * Samples.dx i) + v * (∑ i, p.w i * Samples.dy i))
        - (u^2+v^2) * ∑ i,p.w i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold gain p
      ring
    _ = _ := by rw [hx,hy,p.sumEqOne]; unfold gain; ring

theorem actualBest (w : Encounter) (b : Bool) (u v : ℝ) :
    let X := coord w b Phase.x
    let Y₀ := coord w b Phase.y
    (∑ i, (read w Ternary.meter b).w i * gain u v (Samples.dx i) (Samples.dy i)) =
      X^2 + Y₀^2 - Samples.sqError X Y₀ u v := by
  dsimp only
  rw [observed]
  unfold gain Samples.sqError
  ring

/-- Without the partner, conditional on one's own reading, even an
oracle fixed action has no positive value for the next fresh hidden sign.
The prediction must precede the current outcome. -/
theorem alone (w : Encounter) (own : Bool) (u v : ℝ) :
    (gain u v (coord w (own == true) Phase.x) (coord w (own == true) Phase.y) +
     gain u v (coord w (own == false) Phase.x) (coord w (own == false) Phase.y))/2 =
    -(u^2+v^2) := by
  cases own <;> simp [gain,coord,turn,opp] <;> ring

/-- A fixed horizontal projective read has exactly the same law under
reflection of the vertical component, even with both records aligned. -/
def reflect (p : Phase) : Phase := ⟨p.x,-p.y,by nlinarith [p.circle]⟩

theorem horizontalBlind (w : Encounter) (b : Bool) :
    read w (project horizontal) b =
      read {w with u := reflect w.u, v := reflect w.v} (project horizontal) b := by
  apply FinDist.ext
  intro i
  cases b <;> cases i <;> simp [read,turn,Ternary.law,axisProb,opp,horizontal,reflect]

theorem mirrorCeiling (X Y₀ u v : ℝ) :
    (gain u v X Y₀ + gain u v X (-Y₀))/2 ≤ X^2 := by
  unfold gain
  nlinarith [sq_nonneg (X-u), sq_nonneg v]

end
#print axioms oneFile
#print axioms sameFiles
#print axioms both
#print axioms observed
#print axioms actualBest
#print axioms alone
#print axioms horizontalBlind
#print axioms mirrorCeiling
end Separate
