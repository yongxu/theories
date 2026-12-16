import SelectiveRead
import EchoPrediction

/-!
# A single fixed question with three outcomes

Use the *existing* conclusive/undecided meter for ports 2 and 3, held
fixed even for other sources. Its law, not a draw from its law, contains
both posterior coordinates of the equatorial family. The old vocabulary
algorithm can therefore learn against this one question for all finite
later measurements. A fixed binary POVM cannot do so at positive retention.
The restriction is on one fixed measurement, not on coding or variable
questions, and not on experiments with multiple input copies.
-/

namespace Ternary
open AfterLoss ContactEcho ContactRepair LateRead SelectiveRead
open Dao.Analysis.Probability EchoPrediction LearnedWords InformationGap
noncomputable section

def meter := SelectiveRead.three .twoThree
def law {Y : Type} [Fintype Y] (k : ℝ) (M : Fixed Y) (v : Phase) :=
  fun i => prob k (M.E i) v

private theorem scale (c k : ℝ) (u v : Phase) :
    prob k (scaled c u) v = c*((1 + k*(u.x*v.x + u.y*v.y))/2) := by
  have value (s : BitState) : mass (scaled c u) s = c * born u s := by
    simp [mass,scaled,born,Matrix.trace_smul]
  rw [prob,recovered,ContactEcho.erased,value,value,readSource,readBath]
  ring

theorem table (k : ℝ) (v : Phase) :
    law k meter v 0 = (5 + 3*(k*v.x) + 4*(k*v.y))/16 ∧
    law k meter v 1 = (5 + 3*(k*v.x) - 4*(k*v.y))/16 ∧
    law k meter v 2 = 3*(1-k*v.x)/8 := by
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [Matrix.cons_val_two,law,meter,three,effects,scale,beforeLoss,mark,alone,cause,Pair.left,Pair.right,
      SelectiveRead.c,mid,opp] <;> ring

/-- Any two possible sources with the same answer to this question have
identical laws for every finite measurement of the second system. -/
theorem enough (k l : ℝ) (u v : Phase)
    (same : law k meter u = law l meter v) {Y : Type} [Fintype Y] (M : Fixed Y) :
    law k M u = law l M v := by
  obtain ⟨a,b,_⟩ := table k u
  obtain ⟨d,e,_⟩ := table l v
  rw [same] at a b
  have ex : k*u.x = l*v.x := by linarith
  have ey : k*u.y = l*v.y := by linarith
  funext i
  unfold law
  rw [probForm,probForm]
  unfold dot
  rw [mul_add, mul_add l, mul_left_comm k, mul_left_comm k,
    mul_left_comm l, mul_left_comm l, ex,ey]

private theorem across (E : Effect) : ∃ v : Phase, dot E v = 0 := by
  let d := Real.sqrt ((x E)^2+(y E)^2)
  have ds : d^2=(x E)^2+(y E)^2 := Real.sq_sqrt (by positivity)
  by_cases h : d = 0
  · have hx : x E = 0 := by
      rw [h] at ds
      nlinarith [sq_nonneg (y E)]
    exact ⟨horizontal,by simp [dot,horizontal,hx]⟩
  · refine ⟨⟨y E/d,-x E/d,?_⟩,?_⟩
    · field_simp
      nlinarith
    · change x E*(y E/d)+y E*(-x E/d) = 0
      ring

/-- Even the exact distribution of an arbitrary binary measurement has
a blind diameter. -/
theorem blind (M : Fixed Bool) :
    ∃ u : Phase, ∀ k : ℝ, law k M u = law k M (opp u) := by
  obtain ⟨u,h⟩ := across (M.E true)
  refine ⟨u,fun k => ?_⟩
  have e : law k M u true = law k M (opp u) true := by
    have op : dot (M.E true) (opp u) = -dot (M.E true) u := by
      unfold dot opp
      dsimp
      ring
    simp [law,probForm,op,h]
  have full (v : Phase) : law k M v true + law k M v false = 1 := by
    simpa only [Fintype.sum_bool,law] using totalProb M k v
  funext i
  cases i
  · linarith only [full u,full (opp u),e]
  · exact e

def excess (p q : Fin 3 → ℝ) := ∑ i, (p i - q i)^2

/-- The squared error on probabilities is the excess Brier loss over
knowing the distribution, for forecasts of a one-hot observation. -/
theorem regret (p q : Fin 3 → ℝ) (mass : ∑ i, q i = 1) :
    (∑ i, q i * (∑ j, (p j - if j=i then 1 else 0)^2)) -
    (∑ i, q i * (∑ j, (q j - if j=i then 1 else 0)^2)) = excess p q := by
  unfold excess
  norm_num [Fin.sum_univ_three] at mass ⊢
  simp only [show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide, if_false]
  rw [show q 2 = 1 - q 0 - q 1 by linarith]
  ring

/-- Equal prior weights on the two hidden antipodes. Law-level predictions
may be any real vectors. The bound is attained on the vertical diameter. -/
theorem price (u : Phase) (k : ℝ) (p : Fin 3 → ℝ) :
    (excess p (law k meter u) + excess p (law k meter (opp u)))/2 =
      k^2/8 + (11/128)*(k*u.x)^2 +
      (p 0-5/16)^2 + (p 1-5/16)^2 + (p 2-3/8)^2 := by
  obtain ⟨a,b,c⟩ := table k u
  obtain ⟨d,e,f⟩ := table k (opp u)
  simp only [excess,Fin.sum_univ_three,a,b,c,d,e,f]
  simp only [opp]
  have h := congrArg (fun z => k^2*z/8) u.circle
  dsimp at h
  linarith only [h]

theorem fixedBitLoss (M : Fixed Bool) (k : ℝ)
    (read : (Bool → ℝ) → Fin 3 → ℝ) :
    ∃ u : Phase,
      (excess (read (law k M u)) (law k meter u) +
       excess (read (law k M (opp u))) (law k meter (opp u)))/2 ≥ k^2/8 := by
  obtain ⟨u,h⟩ := blind M
  refine ⟨u,?_⟩
  rw [← h k,price]
  linarith only [sq_nonneg (k*u.x),sq_nonneg (read (law k M u) 0-5/16),
    sq_nonneg (read (law k M u) 1-5/16),sq_nonneg (read (law k M u) 2-3/8)]

theorem noDecoder (M : Fixed Bool) (k : ℝ) (pos : 0 < k) :
    ¬∃ read : (Bool → ℝ) → Fin 3 → ℝ, ∀ u, read (law k M u) = law k meter u := by
  rintro ⟨read,ok⟩
  obtain ⟨u,h⟩ := fixedBitLoss M k read
  rw [ok,ok] at h
  simp [excess] at h
  nlinarith [sq_pos_of_pos pos]

theorem erasedAll {Y : Type} [Fintype Y] (M : Fixed Y) (u v : Phase) :
    law 0 M u = law 0 M v := by
  funext i
  simp [law,probForm]

def code (u v : ℝ) : Fin 3 → ℝ :=
  ![(5 + 3*u + 4*v)/16,(5 + 3*u - 4*v)/16,3*(1-u)/8]

private theorem affine (u v : ℝ) (i : Fin 3) :
    a (meter.E i) + x (meter.E i)*u + y (meter.E i)*v = code u v i := by
  let E := meter.E i
  have atPhase (k : ℝ) (p : Phase) : prob k E p = code (k*p.x) (k*p.y) i := by
    change law k meter p i = _
    obtain ⟨a,b,c⟩ := table k p
    fin_cases i <;> norm_num [code] <;> assumption
  have h0 := atPhase 0 horizontal
  have h1 := atPhase 1 horizontal
  have h2 := atPhase 1 vertical
  simp only [probForm,dot,horizontal,vertical,zero_mul,mul_zero,one_mul,mul_one,
    zero_add,add_zero] at h0 h1 h2
  calc
    _ = (1-u-v)*a E + u*(a E + x E) + v*(a E + y E) := by unfold E; ring
    _ = (1-u-v)*code 0 0 i + u*code 1 0 i + v*code 0 1 i := by rw [h1,h2,h0]
    _ = _ := by fin_cases i <;> norm_num [code] <;> ring

variable {I R Y : Type} [Fintype I] [Fintype R] [Fintype Y]
  (μ : FinDist I) (prep : I → Phase) (K : FinKernel I R) (s : Retention)

/-- The same meter predicts the scaled *posterior* mean of each axis
for any prior and any finite record channel on this source family. -/
theorem coordinates (r : R) (i : Fin 3) :
    (predict μ prep K s meter r).w i =
    code (mean μ prep K s Phase.x r) (mean μ prep K s Phase.y r) i := by
  rw [linear,affine]

theorem recover (r : R) :
    let p := (predict μ prep K s meter r).w
    mean μ prep K s Phase.x r = 1 - 8*p 2/3 ∧
    mean μ prep K s Phase.y r = 2*(p 0-p 1) := by
  dsimp only
  simp only [coordinates]
  constructor <;> norm_num [code,Matrix.cons_val_two] <;> ring

theorem predictsAll (r t : R) (agree : predict μ prep K s meter r = predict μ prep K s meter t)
    (M : Fixed Y) : predict μ prep K s M r = predict μ prep K s M t := by
  obtain ⟨a,b⟩ := recover μ prep K s r
  obtain ⟨d,e⟩ := recover μ prep K s t
  rw [agree] at a b
  exact FinDist.ext fun z => by rw [linear,linear,a,b,d,e]

def task : Unit → FinKernel R (Fin 3) := fun _ => predict μ prep K s meter

theorem lessonsIff (v : Vocabulary R) :
    Adequate (pushKernel K μ) (task μ prep K s) v ↔
      Adequate (pushKernel K μ) (tests μ prep K s) v := by
  constructor
  · intro h i j hi hj eq b
    exact predictsAll μ prep K s i j (h i j hi hj eq ()) (project (EchoPrediction.axis b))
  · intro h i j hi hj eq _
    exact sufficient μ prep K s i j (h i j hi hj eq) meter

/-- The older gap is conditional relative entropy, not a surrogate score. -/
theorem complete (v : Vocabulary R) :
    Adequate (pushKernel K μ) (task μ prep K s) v ↔
    ∀ (Z : Type) [Fintype Z] (M : Fixed Z),
      gap (pushKernel K μ) (predict μ prep K s M) (speak v) = 0 :=
  (lessonsIff μ prep K s v).trans (allQuestions μ prep K s v)

/-- The single test gives actual old-style clash refinements and a word
that works for every later finite question. Exact laws are available to
the refinement relation. This is not a finite-sample identification claim. -/
theorem train (u : Vocabulary R) :
    ∃ n v, Lessons (pushKernel K μ) (task μ prep K s) u n v ∧
      ∀ (Z : Type) [Fintype Z] (M : Fixed Z),
        gap (pushKernel K μ) (predict μ prep K s M) (speak v) = 0 := by
  obtain ⟨n,v,path,done⟩ := finish (pushKernel K μ) (task μ prep K s) u
  exact ⟨n,v,path,(complete μ prep K s v).mp done⟩

theorem actions (v : Vocabulary R)
    (ok : Adequate (pushKernel K μ) (task μ prep K s) v)
    (M : Fixed Y) {A : Type} [Fintype A] [Nonempty A] (reward : FinDist Y → A → ℝ) :
    ∃ d : v.Word → A, ∀ r, 0 < (pushKernel K μ).w r → ∀ a,
      reward (predict μ prep K s M r) a ≤ reward (predict μ prep K s M r) (d (v.say r)) :=
  laterAction μ prep K s v ((lessonsIff μ prep K s v).mp ok) M reward

end
#print axioms table
#print axioms enough
#print axioms blind
#print axioms regret
#print axioms price
#print axioms fixedBitLoss
#print axioms noDecoder
#print axioms erasedAll
#print axioms coordinates
#print axioms recover
#print axioms predictsAll
#print axioms lessonsIff
#print axioms complete
#print axioms train
#print axioms actions
end Ternary
