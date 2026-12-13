import Ternary

/-!
# A single binary projective question chosen for a finite posterior table

For N = 1 + binom(|R|,2), one of the N directions (N,m), 0 ≤ m < N,
separates the scaled posterior coordinates on this table. The full
conditional probability of one outcome then determines the law of
every later finite POVM in this model. We also bound the distortion.

The meter is selected *after* specifying the table and *before* seeing
the record or learning a vocabulary. Comparisons of exact real numbers
are assumed. This does not identify a distribution from a single shot.
-/

namespace Tuned
open ContactEcho LateRead Dao.Analysis.Probability
open EchoPrediction LearnedWords InformationGap
noncomputable section

/-- Number of candidate axes for n records, including unused records. -/
def trials (n : ℕ) := n.choose 2 + 1

private theorem oneBad {z w : ℝ} {i j : ℕ}
    (a : 2 * |z + i*w| < |w|) (b : 2 * |z + j*w| < |w|) : i = j := by
  by_contra ne
  have wide : (1 : ℝ) ≤ |(i:ℝ) - j| := by
    rcases lt_or_gt_of_ne ne with h | h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact le_trans (by linarith : (1 : ℝ) ≤ -((i:ℝ) - j)) (neg_le_abs _)
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact le_trans (by linarith : (1 : ℝ) ≤ (i:ℝ) - j) (le_abs_self _)
  have h := mul_le_mul_of_nonneg_right wide (abs_nonneg w)
  rw [one_mul, ← abs_mul, show ((i:ℝ)-j)*w = (z+i*w)-(z+j*w) by ring] at h
  linarith only [h, abs_sub (z+i*w) (z+j*w), a, b]

variable {R : Type} [Fintype R]

/-- At most one bad integer for each *unordered* pair. In particular the
finite search does not divide by a possibly vanishing ordinate difference. -/
theorem grid (X Y : R → ℝ) :
    ∃ m : Fin (trials (Fintype.card R)), ∀ r t,
      |Y r - Y t| ≤ 2 * |X r - X t + m.val * (Y r - Y t)| := by
  classical
  by_contra! no
  choose i j bad using no
  let N := trials (Fintype.card R)
  let f : Fin N × Bool → R × R :=
    fun b => if b.2 then (i b.1, j b.1) else (j b.1, i b.1)
  have distinct (m : Fin N) : i m ≠ j m := by
    intro h
    have := bad m
    simp [h] at this
  have both (b : Fin N × Bool) :
      2 * |X (f b).1 - X (f b).2 + b.1.val * (Y (f b).1 - Y (f b).2)| <
        |Y (f b).1 - Y (f b).2| := by
    rcases b with ⟨m,_|_⟩
    · change 2 * |X (j m) - X (i m) + m.val * (Y (j m) - Y (i m))| < |Y (j m) - Y (i m)|
      rw [show X (j m) - X (i m) + m.val * (Y (j m) - Y (i m)) =
          -(X (i m) - X (j m) + m.val * (Y (i m) - Y (j m))) by ring,
        abs_neg,abs_sub_comm (Y (j m))]
      exact bad m
    · exact bad m
  have inj : Function.Injective f := by
    intro b c same
    have h := both b
    rw [same] at h
    have eq : b.1 = c.1 := Fin.ext (oneBad h (both c))
    rcases b with ⟨k,p⟩
    rcases c with ⟨l,q⟩
    change k = l at eq
    subst l
    cases p <;> cases q
    · rfl
    · exact False.elim (distinct k (congrArg Prod.fst same.symm))
    · exact False.elim (distinct k (congrArg Prod.fst same))
    · rfl
  have into : Set.MapsTo f (Finset.univ : Finset (Fin N × Bool))
      (Finset.univ : Finset R).offDiag := by
    rintro ⟨m,_|_⟩ _
    · exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,(distinct m).symm⟩
    · exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,distinct m⟩
  have bound := Finset.card_le_card_of_injOn f into inj.injOn
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Finset.offDiag_card,Finset.card_univ] at bound
  unfold N trials at bound
  rw [Nat.choose_two_right,Nat.mul_sub,mul_one] at bound
  omega

def norm {n : ℕ} (m : Fin n) : ℝ := Real.sqrt ((n:ℝ)^2 + (m.val:ℝ)^2)

private theorem normPos {n : ℕ} (m : Fin n) : 0 < norm m := by
  have h : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt m.isLt
  unfold norm
  positivity

def direction {n : ℕ} (m : Fin n) : Phase :=
  ⟨n / norm m,m.val / norm m,by
    have pos := normPos m
    have h : (norm m)^2 = (n:ℝ)^2 + (m.val:ℝ)^2 := Real.sq_sqrt (by positivity)
    field_simp
    nlinarith⟩

variable {I : Type} [Fintype I]
  (μ : FinDist I) (prep : I → Phase) (K : FinKernel I R) (s : Retention)

/-- One real probability, including the old posterior convention off support. -/
theorem probability (v : Phase) (r : R) :
    (predict μ prep K s (project v) r).w true =
      (1 + (v.x * mean μ prep K s Phase.x r + v.y * mean μ prep K s Phase.y r))/2 := by
  simp only [predict,posterior,pushKernel,readout,axisProb,if_true,mean,
    mul_div_assoc',mul_add,mul_one,← Finset.sum_div,Finset.sum_add_distrib,FinDist.sumEqOne]
  simp only [Finset.mul_sum]
  congr 3 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem distortion {n : ℕ} (m : Fin n) (z w p : ℝ)
    (margin : |w| ≤ 2 * |(n:ℝ)*z + m.val*w|)
    (scale : 2 * norm m * p = (n:ℝ)*z + m.val*w) :
    Real.sqrt (z^2 + w^2) ≤ 8 * n * |p| := by
  let L := (n:ℝ)*z + m.val*w
  have positive : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt m.isLt
  have next : (m.val:ℝ) + 1 ≤ n := by exact_mod_cast m.isLt
  have horiz : |z| ≤ 2 * |L| := by
    apply le_of_mul_le_mul_left _ positive
    calc
      (n:ℝ)*|z| = |L - m.val*w| := by
        rw [show L - m.val*w = n*z by unfold L; ring, abs_mul, abs_of_pos positive]
      _ ≤ |L| + |(m.val:ℝ)*w| := abs_sub _ _
      _ ≤ |L| + m.val * (2 * |L|) := by
        rw [abs_mul,Nat.abs_cast]
        exact add_le_add_right (mul_le_mul_of_nonneg_left margin (by positivity)) _
      _ ≤ n * (2 * |L|) := by
        linarith only [abs_nonneg L,mul_le_mul_of_nonneg_right next (abs_nonneg L)]
  have coord (v : ℝ) (h : |v| ≤ 2 * |L|) : v^2 ≤ 4*L^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg v) h 2
    rwa [sq_abs,mul_pow,sq_abs,show (2:ℝ)^2 = 4 by norm_num] at hh
  have wide : (norm m)^2 ≤ 2 * (n:ℝ)^2 := by
    unfold norm
    rw [Real.sq_sqrt (by positivity)]
    have u : (m.val:ℝ) ≤ n := by linarith
    linarith only [pow_le_pow_left₀ (by positivity) u 2]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    z^2 + w^2 ≤ 8 * L^2 := by linarith only [coord z horiz,coord w margin]
    _ = 32 * (norm m)^2 * p^2 := by unfold L; rw [← scale]; ring
    _ ≤ 32 * (2 * (n:ℝ)^2) * p^2 := by gcongr
    _ = (8 * n * |p|)^2 := by rw [mul_pow,sq_abs]; ring

/-- The table-dependent axis has a quantitative inverse on the *entire*
given table, irrespective of collisions among the original records. -/
def Stable (m : Fin (trials (Fintype.card R))) : Prop :=
  ∀ r t : R,
    Real.sqrt ((mean μ prep K s Phase.x r - mean μ prep K s Phase.x t)^2 +
      (mean μ prep K s Phase.y r - mean μ prep K s Phase.y t)^2) ≤
      8 * trials (Fintype.card R) *
        |(predict μ prep K s (project (direction m)) r).w true -
         (predict μ prep K s (project (direction m)) t).w true|

/-- One axis works at each retention, provided K and the preparation
table stay fixed. Each comparison uses the *same* retention on both rows.
A retention change may still require learning a new decoder. -/
theorem acrossRetention : ∃ m, ∀ s : Retention, Stable μ prep K s m := by
  let N := trials (Fintype.card R)
  let X := fun r => ∑ i, (sources μ K r).w i * (prep i).x
  let Y := fun r => ∑ i, (sources μ K r).w i * (prep i).y
  obtain ⟨m,h⟩ := grid (fun r => (N:ℝ) * X r) Y
  refine ⟨m,fun s r t => distortion m _ _ _ ?_ ?_⟩
  · have scaled := mul_le_mul_of_nonneg_left (h r t) (abs_nonneg s.k)
    rw [mul_left_comm |s.k| 2, ← abs_mul, ← abs_mul] at scaled
    rw [show s.k * (Y r - Y t) = s.k * Y r - s.k * Y t by ring,
      show s.k * (N * X r - N * X t + m.val * (Y r - Y t)) =
        N * (s.k * X r - s.k * X t) + m.val * (s.k * Y r - s.k * Y t) by ring] at scaled
    exact scaled
  · rw [probability, probability]
    simp only [direction]
    have pos := normPos m
    field_simp
    ring

theorem select : ∃ m, Stable μ prep K s m := by
  obtain ⟨m,all⟩ := acrossRetention μ prep K
  exact ⟨m,all s⟩

/-- Equality of the selected probability determines every finite later
measurement, with no assumption that the effects commute. -/
theorem predictsAll {m} (ok : Stable μ prep K s m) (r t : R)
    (same : (predict μ prep K s (project (direction m)) r).w true =
      (predict μ prep K s (project (direction m)) t).w true)
    {Y : Type} [Fintype Y] (M : Fixed Y) :
    predict μ prep K s M r = predict μ prep K s M t := by
  have h := ok r t
  rw [same,sub_self,abs_zero,mul_zero] at h
  have h' := (Real.sqrt_le_iff.mp h).2
  have hx : mean μ prep K s Phase.x r = mean μ prep K s Phase.x t := by
    nlinarith [sq_nonneg (mean μ prep K s Phase.y r - mean μ prep K s Phase.y t)]
  have hy : mean μ prep K s Phase.y r = mean μ prep K s Phase.y t := by
    nlinarith [sq_nonneg (mean μ prep K s Phase.x r - mean μ prep K s Phase.x t)]
  exact FinDist.ext fun z => by rw [linear,linear,hx,hy]

def task (m : Fin (trials (Fintype.card R))) : Unit → FinKernel R Bool :=
  fun _ => predict μ prep K s (project (direction m))

theorem complete {m} (ok : Stable μ prep K s m) (v : Vocabulary R) :
    Adequate (pushKernel K μ) (task μ prep K s m) v ↔
      ∀ (Y : Type) [Fintype Y] (M : Fixed Y),
        gap (pushKernel K μ) (predict μ prep K s M) (speak v) = 0 := by
  refine Iff.trans ?_ (allQuestions μ prep K s v)
  constructor
  · intro h i j hi hj eq b
    have same := congrArg (fun p : FinDist Bool => p.w true) (h i j hi hj eq ())
    exact predictsAll μ prep K s ok i j same (project (axis b))
  · intro h i j hi hj eq _
    exact sufficient μ prep K s i j (h i j hi hj eq) (project (direction m))

/-- The meter can be fixed independently of the initial vocabulary.
Lessons still use exact probability comparisons on positive-mass records. -/
theorem train :
    ∃ m, Stable μ prep K s m ∧ ∀ u : Vocabulary R,
      ∃ n v, Lessons (pushKernel K μ) (task μ prep K s m) u n v ∧
        ∀ (Y : Type) [Fintype Y] (M : Fixed Y),
          gap (pushKernel K μ) (predict μ prep K s M) (speak v) = 0 := by
  obtain ⟨m,ok⟩ := select μ prep K s
  refine ⟨m,ok,fun u => ?_⟩
  obtain ⟨n,v,path,done⟩ := finish (pushKernel K μ) (task μ prep K s m) u
  exact ⟨n,v,path,(complete μ prep K s ok v).mp done⟩

/-! Reverse the order of quantifiers. The table may now respond to a
fixed binary meter. Even two records suffice to invalidate its lessons. -/

def fair : FinDist Bool where
  w _ := 1 / 2
  nonneg _ := by norm_num
  sumEqOne := by norm_num [Fintype.sum_bool]

def labels : FinKernel Bool Bool := fun b => diracDist b

def single : Vocabulary Bool := ⟨Unit,inferInstance,fun _ => ()⟩

private theorem announced (src : Bool → Phase) {Y : Type} [Fintype Y] (M : Fixed Y)
    (b : Bool) :
    predict fair src labels s M b = readout src s M b := by
  apply posteriorOfPreserved _ _ _ _ (x := b) (by norm_num [fair])
    (by simp [labels,diracDist])
  intro y i j _ hi _ hj
  have ei : y = i := by by_contra ne; simp [labels,diracDist,ne] at hi
  have ej : y = j := by by_contra ne; simp [labels,diracDist,ne] at hj
  rw [← ei,← ej]

/-- The label is supplied as a classical record. The two preparations are
antipodes chosen *after* M. With the one-word vocabulary M has no clash
to teach, yet the fixed three-outcome question still loses information. -/
theorem fixedFails (keep : 0 < s.k) (M : Fixed Bool) :
    ∃ src : Bool → Phase,
      Adequate (pushKernel labels fair) (fun _ : Unit => predict fair src labels s M) single ∧
      0 < gap (pushKernel labels fair) (predict fair src labels s Ternary.meter) (speak single) := by
  obtain ⟨v,blind⟩ := Ternary.blind M
  let src : Bool → Phase := fun b => if b then opp v else v
  have same : predict fair src labels s M false = predict fair src labels s M true := by
    rw [announced,announced]
    exact FinDist.ext (congrFun (blind s.k))
  refine ⟨src,?_,?_⟩
  · intro i j _ _ _ _
    cases i <;> cases j <;> first | rfl | exact same | exact same.symm
  · have mass (b : Bool) : 0 < (pushKernel labels fair).w b := by
      cases b <;> norm_num [pushKernel,labels,fair,diracDist,Fintype.sum_bool]
    refine lt_of_le_of_ne (gapNonneg _ _ _) ?_
    intro zero
    have clash := (gapZeroIff _ _ _).mp zero.symm () false true (mass false)
      (by simp [speak,single,diracDist]) (mass true) (by simp [speak,single,diracDist])
    rw [announced,announced] at clash
    have eq : Ternary.law s.k Ternary.meter v = Ternary.law s.k Ternary.meter (opp v) :=
      congrArg (fun p : FinDist (Fin 3) => p.w) clash
    have move := congrFun (Ternary.enough _ _ _ _ eq (project v)) true
    simp only [Ternary.law,axisProb,if_true,opp] at move
    have unit := congrArg (fun z => s.k * z) v.circle
    dsimp only at unit
    linarith only [unit,move,keep]

end
#print axioms grid
#print axioms probability
#print axioms acrossRetention
#print axioms select
#print axioms predictsAll
#print axioms complete
#print axioms train
#print axioms fixedFails
end Tuned
