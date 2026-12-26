import Dao.Analysis.Probability.PreparationOverlap
import Dao.Analysis.Probability.RationalStochastic

/-!
# The sharp independence cost of one two-copy PBR table

**Main theorem.** `sharp`: for overlap parameter `w ∈ [0, 1]` and output TV slack `ε ≥ 0`, the minimum achievable preparation TV distance from independence for the two-copy PBR table is `max 0 (w^2 / 4 - ε)`.

For the two preparation labels `|0⟩`, `|+⟩`, the four probabilities of the
Pusey–Barrett–Rudolph test are Hamming distances divided by four. We derive
this target from the rays of CFP6. We vary the underlying *finite* state space and
require both marginal distributions to be preserved.

A single response kernel suffices. Each source can emit a private bit or
a public pair of bits. Only the public-public block differs from a product.
Its XOR has a freely chosen law `L`. A shift of `L` toward the target costs
exactly as much in preparation TV as it saves in output TV.

The model concerns this one joint measurement. The overlap is that of the
emitted labels, with no additional common-source variable in the state.
-/

namespace Dao.Analysis.Probability.CorrelatedPreparation

open Dao.Analysis.Probability.Divergences Dao.Analysis.Probability.Coding
open Dao.Analysis.Probability.RationalStochastic (convexMixDist)
open Dao.Analysis.Probability.PreparationOverlap (overlap twoCopyBound)

noncomputable section

abbrev Bits := Bool × Bool
abbrev Label := Bool ⊕ Bits

/-- The complete four-by-four table, including the forbidden diagonal. -/
def table (x : Bits) : FinDist Bits where
  w k := ((if x.1 = k.1 then 0 else 1) + (if x.2 = k.2 then 0 else 1)) / 4
  nonneg _ := by split_ifs <;> norm_num
  sumEqOne := by
    rcases x with ⟨a,b⟩
    cases a <;> cases b <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem forbidden (x : Bits) : (table x).w x = 0 := by simp [table]

/-- Unnormalized real representatives of the two product factors. -/
def sourceRay (b i : Bool) : ℝ := if b || !i then 1 else 0

def inputRay (x i : Bits) : ℝ := sourceRay x.1 i.1 * sourceRay x.2 i.2

/-- The four rays from CFP6, in computational order 00, 01, 10, 11. -/
def testRay (k i : Bits) : ℝ :=
  match k with
  | (false, false) => if i.1 = i.2 then 0 else 1
  | (true, true) => if i.1 = i.2 then (if i.1 then -1 else 1) else 0
  | _ => if i = k then -1 else 1

theorem testGram (k l : Bits) :
    testRay k ⬝ᵥ testRay l = if k = l then (if k.1 = k.2 then 2 else 4) else 0 := by
  rcases k with ⟨a,b⟩
  rcases l with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, testRay]

/-- Squared normalized overlaps with the test rays give every entry.
Both norms are positive, including on the forbidden diagonal. -/
theorem tableBorn (x k : Bits) :
    0 < inputRay x ⬝ᵥ inputRay x ∧ 0 < testRay k ⬝ᵥ testRay k ∧
    (table x).w k = (testRay k ⬝ᵥ inputRay x) ^ 2 /
      ((inputRay x ⬝ᵥ inputRay x) * (testRay k ⬝ᵥ testRay k)) := by
  rw [testGram]
  rcases x with ⟨a,b⟩
  rcases k with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, sourceRay, inputRay,
      testRay, table]

theorem uniformGap (x : Bits) : tvDist (table x) (uniformDist Bits) = 1 / 4 := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [tvDist, table, uniformDist, Bits, Fintype.sum_prod_type, Fintype.sum_bool]

private def mask (a b : Bits) : Bits := (a.1 ^^ b.1, a.2 ^^ b.2)

private theorem maskSum (a : Bits) (f : Bits → ℝ) : ∑ b, f (mask a b) = ∑ k, f k := by
  have hi : Function.Involutive (mask a) := by
    rintro ⟨u,v⟩
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> cases u <;> cases v <;> rfl
  exact Equiv.sum_comp (Function.Involutive.toPerm _ hi) f

/-- A lone private bit rules out one value of that output bit.
Two public labels reveal their XOR. -/
def response : FinKernel (Label × Label) Bits
  | (.inl a, .inl b) => table (a,b)
  | (.inl a, .inr _) => prodDist (diracDist (!a)) (uniformDist Bool)
  | (.inr _, .inl b) => prodDist (uniformDist Bool) (diracDist (!b))
  | (.inr a, .inr b) => diracDist (mask a b)

variable {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)

/-- Both preparation choices share exactly the public mass `w`. -/
def single (hw : w ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : FinDist Label where
  w
    | .inl i => if i = b then 1 - w else 0
    | .inr _ => w / 4
  nonneg i := by
    rcases i with i | i
    · simp only
      split <;> [exact sub_nonneg.mpr hw.2; exact le_rfl]
    · exact div_nonneg hw.1 (by norm_num)
  sumEqOne := by
    rw [Fintype.sum_sum_type]
    simp [Bits]
    ring

private def mass (w : ℝ) (x : Bits) (L : FinDist Bits) : Label → Label → ℝ
  | .inl i, .inl j => if i = x.1 then (if j = x.2 then (1-w)^2 else 0) else 0
  | .inl i, .inr _ => if i = x.1 then (1-w) * w / 4 else 0
  | .inr _, .inl j => if j = x.2 then (1-w) * w / 4 else 0
  | .inr a, .inr b => w^2 / 4 * L.w (mask a b)

private theorem rowSum (x : Bits) (L : FinDist Bits) (a : Label) :
    ∑ b, mass w x L a b = (single hw x.1).w a := by
  rw [Fintype.sum_sum_type]
  rcases a with i | p
  · by_cases hi : i = x.1 <;> simp [mass, single, hi, Bits]
    ring
  · simp only [mass, ← Finset.mul_sum, maskSum p L.w, L.sumEqOne]
    simp [single]
    ring

/-- A coupling with arbitrary public XOR law, normalized by the row sums. -/
def joint (hw : w ∈ Set.Icc (0 : ℝ) 1) (x : Bits) (L : FinDist Bits) :
    FinDist (Label × Label) where
  w z := mass w x L z.1 z.2
  nonneg := by
    have hw₀ := hw.1
    have hw₁ := sub_nonneg.mpr hw.2
    rintro ⟨i | a, j | b⟩ <;> simp only [mass]
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · exact mul_nonneg (by positivity) (L.nonneg _)
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    simp_rw [rowSum hw]
    exact (single hw x.1).sumEqOne

theorem marginals (x : Bits) (L : FinDist Bits) :
    margFst (joint hw x L) = single hw x.1 ∧ margSnd (joint hw x L) = single hw x.2 := by
  refine ⟨FinDist.ext (rowSum hw x L), FinDist.ext fun b => ?_⟩
  change (∑ a, mass w x L a b) = _
  refine Eq.trans ?_ (rowSum hw x.swap L b)
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases a with i|p <;> rcases b with j|q <;> simp [mass, mask, Bool.xor_comm]
  split_ifs <;> rfl

theorem productRow (x : Bits) :
    joint hw x (uniformDist Bits) = prodDist (single hw x.1) (single hw x.2) := by
  refine FinDist.ext ?_
  rintro ⟨i | a, j | b⟩ <;>
    simp [joint, mass, prodDist, single, uniformDist, Bits] <;> try split_ifs
  all_goals ring

theorem singleOverlap : overlap (single hw false) (single hw true) = w := by
  have hn := sub_nonneg.mpr hw.2
  simp [overlap, Fintype.sum_sum_type, single, Bits, min_eq_left hn,
    min_eq_right hn]
  ring

private theorem publicCost (w : ℝ) (x : Bits) (L M : FinDist Bits) (a : Bits) :
    ∑ b : Bits, |mass w x L (.inr a) (.inr b) - mass w x M (.inr a) (.inr b)| =
      w^2 / 4 * ∑ k, |L.w k - M.w k| := by
  have hn : 0 ≤ w^2 / 4 := by positivity
  simp only [mass, ← mul_sub, abs_mul, abs_of_nonneg hn, ← Finset.mul_sum]
  rw [maskSum a (fun k => |L.w k - M.w k|)]

/-- The coupling embeds TV exactly up to the probability of two public labels. -/
theorem jointTV (x : Bits) (L M : FinDist Bits) :
    tvDist (joint hw x L) (joint hw x M) = w^2 * tvDist L M := by
  unfold tvDist
  rw [Fintype.sum_prod_type]
  simp only [joint, Fintype.sum_sum_type, Finset.sum_add_distrib, publicCost]
  simp [mass, Bits]
  ring

private theorem publicReadout (w : ℝ) (x : Bits) (L : FinDist Bits) (a k : Bits) :
    ∑ b : Bits, mass w x L (.inr a) (.inr b) * (response (.inr a, .inr b)).w k =
      w^2 / 4 * L.w k := by
  refine (maskSum a (fun y => w^2 / 4 * L.w y * (diracDist y).w k)).trans ?_
  simp [diracDist]

/-- Off the double-public block the three remaining contributions together
give an exact copy of the target, scaled by their total mass. -/
theorem readout (x : Bits) (L : FinDist Bits) :
    Mixed (w^2) (table x) L (pushKernel response (joint hw x L)) := by
  intro k
  unfold pushKernel
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [joint, Fintype.sum_sum_type, Finset.sum_add_distrib, publicReadout]
  simp [response, mass, ite_mul, prodDist, uniformDist, Bits]
  have flip (a b : Bool) : (diracDist (!a)).w b = if a = b then 0 else 1 := by
    cases a <;> cases b <;> simp [diracDist]
  rw [flip, flip]
  simp only [table]
  ring

private theorem mixedTV {t : ℝ} {P Q R : FinDist Bits} (ht : 0 ≤ t)
    (h : Mixed t P Q R) : tvDist R P = t * tvDist Q P := by
  have cell (k : Bits) : |R.w k - P.w k| = t * |Q.w k - P.w k| := by
    rw [h, show (1-t) * P.w k + t * Q.w k - P.w k = t * (Q.w k - P.w k) by ring,
      abs_mul, abs_of_nonneg ht]
  simp only [tvDist, cell, ← Finset.mul_sum]
  ring

/-- Correlation fraction `t` redistributes the entire budget across preparation
and observation. The accounting holds on every input, not just on average. -/
theorem tradeoff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Bits) :
    let L := convexMixDist t ht.1 ht.2 (table x) (uniformDist Bits)
    tvDist (joint hw x L) (prodDist (single hw x.1) (single hw x.2)) = t * w^2 / 4 ∧
    tvDist (pushKernel response (joint hw x L)) (table x) = (1-t) * w^2 / 4 := by
  intro L
  have h : Mixed t (uniformDist Bits) (table x) L := fun k => add_comm _ _
  have h' : Mixed (1-t) (table x) (uniformDist Bits) L := by
    intro k
    rw [h k]
    ring
  constructor
  · rw [← productRow hw x, jointTV, mixedTV ht.1 h, uniformGap]
    ring
  · rw [mixedTV (sq_nonneg w) (readout hw x L), mixedTV (sub_nonneg.mpr ht.2) h',
      tvDistSymm, uniformGap]
    ring

/-- Feasible preparation budgets for this table, overlap and output tolerance.
The same kernel is used on all four inputs. -/
def budgets (w ε : ℝ) : Set ℝ :=
  {δ | ∃ (A : Type) (_ : Fintype A) (μ : Bool → FinDist A)
      (J : Bits → FinDist (A × A)) (K : FinKernel (A × A) Bits),
    overlap (μ false) (μ true) = w ∧
    (∀ x, margFst (J x) = μ x.1 ∧ margSnd (J x) = μ x.2) ∧
    (∀ x, tvDist (J x) (prodDist (μ x.1) (μ x.2)) ≤ δ) ∧
    (∀ x, tvDist (pushKernel K (J x)) (table x) ≤ ε)}

private theorem fraction {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t * r = max 0 (r-ε) ∧ (1-t) * r ≤ ε := by
  rcases le_or_gt r ε with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [max_eq_left (sub_nonpos.mpr h), zero_mul],
      by simpa using h⟩
  have hp := hε.trans_lt h
  refine ⟨(r-ε)/r, ⟨div_nonneg (sub_nonneg.mpr h.le) hr, (div_le_one hp).mpr ?_⟩, ?_, ?_⟩
  · exact sub_le_self _ hε
  · rw [div_mul_cancel₀ _ hp.ne', max_eq_right (sub_nonneg.mpr h.le)]
  · rw [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul, sub_sub_cancel]

/-- The least possible maximum row TV from independence, even after requiring
both marginals to agree exactly with their respective single-source laws. -/
theorem sharp (hw : w ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLeast (budgets w ε) (max 0 (w^2/4 - ε)) := by
  constructor
  · obtain ⟨t, ht, hs, he⟩ := fraction (show 0 ≤ w^2 / 4 by positivity) hε
    let L := fun x => convexMixDist t ht.1 ht.2 (table x) (uniformDist Bits)
    refine ⟨Label, inferInstance, single hw, fun x => joint hw x (L x), response,
      singleOverlap hw, fun x => marginals hw x (L x), fun x => ?_, fun x => ?_⟩
    · exact ((tradeoff hw ht x).1.trans ((mul_div_assoc _ _ _).trans hs)).le
    · exact (tradeoff hw ht x).2.le.trans ((mul_div_assoc _ _ _).le.trans he)
  · rintro δ ⟨A, i, μ, J, K, hover, _, hprep, hout⟩
    have h := twoCopyBound μ J K table forbidden hprep hout
    rw [hover] at h
    exact max_le ((tvDistNonneg _ _).trans (hprep (false, false))) (by linarith)

theorem halfOverlapExact : IsLeast (budgets (1/2) 0) (1/16) := by
  have h := sharp (w := 1/2) (by constructor <;> norm_num) (ε := 0) le_rfl
  norm_num at h
  exact h

/-! ## Fixing the laws rather than the overlap -/

/-- These two laws have the same overlap as the six-label example at w = 1/2. -/
def binary (b : Bool) : FinDist Bool where
  w a := if a = b then 3/4 else 1/4
  nonneg a := by split <;> norm_num
  sumEqOne := by cases b <;> norm_num [Fintype.sum_bool]

theorem binaryOverlap : overlap (binary false) (binary true) = 1/2 := by
  norm_num [overlap, binary, Fintype.sum_bool, min_def]

/-- Fixed binary margins force a checkerboard perturbation. -/
private theorem cornerCost (P Q : FinDist Bits)
    (h₁ : margFst P = margFst Q) (h₂ : margSnd P = margSnd Q) :
    2 * (Q.w (false,false) - P.w (false,false)) ≤ tvDist P Q := by
  have hf (b : Bool) := congrArg (fun μ : FinDist Bool => μ.w b) h₁
  have hs := congrArg (fun μ : FinDist Bool => μ.w false) h₂
  simp only [margFst, margSnd, Fintype.sum_bool] at hf hs
  simp only [tvDist, Fintype.sum_prod_type, Fintype.sum_bool]
  linarith only [hf true, hf false, hs,
    neg_le_abs (P.w (false,false) - Q.w (false,false)),
    le_abs_self (P.w (false,true) - Q.w (false,true)),
    le_abs_self (P.w (true,false) - Q.w (true,false)),
    neg_le_abs (P.w (true,true) - Q.w (true,true))]

def binaryBudgets : Set ℝ :=
  {δ | ∃ (J : Bits → FinDist Bits) (K : FinKernel Bits Bits),
    (∀ x, margFst (J x) = binary x.1 ∧ margSnd (J x) = binary x.2) ∧
    (∀ x, tvDist (J x) (prodDist (binary x.1) (binary x.2)) ≤ δ) ∧
    (∀ x, pushKernel K (J x) = table x)}

/-- Once the two source laws are fixed, the optimum can exceed the minimum
over all source laws with the same overlap. Here it doubles. -/
theorem binarySharp : IsLeast binaryBudgets (1/8) := by
  constructor
  · let flip := fun x : Bits => (!x.1, !x.2)
    refine ⟨fun x => table (flip x), fun a => diracDist (flip a), ?_, ?_, ?_⟩
    · rintro ⟨a,b⟩
      constructor <;> refine FinDist.ext fun c => ?_ <;>
        cases a <;> cases b <;> cases c <;>
        norm_num [margFst, margSnd, flip, binary, table, Fintype.sum_bool]
    · rintro ⟨a,b⟩
      cases a <;> cases b <;>
        norm_num [tvDist, prodDist, table, binary, flip, Fintype.sum_prod_type, Fintype.sum_bool]
    · rintro ⟨a,b⟩
      refine FinDist.ext ?_
      rintro ⟨c,d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        norm_num [pushKernel, table, diracDist, flip, Fintype.sum_prod_type, Fintype.sum_bool]
  · rintro δ ⟨J, K, hm, hp, ho⟩
    -- Some row must entirely exclude the corner, since K must answer there.
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((K (false,false)).sumEqOne.trans_ne one_ne_zero)
    have zero : (pushKernel K (J x)).w x = 0 := by rw [ho, forbidden]
    dsimp only [pushKernel] at zero
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      mul_nonneg ((J x).nonneg a) ((K a).nonneg x))).mp zero (false,false)
      (Finset.mem_univ _)
    have bound := cornerCost (J x) (prodDist (binary x.1) (binary x.2))
      ((hm x).1.trans (margFstProdDist _ _).symm) ((hm x).2.trans (margSndProdDist _ _).symm)
    rw [(mul_eq_zero.mp hz).resolve_right hx, sub_zero] at bound
    refine le_trans ?_ (bound.trans (hp x))
    rcases x with ⟨a,b⟩
    cases a <;> cases b <;> norm_num [prodDist, binary]

end

end Dao.Analysis.Probability.CorrelatedPreparation
