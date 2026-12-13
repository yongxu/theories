import Dao.Core.Observation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A new prediction from old errors

Any set of inputs X, any finite training index I, any linearly ordered field K.
Think of a column as a function on inputs. Old columns need not be independent.
Read the columns on these training rows, refit the old model and extend it
by one candidate. Training rows alone determine all coefficients.
The list of allowed transformations and the loss are supplied. Theorems are
about exact arithmetic (including ℚ and ℝ). Floating-point error is outside this model.
-/
namespace Residual
open Dao.Core.Observation

variable {K I X D W : Type} [Field K] [Fintype I]

def loss (r d : I → K) : K := (r - d) ⬝ᵥ (r - d)
def gain (r d : I → K) : K := loss r 0 - loss r d

theorem gain_eq (r d : I → K) :
    gain r d = 2 * (r ⬝ᵥ d) - d ⬝ᵥ d := by
  simp only [gain, loss, sub_zero, sub_dotProduct, dotProduct_sub, dotProduct_comm d r]
  ring

theorem interpolated (r d : I → K) (t : K) :
    loss r (t • d) = (1-t)*loss r 0 + t*loss r d - t*(1-t)*(d ⬝ᵥ d) := by
  simp only [loss, sub_zero, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- The public input rows, with no requirement that they be distinct. -/
def seen (x : I → X) (p : X → K) : I → K := fun i => p (x i)

variable (x : I → X) (old : List (X → K)) (y : I → K) (f : X → K)

omit [Fintype I] in
private theorem seen_add (p q : X → K) : seen x (p + q) = seen x p + seen x q := rfl
omit [Fintype I] in
private theorem seen_sub (p q : X → K) : seen x (p - q) = seen x p - seen x q := rfl
omit [Fintype I] in
private theorem seen_smul (a : K) (p : X → K) : seen x (a • p) = a • seen x p := rfl

/-- Fit the tail first. On adding f, remove from it what the tail can
already predict. A zero remaining column has zero coefficient (division
by zero in the field) and leaves the previous function unchanged. -/
def fit (x : I → X) : List (X → K) → (I → K) → (X → K)
  | [], _ => 0
  | f :: rest, y =>
    let p := fit x rest y
    let v := f - fit x rest (seen x f)
    let u := seen x v
    p + (((y - seen x p) ⬝ᵥ u) / (u ⬝ᵥ u)) • v

def error := y - seen x (fit x old y)
def novel := f - fit x old (seen x f)
def weight := ((error x old y) ⬝ᵥ seen x (novel x old f)) /
    (seen x (novel x old f) ⬝ᵥ seen x (novel x old f))

theorem extend :
    fit x (f :: old) y = fit x old y + weight x old y f • novel x old f := rfl

/-- All linear combinations of the old functions on the whole input
domain. Include a constant column if an intercept is wanted. -/
def space (cols : List (X → K)) : Submodule K (X → K) :=
  Submodule.span K {p | p ∈ cols}

theorem represented : fit x old y ∈ space old := by
  induction old generalizing y with
  | nil => exact (space []).zero_mem
  | cons f old ih =>
    have mono : space old ≤ space (f :: old) := Submodule.span_mono <| by
      intro p hp
      exact List.mem_cons_of_mem f hp
    have hf : f ∈ space (f :: old) := Submodule.subset_span (List.mem_cons_self ..)
    rw [extend]
    exact Submodule.add_mem _ (mono (ih _))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ hf (mono (ih _))))

private theorem annihilates (r : I → K)
    (h : ∀ p ∈ old, r ⬝ᵥ seen x p = 0) :
    ∀ p ∈ space old, r ⬝ᵥ seen x p = 0 := by
  intro p hp
  refine Submodule.span_induction (p := fun p _ => r ⬝ᵥ seen x p = 0)
    h ?_ ?_ ?_ hp
  · change r ⬝ᵥ (0 : I → K) = 0
    simp
  · intro p q _ _ hp hq
    rw [seen_add, dotProduct_add, hp, hq, add_zero]
  · intro a p _ hp
    rw [seen_smul, dotProduct_smul, hp, smul_zero]

private theorem error_step : error x (f :: old) y =
    error x old y - weight x old y f • seen x (novel x old f) := by
  simp only [error, extend, seen_add, seen_smul, sub_add_eq_sub_sub]

private theorem column : seen x (novel x old f) = error x old (seen x f) := rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

private theorem removed (r v : I → K) :
    (r - ((r ⬝ᵥ v) / (v ⬝ᵥ v)) • v) ⬝ᵥ v = 0 := by
  by_cases h : v ⬝ᵥ v = 0
  · rw [dotProduct_self_eq_zero.mp h]
    simp
  · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

theorem orthogonal : ∀ p ∈ space old, error x old y ⬝ᵥ seen x p = 0 := by
  induction old generalizing y with
  | nil =>
    apply annihilates
    simp
  | cons f old ih =>
    have prev : ∀ p ∈ space old, error x (f :: old) y ⬝ᵥ seen x p = 0 := by
      intro p hp
      rw [error_step, sub_dotProduct, smul_dotProduct, column,
        ih y p hp, ih (seen x f) p hp, smul_zero, sub_zero]
    apply annihilates
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · have rem : error x (p :: old) y ⬝ᵥ seen x (novel x old p) = 0 := by
        rw [error_step]
        exact removed (error x old y) (seen x (novel x old p))
      rw [novel, seen_sub, dotProduct_sub, prev _ (represented x old (seen x p)), sub_zero] at rem
      exact rem
    · exact prev p (Submodule.subset_span h)

theorem corr :
    error x old y ⬝ᵥ seen x (novel x old f) = error x old y ⬝ᵥ seen x f := by
  rw [novel, seen_sub, dotProduct_sub, orthogonal x old y _ (represented x old (seen x f)), sub_zero]

/-- Reduction in training loss. The normalization prevents units or a
rescaling of a column from buying the column a better score. -/
def score := (error x old y ⬝ᵥ seen x f)^2 /
    (seen x (novel x old f) ⬝ᵥ seen x (novel x old f))

theorem step_gain :
    loss y (seen x (fit x old y)) - loss y (seen x (fit x (f :: old) y)) =
    score x old y f := by
  change error x old y ⬝ᵥ error x old y -
    error x (f :: old) y ⬝ᵥ error x (f :: old) y = _
  have remove : error x (f :: old) y ⬝ᵥ seen x (novel x old f) = 0 := by
    rw [error_step]
    exact removed (error x old y) (seen x (novel x old f))
  rw [error_step] at remove ⊢
  rw [score, ← corr, dotProduct_sub, dotProduct_smul, remove, smul_zero, sub_zero,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (seen x (novel x old f)),
    weight]
  ring

private theorem nonneg (r : I → K) : 0 ≤ r ⬝ᵥ r :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (r i))

theorem score_pos_iff :
    0 < score x old y f ↔ error x old y ⬝ᵥ seen x f ≠ 0 := by
  rw [score, ← corr]
  generalize seen x (novel x old f) = v
  by_cases h : error x old y ⬝ᵥ v = 0
  · simp [h]
  have nz : v ⬝ᵥ v ≠ 0 := by
    intro hzero
    apply h
    rw [dotProduct_self_eq_zero.mp hzero]
    simp
  exact iff_of_true (div_pos (sq_pos_iff.mpr h) ((nonneg v).lt_of_ne (Ne.symm nz))) h

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Any receiver can evaluate this identity on *different*, possibly
repeated inputs, using the frozen functions and new observations. -/
theorem savings (p q : X → K) :
    loss y (seen x p) - loss y (seen x (p + q)) =
      2 * ((y - seen x p) ⬝ᵥ seen x q) - seen x q ⬝ᵥ seen x q := by
  rw [← gain_eq]
  simp only [gain, loss, seen_add, sub_add_eq_sub_sub, sub_zero]

private theorem noBetter (p q : X → K)
    (h : (y - seen x p) ⬝ᵥ seen x (q - p) = 0) :
    loss y (seen x p) ≤ loss y (seen x q) := by
  have g := savings x y p (q - p)
  rw [h, add_comm p (q - p), sub_add_cancel] at g
  linarith [nonneg (seen x (q - p))]

theorem optimal : ∀ p ∈ space old,
    loss y (seen x (fit x old y)) ≤ loss y (seen x p) := by
  intro p hp
  apply noBetter
  exact orthogonal x old y _ (Submodule.sub_mem _ hp (represented x old y))

/-- Starting with no proposal, keep the first strict improvement while
scanning from the right. No candidate is chosen at zero. -/
def value (s : D → K) : Option D → K
  | none => 0
  | some d => s d

def search (s : D → K) : List D → Option D
  | [] => none
  | a :: l =>
    let prev := search s l
    if value s prev < s a then some a else prev

omit [IsStrictOrderedRing K] in
theorem search_spec (s : D → K) (l : List D) :
    0 ≤ value s (search s l) ∧
    (∀ d ∈ l, s d ≤ value s (search s l)) ∧
    ∀ d, search s l = some d → d ∈ l ∧ 0 < s d := by
  induction l with
  | nil => simp [search, value]
  | cons a l ih =>
    obtain ⟨lo,best,mem⟩ := ih
    rw [search]
    split
    · rename_i h
      refine ⟨(lo.trans_lt h).le, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact le_rfl
        · exact (best d hd).trans h.le
      · rintro d hd
        cases hd
        exact ⟨List.mem_cons_self .., lo.trans_lt h⟩
    · rename_i h
      refine ⟨lo,?_,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact le_of_not_gt h
        · exact best _ hd
      · intro d hd
        exact ⟨List.mem_cons_of_mem _ (mem d hd).1, (mem d hd).2⟩

variable (candidates : List (X → K))

/-- An actual prediction on X. Only training observations construct it. -/
def learn : X → K :=
  match search (score x old y) candidates with
  | none => fit x old y
  | some p => fit x (p :: old) y

theorem learned_gain :
    loss y (seen x (fit x old y)) - loss y (seen x (learn x old y candidates)) =
      value (score x old y) (search (score x old y) candidates) := by
  unfold learn
  cases search (score x old y) candidates with
  | none => exact sub_self _
  | some f => exact step_gain x old y f

/-- No other one-column extension, even with arbitrary coefficients
on *all* its columns, could have lowered this training loss further. -/
theorem best_extension (hf : f ∈ candidates) :
    ∀ p ∈ space (f :: old),
      loss y (seen x (learn x old y candidates)) ≤ loss y (seen x p) := by
  intro p hp
  have bound := (search_spec (score x old y) candidates).2.1 _ hf
  rw [← learned_gain, ← step_gain] at bound
  linarith [optimal x (f :: old) y p hp]

theorem strict_iff :
    (∀ p ∈ space old, loss y (seen x (learn x old y candidates)) < loss y (seen x p)) ↔
      ∃ p ∈ candidates, error x old y ⬝ᵥ seen x p ≠ 0 := by
  constructor
  · intro better
    have h := sub_pos.mpr (better _ (represented x old y))
    rw [learned_gain] at h
    cases e : search (score x old y) candidates with
    | none =>
      rw [e] at h
      exact (lt_irrefl _ h).elim
    | some f =>
      have hm := (search_spec _ _).2.2 _ e
      exact ⟨f,hm.1,(score_pos_iff x old y f).mp hm.2⟩
  · rintro ⟨f,hf,h⟩ p hp
    have g := (score_pos_iff x old y f).mpr h
    have b := g.trans_le ((search_spec _ _).2.1 _ hf)
    rw [← learned_gain] at b
    exact (sub_pos.mp b).trans_le (optimal _ _ _ p hp)


/-- No positive single-column step is equivalent to optimality against
*every* simultaneous linear combination of all listed columns. This is
only a statement about the supplied dictionary on these observations. -/
theorem exhausted_iff :
    search (score x old y) candidates = none ↔
      ∀ p ∈ space (candidates ++ old),
      loss y (seen x (fit x old y)) ≤ loss y (seen x p) := by
  have mono : space old ≤ space (candidates ++ old) :=
    Submodule.span_mono fun _ hp => List.mem_append.mpr (Or.inr hp)
  constructor
  · intro empty p hp
    apply noBetter
    apply annihilates x (candidates ++ old) _ _ _ (Submodule.sub_mem _ hp
      (mono (represented x old y)))
    intro q hq
    rcases List.mem_append.mp hq with hc | ho
    · by_contra ne
      have gt := (score_pos_iff x old y q).mpr ne
      have b := (search_spec (score x old y) candidates).2.1 _ hc
      rw [empty] at b
      exact gt.not_ge b
    · exact orthogonal x old y _ (Submodule.subset_span ho)
  · intro opt
    cases h : search (score x old y) candidates with
    | none => rfl
    | some f =>
      obtain ⟨hf,gt⟩ := (search_spec _ _).2.2 _ h
      have m : space (f :: old) ≤ space (candidates ++ old) :=
        Submodule.span_mono <| by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact List.mem_append.mpr (Or.inl hf)
          · exact List.mem_append.mpr (Or.inr hp)
      have b := opt _ (m (represented x (f :: old) y))
      rw [← step_gain] at gt
      exact ((sub_pos.mp gt).not_ge b).elim

omit [Fintype I] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem same {a b : X} (h : ∀ p ∈ old, p a = p b) :
    ∀ p ∈ space old, p a = p b := by
  intro p hp
  refine Submodule.span_induction (p := fun p _ => p a = p b) h ?_ ?_ ?_ hp
  · rfl
  · intro p q _ _ hp hq
    simp only [Pi.add_apply, hp, hq]
  · intro t p _ hp
    simp only [Pi.smul_apply, hp]

/-- Strict linear improvement need not split any previously merged
inputs. A chosen column must itself be able to tell the two apart. -/
theorem split_iff {a b : X} (h : ∀ p ∈ old, p a = p b)
    (chosen : search (score x old y) candidates = some f) :
    learn x old y candidates a ≠ learn x old y candidates b ↔ f a ≠ f b := by
  have nz : weight x old y f ≠ 0 := by
    intro zero
    have good := ((search_spec _ _).2.2 _ chosen).2
    rw [← step_gain, extend, zero, zero_smul, add_zero, sub_self] at good
    exact lt_irrefl _ good
  have sameOld := same old h _ (represented x old y)
  have sameFit := same old h _ (represented x old (seen x f))
  simp only [learn, chosen, extend, novel, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, sameOld, sameFit, ne_eq, add_right_inj, mul_right_inj' nz, sub_left_inj]

/-- Quantize the coefficients of a selected linear combination while
keeping the input functions fixed. The loss due to that substitution,
before any output clipping, is exactly the squared prediction change.
The fee is measured in total squared-loss units on the training rows. -/
theorem encoded_iff (q : X → K) (hq : q ∈ space (f :: old)) (fee : K) :
    (∀ p ∈ space old, loss y (seen x q) + fee < loss y (seen x p)) ↔
      fee + loss (seen x (fit x (f :: old) y)) (seen x q) < score x old y f := by
  let m := fit x (f :: old) y
  have h : (y - seen x m) ⬝ᵥ seen x (q - m) = 0 :=
    orthogonal x (f :: old) y _ (Submodule.sub_mem _ hq (represented x (f :: old) y))
  have v : seen x (q - m) ⬝ᵥ seen x (q - m) = loss (seen x m) (seen x q) := by
    simp only [loss,seen_sub,sub_dotProduct,dotProduct_sub]
    ring
  have s := savings x y m (q - m)
  rw [h, v, add_comm m (q - m), sub_add_cancel] at s
  rw [← step_gain]
  change _ ↔ fee + loss (seen x m) (seen x q) <
    loss y (seen x (fit x old y)) - loss y (seen x m)
  constructor
  · intro all
    linarith [all _ (represented x old y)]
  · intro enough p hp
    linarith [optimal x old y p hp]

def clip (a : K) := max (-1) (min 1 a)

/-- Clipping predictions to the label interval cannot hurt on these rows.
This permits a one-way guarantee even if clipping leaves the old span. -/
theorem clip_le (q : X → K) (bounded : ∀ i, -1 ≤ y i ∧ y i ≤ 1) :
    loss y (seen x (clip ∘ q)) ≤ loss y (seen x q) := by
  unfold loss dotProduct
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨lo, hi⟩ := bounded i
  simp only [Pi.sub_apply, seen, Function.comp_apply, clip]
  rcases le_total (q (x i)) (-1) with a | b
  · rw [min_eq_right (by linarith), max_eq_left a]
    exact mul_self_le_mul_self (sub_nonneg.mpr lo) (sub_le_sub_left a _)
  rcases le_total 1 (q (x i)) with a | c
  · rw [min_eq_left a, max_eq_right (by linarith)]
    rw [← neg_mul_neg (y i - 1), ← neg_mul_neg (y i - q (x i)), neg_sub, neg_sub]
    exact mul_self_le_mul_self (sub_nonneg.mpr hi) (sub_le_sub_right a _)
  rw [min_eq_right c, max_eq_right b]

theorem clipped_gain (q : X → K) (hq : q ∈ space (f :: old)) (fee : K)
    (bounded : ∀ i, -1 ≤ y i ∧ y i ≤ 1)
    (enough : fee + loss (seen x (fit x (f :: old) y)) (seen x q) < score x old y f) :
    ∀ p ∈ space old, loss y (seen x (clip ∘ q)) + fee < loss y (seen x p) := by
  intro p hp
  exact (add_le_add_left (clip_le x y q bounded) fee).trans_lt
    ((encoded_iff x old y f q hq fee).mpr enough p hp)

/-- Assess two actual fixed predictions, possibly on a new batch with a
different number of rows. The same formula with a negative inequality
gives strict harm. No refitting on the test observations. -/
theorem accept_iff (p q : X → K) (fee : K) :
    loss y (seen x q) + fee < loss y (seen x p) ↔
      fee + seen x (q-p) ⬝ᵥ seen x (q-p) < 2 * ((y - seen x p) ⬝ᵥ seen x (q-p)) := by
  have g := savings x y p (q - p)
  rw [add_comm p (q - p), sub_add_cancel] at g
  constructor <;> intro h <;> linarith

theorem reject_iff (p q : X → K) (fee : K) :
    loss y (seen x p) < loss y (seen x q) + fee ↔
      2 * ((y - seen x p) ⬝ᵥ seen x (q-p)) < fee + seen x (q-p) ⬝ᵥ seen x (q-p) := by
  have g := savings x y p (q - p)
  rw [add_comm p (q - p), sub_add_cancel] at g
  constructor <;> intro h <;> linarith

/-- For a new batch, any row-wise risk with this difference law can use
the same acceptance criterion. Here y is the new conditional mean.
Both predictions are fixed before this assessment. -/
theorem risk_iff (risk : I → K → K)
    (law : ∀ i a b, risk i a - risk i b = (y i - a)^2 - (y i - b)^2)
    (p q : X → K) (fee : K) :
    (∑ i, risk i (q (x i))) + fee < (∑ i, risk i (p (x i))) ↔
      fee + seen x (q-p) ⬝ᵥ seen x (q-p) < 2 * ((y - seen x p) ⬝ᵥ seen x (q-p)) := by
  have diff : (∑ i, risk i (p (x i))) - (∑ i, risk i (q (x i))) =
      loss y (seen x p) - loss y (seen x q) := by
    simp only [loss,dotProduct,← Finset.sum_sub_distrib,Pi.sub_apply,seen,law,pow_two]
  rw [← accept_iff]
  constructor <;> intro h <;> linarith

/-- Two equally weighted cases receiving the same old report. Any rule
on that report, linear or otherwise, has to use a common output u.
The two risk difference laws are exactly the form of PairEcho.gain.
This ceiling is for the sum of both improvements from predicting zero. -/
theorem pair_ceiling (m n : K) (A B : K → K)
    (lawA : ∀ p q, A p - A q = (m-p)^2 - (m-q)^2)
    (lawB : ∀ p q, B p - B q = (n-p)^2 - (n-q)^2) (u : K) :
    A 0 - A u + (B 0 - B u) ≤ 2*((m+n)/2)^2 ∧
    (A 0 - A u + (B 0 - B u) = 2*((m+n)/2)^2 ↔ u = (m+n)/2) := by
  have gainPair : A 0 - A u + (B 0 - B u) =
      2*((m+n)/2)^2 - 2*(u - (m+n)/2)^2 := by
    rw [lawA,lawB]
    ring
  rw [gainPair]
  constructor
  · linarith only [sq_nonneg (u - (m+n)/2)]
  · constructor
    · intro h
      have zero : (u - (m+n)/2)^2 = 0 := by linarith only [h]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp zero)
    · rintro rfl
      ring

/-- The later reader needs no training labels. The price and predictions
are fixed and the reader computes one contrast from the new evidence. -/
theorem can_review (p q : X → K) (fee : K) :
    Response.Shared (fun _ : I → K => True)
      (fun labels => (labels - seen x p) ⬝ᵥ seen x (q-p))
      (fun labels (b : Bool) => b = true ↔
        loss labels (seen x q) + fee < loss labels (seen x p)) := by
  refine ⟨fun a => decide (fee + seen x (q-p) ⬝ᵥ seen x (q-p) < 2*a),?_⟩
  intro labels _
  rw [decide_eq_true_eq]
  exact (accept_iff x labels p q fee).symm

/-- All real cutoffs when K = ℝ. The allowed changes are common across
records. Restricting the question to one fixed threshold is weaker. -/
def ask (moves : D → I → K) (c : D × K) (r : I → K) :=
  c.2 < gain r (moves c.1)

theorem exactly (moves : D → I → K) (log : (I → K) → W) :
    ExactSummary (ask moves) log ↔
    ∀ r s, log r = log s → ∀ j, r ⬝ᵥ moves j = s ⬝ᵥ moves j := by
  rw [exactSummaryIffFibers]
  constructor
  · intro h r s eq j
    have a := h r s eq (j,gain r (moves j))
    have b := h r s eq (j,gain s (moves j))
    simp only [ask, gain_eq,lt_self_iff_false, false_iff,iff_false,not_lt] at a b
    linarith
  · intro h r s eq c
    unfold ask
    rw [gain_eq,gain_eq,h r s eq c.1]

/-! A receipt with identical scores at both old endpoints (therefore
also throughout their affine line) but opposite advice on a new move.
The eight constructed rows are independent of PC3. -/
noncomputable section
abbrev Row := Fin 8 → ℝ
def oldMove : Row := fun _ => 1
def contrast : Row := fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0
def left : Row := fun i => 3/4 + contrast i
def right : Row := fun i => 3/4 - contrast i
def fresh : Row := oldMove + contrast
def receipt (r : Row) := (loss r 0,loss r oldMove)

theorem account :
    receipt left = (13/2,5/2) ∧ receipt right = (13/2,5/2) ∧
    loss left fresh = 1/2 ∧ loss right fresh = 17/2 := by
  norm_num [receipt, loss, dotProduct, Fin.sum_univ_succ, oldMove, left, right,
    fresh, contrast]

def chooseNew (r : Row) (b : Bool) := (b = true ↔ loss r fresh < loss r oldMove)

theorem tooLate :
    ¬ Response.Shared (fun r => r = left ∨ r = right) receipt chooseNew := by
  obtain ⟨hl,hr,l,r⟩ := account
  have xl := congrArg Prod.snd hl
  have xr := congrArg Prod.snd hr
  change loss left oldMove = _ at xl
  change loss right oldMove = _ at xr
  refine Response.conflict (s := left) (t := right) (.inl rfl) (.inr rfl)
    (hl.trans hr.symm) ?_
  intro b a c
  have h : b = true := a.mpr (by linarith)
  have := c.mp h
  linarith

/-- One extra prospectively retained number suffices once the new question
has been specified. This alone does not discover which question to ask. -/
theorem inTime :
    Response.Shared (fun _ : Row => True) (fun r => (receipt r,r ⬝ᵥ contrast)) chooseNew := by
  refine ⟨fun w => decide (fresh ⬝ᵥ fresh - oldMove ⬝ᵥ oldMove < 2*w.2),?_⟩
  intro r _
  have add : r ⬝ᵥ fresh = r ⬝ᵥ oldMove + r ⬝ᵥ contrast := dotProduct_add ..
  have g := gain_eq r fresh
  have h := gain_eq r oldMove
  unfold gain at g h
  simp only [chooseNew,decide_eq_true_eq]
  constructor <;> intro hh <;> linarith
end

/-! Run the actual selector in rational arithmetic. The old columns
include a duplicate. Only one offered product explains the training
errors here. This is a check of the arithmetic and transfer, separate
from the empirical protocol. -/
namespace Check
private abbrev Input := ℚ × ℚ
private def rows : Fin 4 → Input := ![(-1,-1),(-1,1),(1,-1),(1,1)]
private def later : Fin 3 → Input := ![(3,1/2),(1/2,-2),(-4,3/2)]
private def obs : Fin 4 → ℚ := ![1,-1,-1,1]
private def u : Input → ℚ := Prod.fst
private def v : Input → ℚ := Prod.snd
private def prior := [u,v,u]
private def dictionary := [u*u, u*v, v*v, u+v]
private def prediction := learn rows prior obs dictionary

#guard (dictionary.map (score rows prior obs)) == [0,4,0,0]
#guard ((List.finRange 3).map (seen later prediction)) == [3/2,-1,-6]
#guard loss ![-3/2,1,6] (seen later prediction) >
  loss ![-3/2,1,6] (seen later (fit rows prior obs))
#guard (search (score rows prior obs) [u*u, v*v, u+v]).isNone
#guard (search (score (fun _ : Fin 0 => ((0,0) : Input)) prior
  (fun _ => (0:ℚ))) dictionary).isNone
end Check

#print axioms gain_eq
#print axioms interpolated
#print axioms extend
#print axioms represented
#print axioms orthogonal
#print axioms corr
#print axioms step_gain
#print axioms score_pos_iff
#print axioms savings
#print axioms optimal
#print axioms search_spec
#print axioms learned_gain
#print axioms best_extension
#print axioms strict_iff
#print axioms exhausted_iff
#print axioms split_iff
#print axioms encoded_iff
#print axioms clip_le
#print axioms clipped_gain
#print axioms accept_iff
#print axioms reject_iff
#print axioms risk_iff
#print axioms pair_ceiling
#print axioms can_review
#print axioms exactly
#print axioms account
#print axioms tooLate
#print axioms inTime
end Residual
