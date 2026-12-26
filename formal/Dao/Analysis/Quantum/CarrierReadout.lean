import Dao.Analysis.Quantum.QuantumRelativeEntropy
import Dao.Analysis.Geometry.ReturnDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# What does an additive detector count?

A batch carries a weight `t` and a direction sum `v`. All labels with `‖v‖ ≤ t`
are available, and disjoint batches add. A detector counts accepted weight
using only this label. The bounds on a count force continuity of its additive
extension. Bright and dark opposite rays then fix the count on the whole ball.

With three real direction coordinates, each count corresponds to a unique
effect on two complex amplitudes. The model assumes the label space and
mixing law. An independent return test can select three directions. Its
contrast also rules out explaining the test by a count on the local batch
alone. Physical availability of the effects, measurement updates and the
composition of carriers remain open.

Adapted from Ren and AI collaborators, December 2026, propagation/carriers
(CountingLaw, AdditiveEffects, BrightCut, TwoAmplitudes and AllEffects).

**Main theorem.** `bornOfReturn`: after choosing a common coordinate frame, every admissible
additive count on the ball corresponds to a unique effect.
-/

namespace Dao.Analysis.Quantum.CarrierReadout

open Dao.Analysis.Geometry.BaseNorm Dao.Analysis.Quantum.QuantumRelativeEntropy
open scoped RealInnerProductSpace ComplexOrder Matrix

noncomputable section

variable {V : Type*} [NormedAddCommGroup V]

/-- Weight and direction sum of a possible batch. -/
def Admissible (x : ℝ × V) : Prop := ‖x.2‖ ≤ x.1

private def pad (x : ℝ × V) : ℝ × V := (2 * ‖x‖, 0)

private theorem padded (x : ℝ × V) : Admissible (pad x) ∧ Admissible (x + pad x) := by
  have l : |x.1| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (norm_fst_le x)
  simp only [Admissible, pad, norm_zero, Prod.snd_add, Prod.fst_add, add_zero]
  exact ⟨by positivity, by linarith [(abs_le.mp l).1, norm_snd_le x]⟩

variable [InnerProductSpace ℝ V]

/-- The unit-weight slice is the closed unit ball. -/
def carrier (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    BaseNormSpace (ℝ × V) where
  cone := Admissible
  coneZero := by simp [Admissible]
  coneAdd h k := (norm_add_le _ _).trans (add_le_add h k)
  coneSmul {c x} hc hx := by
    change ‖c • x.2‖ ≤ c * x.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hx hc
  generating x := ⟨x + pad x, pad x, (padded x).2, (padded x).1, (add_sub_cancel_right _ _).symm⟩
  trace := LinearMap.fst ℝ ℝ V
  traceNonneg {x} h := (norm_nonneg x.2).trans h

/-- No continuity, homogeneity or matrix assignment is assumed. -/
structure Counts (f : ℝ × V → ℝ) : Prop where
  bounds : ∀ x, Admissible x → 0 ≤ f x ∧ f x ≤ x.1
  add : ∀ x y, Admissible x → Admissible y → f (x + y) = f x + f y

variable {f : ℝ × V → ℝ} {x y : ℝ × V}

private theorem Counts.congr {g : ℝ × V → ℝ} (c : Counts f)
    (h : ∀ y, Admissible y → f y = g y) : Counts g := by
  refine ⟨fun z hz => by rw [← h z hz]; exact c.bounds _ hz, fun y z p q => ?_⟩
  rw [← h _ ((carrier V).coneAdd p q), ← h _ p, ← h _ q, c.add _ _ p q]

private def extend (f : ℝ × V → ℝ) (x : ℝ × V) := f (x + pad x) - f (pad x)

omit [InnerProductSpace ℝ V] in
private theorem Counts.shift (c : Counts f) (p : Admissible y) (q : Admissible (x + y)) :
    extend f x = f (x + y) - f y := by
  rw [extend, sub_eq_sub_iff_add_eq_add, ← c.add _ _ (padded x).2 p,
    ← c.add _ _ q (padded x).1, add_right_comm]

/-- The difference of counts after padding is independent of the padding,
and bounded by three times the product norm. -/
theorem Counts.linear (c : Counts f) :
    ∃ F : (ℝ × V) →L[ℝ] ℝ, ∀ x, Admissible x → F x = f x := by
  let A : (ℝ × V) →+ ℝ := {
    toFun := extend f
    map_zero' := by simp [extend]
    map_add' := by
      intro x y
      have e : x + y + (pad x + pad y) = x + pad x + (y + pad y) := by abel
      have b := (carrier V).coneAdd (padded x).2 (padded y).2
      rw [c.shift ((carrier V).coneAdd (padded x).1 (padded y).1) (e.symm ▸ b), e,
        c.add _ _ (padded x).2 (padded y).2, c.add _ _ (padded x).1 (padded y).1]
      unfold extend
      ring }
  have m : Continuous A := by
    apply AddMonoidHomClass.continuous_of_bound A 3
    intro z
    have p := c.bounds _ (padded z).1
    have q := c.bounds _ (padded z).2
    have u : z.1 ≤ ‖z‖ := (le_abs_self z.1).trans
      ((Real.norm_eq_abs _).symm.le.trans (norm_fst_le z))
    change ‖extend f z‖ ≤ _
    rw [Real.norm_eq_abs, abs_le]
    unfold extend
    change 0 ≤ f (pad z) ∧ f (pad z) ≤ 2 * ‖z‖ at p
    change 0 ≤ f (z + pad z) ∧ f (z + pad z) ≤ z.1 + 2 * ‖z‖ at q
    constructor <;> linarith [norm_nonneg z]
  refine ⟨A.toRealLinearMap m, fun z b => ?_⟩
  change extend f z = _
  rw [extend, c.add _ _ b (padded z).1, add_sub_cancel_right]

/-- A factor of two makes the unit effect have label `(2,0)`. -/
def pair (x y : ℝ × V) : ℝ := (x.1 * y.1 + ⟪x.2, y.2⟫) / 2

private theorem pairNonneg : (∀ y, Admissible y → 0 ≤ pair x y) ↔ Admissible x := by
  constructor
  · intro h
    have a := h (1, 0) (by simp [Admissible])
    have b := h (‖x.2‖, -x.2) (by simp [Admissible])
    simp [pair] at a b
    unfold Admissible
    nlinarith
  intro h y k
  have b := (abs_real_inner_le_norm x.2 y.2).trans
    (mul_le_mul h k (norm_nonneg _) ((norm_nonneg x.2).trans h))
  unfold pair
  linarith [(abs_le.mp b).1]

private theorem pairCounts (x : ℝ × V) :
    Counts (pair x) ↔ Admissible x ∧ Admissible ((2, 0) - x) := by
  rw [← pairNonneg, ← pairNonneg]
  have d (y : ℝ × V) : pair ((2, 0) - x) y = y.1 - pair x y := by
    simp [pair]
    ring
  constructor
  · intro c
    exact ⟨fun y h => (c.bounds y h).1, fun y h => by
      rw [d]; exact sub_nonneg.mpr (c.bounds y h).2⟩
  rintro ⟨p, q⟩
  refine ⟨fun y h => ⟨p y h, sub_nonneg.mp (by rw [← d]; exact q y h)⟩, ?_⟩
  intro y z _ _
  simp only [pair, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

private theorem separates {z : ℝ × V}
    (e : ∀ y, Admissible y → pair z y = pair x y) : z = x := by
  have a := e (1, 0) (by simp [Admissible])
  simp [pair] at a
  have b := e (‖z.2 - x.2‖, z.2 - x.2) le_rfl
  simp only [pair, a] at b
  apply Prod.ext a
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, inner_sub_left]
  linarith

section Dual
variable [CompleteSpace V]

/-- The accepted weight on the cone has a unique dual label. -/
theorem Counts.label (c : Counts f) :
    ∃! x : ℝ × V, ∀ y, Admissible y → f y = pair x y := by
  obtain ⟨F, H⟩ := c.linear
  let G := F.comp (ContinuousLinearMap.inr ℝ ℝ V)
  let x : ℝ × V := (2 * F (1, 0), (2 : ℝ) • (InnerProductSpace.toDual ℝ V).symm G)
  have j (y : ℝ × V) : F y = pair x y := by
    have e : y = y.1 • ((1, 0) : ℝ × V) + (0, y.2) := by ext <;> simp
    conv_lhs => rw [e, map_add, map_smul]
    simp only [pair, x, smul_eq_mul, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    change y.1 * F (1, 0) + F (0, y.2) = (2 * F (1, 0) * y.1 + 2 * F (0, y.2)) / 2
    ring
  refine ⟨x, fun y h => (H y h).symm.trans (j y), fun z hz => ?_⟩
  exact separates fun y h => (hz y h).symm.trans ((H y h).symm.trans (j y))

/-- Calibrating a unit direction and its opposite fixes every other reading.
This implication already holds on any real Hilbert ball. -/
theorem Counts.sharp (c : Counts f) {u : V} (hu : ‖u‖ = 1)
    (bright : f (1, u) = 1) (dark : f (1, -u) = 0) (hy : Admissible y) :
    f y = (y.1 + ⟪u, y.2⟫) / 2 := by
  obtain ⟨x, h, _⟩ := c.label
  rw [h (1, u) hu.le] at bright
  rw [h (1, -u) ((norm_neg u).le.trans hu.le)] at dark
  simp only [pair, mul_one, inner_neg_right] at bright dark
  have a : x.1 = 1 := by linarith
  have b : ‖x.2‖ ≤ x.1 := (pairNonneg (x := x)).mp fun z hz => by rw [← h _ hz]; exact (c.bounds _ hz).1
  have e : x.2 = u := by
    apply sub_eq_zero.mp
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    have d := sq_nonneg ‖x.2 - u‖
    rw [norm_sub_sq_real, hu] at d ⊢
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (b.trans_eq a) 2]
  rw [h _ hy, pair, a, e, one_mul]

end Dual

/-! ## Three real direction coordinates

The isometry is an explicit input, so the dimension test and the count
law can be checked independently. The coordinate order is `(z, x, y)`.
-/

abbrev Axes (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)

abbrev Op := Matrix (Fin 2) (Fin 2) ℂ

section MatrixForm

variable (e : Axes V)

def block (x : ℝ × V) : Op :=
  let r := e x.2
  !![Complex.mk ((x.1 + r 0) / 2) 0, Complex.mk (r 1 / 2) (-(r 2 / 2));
     Complex.mk (r 1 / 2) (r 2 / 2), Complex.mk ((x.1 - r 0) / 2) 0]

theorem traceBlock (x : ℝ × V) : (block e x).trace = (x.1 : ℂ) := by
  apply Complex.ext <;> simp [Matrix.trace, Fin.sum_univ_two, block]
  ring

theorem tracePair (x y : ℝ × V) :
    (block e x * block e y).trace = (pair x y : ℂ) := by
  unfold pair
  rw [← e.inner_map_map, PiLp.inner_apply]
  apply Complex.ext <;>
    simp [block, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem hermitianBlock (x : ℝ × V) : (block e x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [block, Matrix.conjTranspose_apply]

private theorem ofHermitian {A : Op} (h : A.IsHermitian) : ∃ x, block e x = A := by
  have c (i j : Fin 2) : star (A j i) = A i j := by
    simpa only [Matrix.conjTranspose_apply] using congrArg (fun X : Op => X i j) h.eq
  have diag (i : Fin 2) : (A i i).im = 0 := by
    have a := congrArg Complex.im (c i i)
    simp at a
    linarith
  have l : (A 1 0).re = (A 0 1).re := by simpa using congrArg Complex.re (c 0 1)
  have k : -(A 1 0).im = (A 0 1).im := by simpa using congrArg Complex.im (c 0 1)
  refine ⟨((A 0 0).re + (A 1 1).re, e.symm !₂[(A 0 0).re - (A 1 1).re,
    2 * (A 1 0).re, 2 * (A 1 0).im]), ?_⟩
  ext i j
  all_goals fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [block, diag] <;> linarith

theorem positiveBlock (x : ℝ × V) : (block e x).PosSemidef ↔ Admissible x := by
  let d := (x.1 ^ 2 - ‖x.2‖ ^ 2) / 4
  have n : ‖x.2‖ ^ 2 = (e x.2 0)^2 + (e x.2 1)^2 + (e x.2 2)^2 := by
    rw [← real_inner_self_eq_norm_sq, ← e.inner_map_map, PiLp.inner_apply]
    simp [Fin.sum_univ_three, pow_two]
  constructor
  · intro h
    have a := h.trace_nonneg
    rw [traceBlock, Complex.zero_le_real] at a
    have det : (block e x).det = (d : ℂ) := by
      rw [Matrix.det_fin_two]
      apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
        simp [d, n, block, Complex.mul_re, Complex.mul_im] <;> ring
    have b := h.det_nonneg
    rw [det, Complex.zero_le_real] at b
    unfold d at b
    unfold Admissible
    nlinarith [norm_nonneg x.2]
  intro h
  unfold Admissible at h
  have t := (norm_nonneg _).trans h
  rcases t.eq_or_lt with z | p
  · have v : x.2 = 0 := norm_eq_zero.mp (le_antisymm (h.trans_eq z.symm) (norm_nonneg _))
    have a : block e x = 0 := by
      ext i j
      all_goals fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [block, v, ← z]
    rw [a]
    exact .zero
  have char : block e x * block e x + d • (1 : Op) = x.1 • block e x := by
    ext i j
    all_goals fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [block, d, n, Complex.mul_re, Complex.mul_im, Complex.real_smul, pow_two] <;> ring
  have g := Matrix.posSemidef_conjTranspose_mul_self (block e x)
  rw [(hermitianBlock e x).eq] at g
  have d0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2))
    (by norm_num)
  have k := g.add (Matrix.PosSemidef.one.smul d0)
  rw [char] at k
  simpa only [smul_smul, inv_mul_cancel₀ p.ne', one_smul] using k.smul (inv_pos.mpr p).le

/-- A normalized label is a state for the same matrix API used by the
finite quantum channels. -/
def density (s : State (carrier V)) : DensityState (Fin 2) where
  mat := block e s.val
  psd := (positiveBlock e s.val).mpr s.pos
  traceOne := by
    have h : s.val.1 = 1 := s.unitOne
    rw [traceBlock, h, Complex.ofReal_one]

/-- In a fixed frame the normalized labels give exactly the qubit states. -/
theorem densityBijective : Function.Bijective (density e) := by
  constructor
  · intro s t h
    have k : block e s.val = block e t.val := congrArg DensityState.mat h
    apply State.ext
    apply separates
    intro y _
    apply Complex.ofReal_injective
    rw [← tracePair e, ← tracePair e, k]
  intro ρ
  obtain ⟨x, hx⟩ := ofHermitian e ρ.psd.isHermitian
  have b := (positiveBlock e x).mp (hx.symm ▸ ρ.psd)
  have u : x.1 = 1 := by
    apply Complex.ofReal_injective
    rw [← traceBlock e, hx, ρ.traceOne, Complex.ofReal_one]
  exact ⟨⟨x, b, u⟩, DensityState.ext hx⟩

def Born (f : ℝ × V → ℝ) (A : Op) : Prop :=
  A.PosSemidef ∧ (1 - A).PosSemidef ∧
  ∀ x, Admissible x → (A * block e x).trace = (f x : ℂ)

private theorem effectBlock (x : ℝ × V) :
    (block e x).PosSemidef ∧ (1 - block e x).PosSemidef ↔ Counts (pair x) := by
  have c : 1 - block e x = block e ((2, 0) - x) := by
    ext i j
    all_goals fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [block] <;> ring
  rw [c, positiveBlock, positiveBlock, pairCounts]

/-- Existence and uniqueness among all complex two-by-two effects. -/
theorem Counts.born [CompleteSpace V] (c : Counts f) : ∃! A, Born e f A := by
  obtain ⟨x, h, u⟩ := c.label
  have b := (effectBlock e x).mpr (c.congr h)
  refine ⟨block e x, ⟨b.1, b.2, fun y hy => by rw [h _ hy, tracePair]⟩, ?_⟩
  intro A ha
  obtain ⟨z, rfl⟩ := ofHermitian e ha.1.isHermitian
  have g (y : ℝ × V) (hy : Admissible y) := ha.2.2 y hy
  simp only [tracePair, Complex.ofReal_inj] at g
  exact congrArg (block e) (u z fun y hy => (g y hy).symm)

/-- On admissible batches, the counting assumptions characterize the trace law. -/
theorem countsIffBorn [CompleteSpace V] : Counts f ↔ ∃! A, Born e f A := by
  refine ⟨Counts.born e, ?_⟩
  rintro ⟨A, h, _⟩
  obtain ⟨x, rfl⟩ := ofHermitian e h.1.isHermitian
  apply ((effectBlock e x).mp ⟨h.1, h.2.1⟩).congr
  intro y hy
  simpa only [tracePair, Complex.ofReal_inj] using h.2.2 y hy

/-- Conversely each effect supplies a valid count on the cone. -/
theorem realizes {A : Op} (a : A.PosSemidef) (b : (1 - A).PosSemidef) :
    ∃ f, Counts f ∧ Born e f A := by
  obtain ⟨x, rfl⟩ := ofHermitian e a.isHermitian
  exact ⟨pair x, (effectBlock e x).mp ⟨a, b⟩, a, b, fun y _ => tracePair e x y⟩

end MatrixForm

/-- A count on a lone carrier gives at most twice the reset acceptance.
The contrast in the dimension test therefore requires a distinction lost
by this local description. This does not identify its physical origin. -/
theorem excludesLocalCount {P : Type*} (T : Dao.Analysis.Geometry.ReturnDimension.Test V P)
    {ε : ℝ} (hε : 0 ≤ ε) (gap : 8 * (T.accept T.reset + ε) < 3 * T.accept T.keep)
    (c : Counts f) {v : V} (hv : ‖v‖ ≤ 1)
    (keep : T.accept T.keep = f (1, v)) (reset : T.accept T.reset = f (1, 0)) : False := by
  have h : Admissible (1, -v) := (norm_neg v).le.trans hv
  have z : Admissible (1, (0 : V)) := by simp [Admissible]
  have eq : ((1, v) : ℝ × V) + (1, -v) = (1, 0) + (1, 0) := by ext <;> simp
  have a := c.add (1, v) (1, -v) hv h
  rw [eq, c.add _ _ z z] at a
  linarith [(c.bounds _ h).1, (c.bounds _ z).1]

/-- One frame, chosen independently of the detector, suffices for all
counts. The port and the batch labels use the same direction space.
A passed return test does not supply a mixing law for actual trials. -/
theorem bornOfReturn [FiniteDimensional ℝ V] {P : Type*}
    (T : Dao.Analysis.Geometry.ReturnDimension.Test V P) {ε : ℝ} (control : T.Steering) (stable : T.Stable ε)
    (gap : 8 * (T.accept T.reset + ε) < 3 * T.accept T.keep) :
    ∃ e : Axes V, ∀ f, Counts f → ∃! A, Born e f A := by
  letI := FiniteDimensional.complete ℝ V
  exact ⟨T.coordinates control stable gap, fun _ c => c.born _⟩

end
end Dao.Analysis.Quantum.CarrierReadout
