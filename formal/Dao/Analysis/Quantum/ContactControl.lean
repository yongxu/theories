import Dao.Core.Kernel.Continuation
import Dao.Analysis.Quantum.PathDuality
import Dao.Analysis.Quantum.ContactEcho
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Module

/-!
# Which record can the path read back?

After the first controlled sign change, the detector's basis states have
become two orthogonal branches `(u,0)` and `(0,v)`. Each pair stores the path
vectors in the two detector sectors. We allow arbitrary real Hilbert spaces
(including realifications and path-side memory), fixed finite schedules of
sector-preserving isometries and detector rotations, and a final path event.
No direct measurement of the detector, initial access to a purification, or
renormalization of selected outcomes is included.

`blind` concerns the initial detector coherence, not the initial path phase
recovered by `ContactEcho`. Rotation costs add in absolute radians.

**Main theorem.** `best`: gives the optimal output-port separation between two detector
preparations under a bounded total detector rotation budget.
-/

noncomputable section
namespace Dao.Analysis.Quantum.ContactControl
open Real Dao.Core.Kernel.Continuation
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A pair of path isometries controlled by the detector, or a rotation
of the detector. The sign convention is `Ry(-θ)`. -/
inductive Gate (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  | keep (f g : H →ₗᵢ[ℝ] H)
  | turn (θ : ℝ)

def step (p : H × H) : Gate H → H × H
  | .keep f g => (f p.1, g p.2)
  | .turn θ => (cos (θ/2) • p.1 + sin (θ/2) • p.2,
                cos (θ/2) • p.2 - sin (θ/2) • p.1)

def cost : Gate H → ℝ
  | .keep _ _ => 0
  | .turn θ => |θ|

def budget (l : List (Gate H)) := (l.map cost).sum

theorem budgetNonneg (l : List (Gate H)) : 0 ≤ budget l :=
  List.sum_nonneg (by
    intro x hx
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    cases g <;> simp [cost])

def mass (p : H × H) := ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2

@[simp] theorem stepMass (p : H × H) (g : Gate H) : mass (step p g) = mass p := by
  cases g with
  | keep => simp [step, mass]
  | turn θ =>
    simp only [step, mass, norm_add_sq_real, norm_sub_sq_real, norm_smul, mul_pow, sq_abs,
      Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_comm p.2 p.1]
    linear_combination (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * sin_sq_add_cos_sq (θ / 2)

@[simp] theorem runMass (p : H × H) (l : List (Gate H)) :
    mass (l.foldl step p) = mass p := by
  induction l generalizing p with
  | nil => rfl
  | cons g l ih => rw [List.foldl_cons, ih, stepMass]

/-- The sine of this angle is the norm in the other sector. -/
private def angle (p : H × H) := arcsin ‖p.2‖

omit [InnerProductSpace ℝ H] in
private theorem splitNorm (p : H × H) (h : mass p = 1) :
    sin (angle p) = ‖p.2‖ ∧ cos (angle p) = ‖p.1‖ := by
  unfold mass at h
  refine ⟨sin_arcsin (by linarith [norm_nonneg p.2]) (by nlinarith [sq_nonneg ‖p.1‖]), ?_⟩
  rw [angle, cos_arcsin, show 1 - ‖p.2‖ ^ 2 = ‖p.1‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]

private theorem turnAngle (p : H × H) (h : mass p = 1) (θ : ℝ)
    (hb : angle p + |θ| / 2 ≤ π / 2) :
    angle (step p (.turn θ)) ≤ angle p + |θ| / 2 := by
  have ha : 0 ≤ angle p := arcsin_nonneg.mpr (norm_nonneg _)
  have ht := abs_nonneg θ
  have hc : 0 ≤ cos (θ / 2) := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [neg_le_abs θ]) (by linarith [le_abs_self θ])
  have hk := stepMass p (.turn θ) |>.trans h
  have h₂ : ‖(step p (.turn θ)).2‖ ≤ 1 := by
    unfold mass at hk
    nlinarith [sq_nonneg ‖(step p (.turn θ)).1‖]
  apply (arcsin_le_iff_le_sin ⟨by linarith [norm_nonneg (step p (.turn θ)).2], h₂⟩
    ⟨by linarith [pi_pos], hb⟩).mpr
  rw [sin_add, (splitNorm p h).1, (splitNorm p h).2]
  change ‖cos (θ / 2) • p.2 - sin (θ / 2) • p.1‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  have he : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc,
    abs_sin_eq_sin_abs_of_abs_le_pi (by rw [he]; linarith [pi_pos]), ← he, cos_abs]
  exact le_of_eq (by ring)

private theorem bothAngles (p : H × H) (h : mass p = 1) (g : Gate H)
    (hb : angle p + cost g / 2 ≤ π / 2) :
    angle (step p g) ≤ angle p + cost g / 2 ∧
    angle (step p.swap g).swap ≤ angle p + cost g / 2 := by
  cases g with
  | keep => simp [step, angle, cost]
  | turn θ =>
    have hswap : (step p.swap (.turn θ)).swap = step p (.turn (-θ)) := by
      simp [step, neg_div, sub_eq_add_neg]
    rw [hswap]
    refine ⟨turnAngle p h θ hb, ?_⟩
    simpa [cost] using turnAngle p h (-θ) (by simpa [cost] using hb)

private theorem leakage (p : H × H) (h : mass p = 1) (l : List (Gate H))
    (hb : angle p + budget l / 2 ≤ π / 2) :
    angle (l.foldl step p) ≤ angle p + budget l / 2 ∧
    angle (l.foldl step p.swap).swap ≤ angle p + budget l / 2 := by
  induction l generalizing p with
  | nil => simp [budget]
  | cons g l ih =>
    have hcost : budget (g :: l) = cost g + budget l := by simp [budget]
    rw [hcost] at hb ⊢
    have ⟨a,b⟩ := bothAngles p h g (by linarith [budgetNonneg l])
    have h' : mass (step p.swap g).swap = 1 := by
      rw [show ∀ q : H × H, mass q.swap = mass q from fun q => add_comm _ _, stepMass]
      simpa [mass, add_comm] using h
    have x := (ih (step p g) (by simpa using h) (by linarith)).1
    have y := (ih (step p.swap g).swap h' (by linarith)).2
    rw [Prod.swap_swap] at y
    rw [List.foldl_cons, List.foldl_cons]
    constructor <;> linarith

/-- A path event represented by the symmetric bilinear form of `2E - I`.
The contraction condition admits all effects, including projectors. -/
structure Readout (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ
  symm : ∀ x y, q x y = q y x
  bound : ∀ x y, |q x y| ≤ ‖x‖ * ‖y‖

/-- Forgetting the detector keeps only equal-sector terms. -/
def score (r : Readout H) (a b : H × H) : ℝ := r.q a.1 b.1 + r.q a.2 b.2

private theorem scoreLe (r : Readout H) (a b : H × H) :
    |score r a b| ≤ ‖a.1‖ * ‖b.1‖ + ‖a.2‖ * ‖b.2‖ :=
  (abs_add_le _ _).trans (add_le_add (r.bound _ _) (r.bound _ _))

private theorem charge (r : Readout H) (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (l : List (Gate H)) {B : ℝ} (hb : budget l ≤ B) :
    |score r (l.foldl step (u, 0)) (l.foldl step (0, v))| ≤ sin (min B (π / 2)) := by
  let a := l.foldl step (u, 0)
  let b := l.foldl step (0, v)
  have ha : mass a = 1 := by unfold a; rw [runMass]; simp [mass, hu]
  have hc : mass b = 1 := by unfold b; rw [runMass]; simp [mass, hv]
  have hd : mass b.swap = 1 := by simpa [mass, add_comm] using hc
  have hsum : ‖a.1‖ * ‖b.1‖ + ‖a.2‖ * ‖b.2‖ = sin (angle a + angle b.swap) := by
    rw [sin_add, (splitNorm a ha).1, (splitNorm a ha).2,
      (splitNorm _ hd).1, (splitNorm _ hd).2]
    simp [add_comm]
  refine (scoreLe r a b).trans (hsum.le.trans ?_)
  rcases le_total B (π / 2) with h | h
  · have xa := (leakage (u,0) (by simp [mass, hu]) l (by simp [angle]; linarith [pi_pos])).1
    have xb := (leakage (v,0) (by simp [mass, hv]) l (by simp [angle]; linarith [pi_pos])).2
    have za : angle a ≤ budget l / 2 := by simpa [a, angle] using xa
    have zb : angle b.swap ≤ budget l / 2 := by simpa [b, angle] using xb
    rw [min_eq_left h]
    exact sin_le_sin_of_le_of_le_pi_div_two
      (by have t : 0 ≤ angle a := arcsin_nonneg.mpr (norm_nonneg _)
          have s : 0 ≤ angle b.swap := arcsin_nonneg.mpr (norm_nonneg _)
          linarith [pi_pos]) h (by linarith)
  · rw [min_eq_right h, sin_pi_div_two]
    exact sin_le_one _

/-- Read the state with detector matrix `[[1+v,d],[d,1-v]] / 2` in the
orthogonal branch basis `a,b`. The centered readout ignores cross-sector
entries, but a rotation followed by a controlled gate can expose them. -/
def probability (r : Readout H) (a b : H × H) (v d : ℝ) : ℝ :=
  (1 + ((1+v) * score r a a + (1-v) * score r b b) / 2 + d * score r a b) / 2

def port (r : Readout H) (u w : H) (l : List (Gate H)) (v d : ℝ) : ℝ :=
  probability r (l.foldl step (u,0)) (l.foldl step (0,w)) v d

/-- Upper bound for any event, hence also for total variation. -/
theorem separationLe (r : Readout H) (u w : H) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (l : List (Gate H)) {B : ℝ} (hb : budget l ≤ B) (v d d' : ℝ) :
    |port r u w l v d - port r u w l v d'| ≤ |d - d'| / 2 * sin (min B (π/2)) := by
  have eq : port r u w l v d - port r u w l v d' =
      (d - d') / 2 * score r (l.foldl step (u, 0)) (l.foldl step (0, w)) := by
    unfold port probability
    ring
  rw [eq, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (charge r u w hu hw l hb) (by positivity)

/-! ## Positive normalized probabilities for physical inputs -/

private theorem runLinear (a b : H × H) (s t : ℝ) (l : List (Gate H)) :
    l.foldl step (s • a + t • b) = s • l.foldl step a + t • l.foldl step b := by
  induction l generalizing a b with
  | nil => rfl
  | cons g l ih =>
    have e : step (s • a + t • b) g = s • step a g + t • step b g := by
      cases g with
      | keep => simp [step]
      | turn θ =>
        ext <;> simp only [step, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;>
          module
    rw [List.foldl_cons, e, ih, List.foldl_cons, List.foldl_cons]

private theorem bornBound (r : Readout H) (u w : H) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (l : List (Gate H)) (s t : ℝ) :
    let a := l.foldl step (u,0)
    let b := l.foldl step (0,w)
    |s^2 * score r a a + 2*s*t * score r a b + t^2 * score r b b| ≤ s^2 + t^2 := by
  intro a b
  let p := s • a + t • b
  have e : mass p = s^2 + t^2 := by
    unfold p a b
    rw [← runLinear, runMass]
    simp [mass, norm_smul, hu, hw]
  have q : score r p p =
      s^2 * score r a a + 2*s*t * score r a b + t^2 * score r b b := by
    simp only [p, score, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      r.symm b.1 a.1, r.symm b.2 a.2]
    ring
  rw [← q, ← e]
  simpa only [mass, sq] using scoreLe r p p

open scoped MatrixOrder ComplexOrder

/-- Pull a final yes/no question back to the detector before its first
contact. The two columns are encoded by the evolved branches a and b. -/
def pullback (r : Readout H) (a b : H × H) : CarrierReadout.Op :=
  !![(1 + (score r a a : ℂ))/2, (score r a b : ℂ)/2;
     (score r a b : ℂ)/2, (1 + (score r b b : ℂ))/2]

theorem pullbackEffect (r : Readout H) (u w : H) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (l : List (Gate H)) :
    pullback r (l.foldl step (u,0)) (l.foldl step (0,w)) ∈ Set.Icc 0 1 := by
  constructor
  · apply Matrix.nonneg_iff_posSemidef.mpr
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun z => ?_)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [pullback]
    have a := (abs_le.mp (bornBound r u w hu hw l (z 0).re (z 1).re)).1
    have b := (abs_le.mp (bornBound r u w hu hw l (z 0).im (z 1).im)).1
    rw [Complex.nonneg_iff]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pullback, Complex.mul_re, Complex.mul_im]
    constructor
    · linarith only [a,b]
    · ring
  · apply Matrix.le_iff.mpr
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun z => ?_)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [pullback]
    have a := (abs_le.mp (bornBound r u w hu hw l (z 0).re (z 1).re)).2
    have b := (abs_le.mp (bornBound r u w hu hw l (z 0).im (z 1).im)).2
    rw [Complex.nonneg_iff]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pullback, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im]
    constructor
    · linarith only [a,b]
    · ring

/-- The input is the very same state whose fringe contrast and path
distinguishability are computed in PathDuality. -/
theorem portBorn (r : Readout H) (u w : H) (l : List (Gate H)) {v d : ℝ}
    (disk : v^2 + d^2 ≤ 1) :
    port r u w l v d = (pullback r (l.foldl step (u,0)) (l.foldl step (0,w)) *
      (PathDuality.detector v d disk).mat).trace.re := by
  simp [port, probability, pullback, PathDuality.detectorMat, Matrix.trace,
    Fin.sum_univ_two, Complex.mul_re]
  ring

theorem portMem (r : Readout H) (u w : H) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (l : List (Gate H)) {v d : ℝ} (disk : v^2 + d^2 ≤ 1) :
    port r u w l v d ∈ Set.Icc (0 : ℝ) 1 := by
  rw [portBorn r u w l disk]
  have b := QuantumRelativeEntropy.KrausChannel.readBounds (PathDuality.detector v d disk).psd
    (pullbackEffect r u w hu hw l)
  rw [(PathDuality.detector v d disk).traceOne, Complex.one_re] at b
  exact b

/-! ## The old and the extended questions -/

abbrev Control (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  (H →ₗᵢ[ℝ] H) × (H →ₗᵢ[ℝ] H)

/-- At zero budget the two branches never share a sector. -/
def keepStep (s : (H × H) × ℝ) (g : Control H) : (H × H) × ℝ :=
  ((g.1 s.1.1, g.2 s.1.2), s.2)

def ask (v : ℝ) (q : Readout H × ℝ) (s : (H × H) × ℝ) : Prop :=
  q.2 < probability q.1 (s.1.1, 0) (0, s.1.2) v s.2

/-- Even allowing different isometries on the two sectors cannot read d. -/
theorem blind (u w : H) (v d d' : ℝ) :
    Same keepStep (ask v) ((u,w), d) ((u,w), d') := by
  refine sameOfClosed (fun a b => a.1 = b.1) ?_ ?_ _ _ rfl
  · rintro ⟨a,x⟩ ⟨b,y⟩ (h : a = b) q
    subst b
    simp [ask, probability, score]
  · intro a b h g
    simp only [keepStep, h]

/-! ## Attainment

Represent the two real path coordinates by the real and imaginary parts of
one complex number. Conjugation here is the real matrix diag(1,−1), not an
antiunitary gate on a complex qubit. The initial coordinates `1, I` are
the two path states after changing from the X basis to the Z basis.
-/

open Complex in
def exchange : Readout ℂ where
  q := LinearMap.mk₂ ℝ (fun x y : ℂ => (x*y).im)
    (by intros; simp [add_mul]) (by intros; simp; ring)
    (by intros; simp [mul_add]) (by intros; simp; ring)
  symm := fun x y => by simp [mul_comm, add_comm]
  bound := fun x y => by simpa using abs_im_le_norm (x*y)

def experiment (θ : ℝ) : List (Gate ℂ) :=
  [.turn θ, .keep (LinearIsometry.id) Complex.conjLIE.toLinearIsometry]

theorem experimentCost (θ : ℝ) : budget (experiment θ) = |θ| := by
  simp [budget, experiment, cost]

theorem readDetector (v d θ : ℝ) :
    port exchange 1 Complex.I (experiment θ) v d = (1 + d * sin θ) / 2 := by
  have h : sin θ = 2 * sin (θ/2) * cos (θ/2) := by
    simpa only [show 2 * (θ / 2) = θ by ring] using sin_two_mul (θ / 2)
  rw [h]
  simp [port, experiment, step, probability, score, exchange, -Complex.ofReal_cos, -Complex.ofReal_sin]
  left
  ring

/-- The least upper bound is itself attainable. Every admissible path effect
in every real dimension is covered by `separationLe`. -/
theorem best (v d d' B : ℝ) (hB : 0 ≤ B) :
    IsGreatest {gap | ∃ (r : Readout ℂ) (l : List (Gate ℂ)), budget l ≤ B ∧
      gap = |port r 1 Complex.I l v d - port r 1 Complex.I l v d'|}
      (|d - d'| / 2 * sin (min B (π/2))) := by
  let θ := min B (π/2)
  have hn : 0 ≤ θ := le_min hB (by positivity)
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hn
    ((min_le_right _ _).trans (by linarith [pi_pos]))
  constructor
  · refine ⟨exchange, experiment θ, ?_, ?_⟩
    · rw [experimentCost, abs_of_nonneg hn]
      exact min_le_left _ _
    rw [readDetector, readDetector, show (1 + d * sin θ) / 2 - (1 + d' * sin θ) / 2 =
      (d-d') / 2 * sin θ by ring, abs_mul, abs_div, abs_of_nonneg hs,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
  · rintro _ ⟨r,l,h,rfl⟩
    exact separationLe r 1 Complex.I norm_one Complex.norm_I l h v d d'

/-- A quarter turn reproduces the detector's X-plus probability for the
unchanged arm. This protocol distinguishes preparations of the detector. -/
theorem recoverTest (v d : ℝ) (disk : v^2 + d^2 ≤ 1) :
    port exchange 1 Complex.I (experiment (π/2)) v d =
      PathDuality.read (PathDuality.detector v d disk) 1 PathDuality.plus := by
  rw [readDetector, sin_pi_div_two]
  simp [PathDuality.read, PathDuality.plus, PathDuality.detectorMat,
    Matrix.trace, Fin.sum_univ_two, Complex.mul_re]
  ring

/-! Reading the *input phase* is a different question. Skip the Hadamard:
1 and I now stand for the plus and minus states. The second CZ swaps the
two axes only in sector 1, and the first axis is the plus port. -/

private def swapAxes : ℂ →ₗᵢ[ℝ] ℂ where
  toFun z := Complex.I * Complex.conjLIE z
  map_add' x y := by simp [mul_add]
  map_smul' t z := by simp [mul_left_comm]
  norm_map' z := by simp

private def firstAxis : Readout ℂ where
  q := LinearMap.mk₂ ℝ (fun x y : ℂ => (x*y).re)
    (by intros; simp [add_mul]) (by intros; simp; ring)
    (by intros; simp [mul_add]) (by intros; simp; ring)
  symm := fun x y => by simp [mul_comm, sub_eq_add_neg]
  bound := fun x y => by simpa using Complex.abs_re_le_norm (x*y)

/-- The zero-cost protocol recovers the old plus-port probability, even
when the detector state varies. It cannot identify the detector. -/
theorem phaseEcho :
    ∃ (r : Readout ℂ) (l : List (Gate ℂ)), budget l = 0 ∧ ∀ (s : Bool) (v d : ℝ),
      port r (if s then Complex.I else 1) (if s then 1 else Complex.I) l v d =
        ContactEcho.plusProbability s := by
  refine ⟨firstAxis, [.keep LinearIsometry.id swapAxes], by simp [budget, cost], ?_⟩
  intro s v d
  rw [ContactEcho.plusProbabilityEq]
  cases s <;> simp [port, step, swapAxes, firstAxis, probability, score]
  ring

end Dao.Analysis.Quantum.ContactControl
