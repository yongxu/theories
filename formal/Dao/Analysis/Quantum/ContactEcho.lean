import Dao.Analysis.Quantum.QuantumRelativeEntropy
import Dao.Analysis.Dynamics.EntropyBalance
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# What can be recovered at the second contact?

The two opposite phases from the archived
`history/explorations/direction-review-20261216/contact-readout/ContactEcho.lean`
(`accounting`, `recovered`, `erased`). We work in the system X basis
`|+⟩, |−⟩` and environment Z basis `|0⟩, |1⟩`. Controlled Z permutes
these four product states. Their mixtures stay diagonal, so the joint
probability table represents the whole density operator in this example.
The argument covers these two phases and needs no entanglement.

Both the local states and mutual information refer to the first contact,
**before** deciding whether to retain the joint state or provide a fresh bath.

**Main theorem.** `echoSplit`: retaining the original joint state after the first contact lets a
second contact recover the phase (`recovered`), whereas replacing the bath by an independent copy
with the same marginal erases it (`erased`).
-/

noncomputable section
namespace Dao.Analysis.Quantum.ContactEcho

open Dao.Analysis.Probability.Divergences Dao.Analysis.Probability.Coding
open Dao.Analysis.Quantum.QuantumRelativeEntropy Dao.Core.Kernel.Observation
open Dao.Analysis.Dynamics.EntropyBalance
open scoped Matrix

/-- Computational-basis amplitudes, with `false` denoting the plus phase. -/
def amplitude (s x : Bool) : ℂ := (if s && x then -1 else 1) / Real.sqrt 2

/-- In the computational basis the sign changes exactly on the |11⟩ component. -/
theorem controlledZ (s e x : Bool) :
    amplitude (controlledFlip (s, e)).1 x = (if e && x then -1 else 1) * amplitude s x ∧
    (controlledFlip (s, e)).2 = e := by
  cases s <;> cases e <;> cases x <;> simp [controlledFlip, amplitude, neg_div]

/-- A single permutation unitary acts on both contacts. -/
def channel : KrausChannel Unit (Bool × Bool) (Bool × Bool) where
  kraus _ := controlledFlip.permMatrix ℂ
  tp := by
    rw [Fintype.sum_unique, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
      mul_inv_cancel, Matrix.permMatrix_one]

variable (P : FinDist (Bool × Bool))

private theorem weight (i : Bool × Bool) : (pushMap controlledFlip P).w i = P.w (controlledFlip i) := by
  simp [pushMap, Equiv.apply_eq_iff_eq_symm_apply, show controlledFlip.symm = controlledFlip from rfl]

/-- The finite-law update below is exactly the density-operator evolution. -/
theorem channelDiagonal :
    channel.applyDensity (diagonalState P) = diagonalState (pushMap controlledFlip P) := by
  apply DensityState.ext
  change channel.apply (diagonalState P).mat = _
  unfold KrausChannel.apply channel
  rw [Fintype.sum_unique, Matrix.conjTranspose_permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [diagonalState, Matrix.diagonal_apply, weight, Equiv.Perm.inv_def]

/-- The marginal laws give the full partial traces in this basis. -/
theorem reducedMatrices (i j : Bool) :
    (diagonalState (margFst P)).mat i j = ∑ t, (diagonalState P).mat (i, t) (j, t) ∧
    (diagonalState (margSnd P)).mat i j = ∑ t, (diagonalState P).mat (t, i) (t, j) := by
  by_cases h : i = j <;>
    simp [diagonalState, h, margFst, margSnd]

/-- Product laws likewise represent the tensor products of diagonal states. -/
theorem productMatrix (p q : FinDist Bool) (i j k l : Bool) :
    (diagonalState (prodDist p q)).mat (i, j) (k, l) =
      (diagonalState p).mat i k * (diagonalState q).mat j l := by
  by_cases h : i = k <;> by_cases g : j = l <;>
    simp [diagonalState, h, g, prodDist]

/-- Quantum mutual information on diagonal states, with the support condition
for the real-valued relative entropy discharged by the two marginals. -/
theorem diagonalInformation :
    SupportLe (diagonalState P).mat
      (diagonalState (prodDist (margFst P) (margSnd P))).mat ∧
    umegakiRelEnt (diagonalState P) (diagonalState (prodDist (margFst P) (margSnd P))) =
      mutualInfo P :=
  ⟨(supportLeDiagonalIff _ _).mpr (absContProdMarginals P), umegakiRelEntDiagonal _ _⟩

def bath := uniformDist Bool

def first (s : Bool) := pushMap controlledFlip (prodDist (diracDist s) bath)

/-- The finite entropy balance applies in the common diagonal basis. -/
def production (s : Bool) := entropyProduction (prodDist (diracDist s) bath) (first s)

/-- Same local states, same correlation amount, same local entropy production. -/
theorem accounting (s : Bool) :
    margFst (first s) = bath ∧ margSnd (first s) = bath ∧
    mutualInfo (first s) = Real.log 2 ∧ production s = Real.log 2 := by
  have hs : margFst (first s) = bath := by
    refine FinDist.ext fun x => ?_
    simp only [margFst, first, Fintype.sum_bool, weight]
    cases s <;> cases x <;> norm_num [controlledFlip, prodDist, diracDist, bath, uniformDist]
  have he : margSnd (first s) = bath := by
    refine FinDist.ext fun x => ?_
    simp only [margSnd, first, Fintype.sum_bool, weight]
    cases s <;> cases x <;> norm_num [controlledFlip, prodDist, diracDist, bath, uniformDist]
  have hb : shannonEntropy bath = Real.log 2 := by
    simp [bath, shannonEntropyUniformDist]
  have hp : shannonEntropy (diracDist s) = 0 := by
    simp [shannonEntropy, diracDist]
  have hprod : production s = Real.log 2 := by
    rw [production, entropyProduction, margFstProdDist, margSndProdDist, hs, he, hb, hp,
      show bathEntropyFlow bath bath = 0 from sub_self _, sub_zero, add_zero]
  have hi : mutualInfo (prodDist (diracDist s) bath) = 0 := by
    rw [mutualInfoEqZeroIff, margFstProdDist, margSndProdDist]
  have law := entropyBalance (prodDist (diracDist s) bath) controlledFlip
  dsimp only at law
  rw [← first, he, margSndProdDist, hi, klDivSelf, sub_zero, add_zero] at law
  exact ⟨hs, he, law.symm.trans hprod, hprod⟩

def second := margFst (pushMap controlledFlip P)

def replaceBath := prodDist (margFst P) bath

/-- Keeping the original correlation allows the same unitary to undo the first contact. -/
theorem recovered (s : Bool) : second (first s) = diracDist s := by
  rw [second, first, ← pushMapComp, show controlledFlip ∘ controlledFlip = id from
    funext controlledFlip.left_inv, pushMapId, margFstProdDist]

/-- Replacing the bath by an independent copy preserves the two local states
but makes the second contact uninformative. -/
theorem erased (s : Bool) : second (replaceBath (first s)) = bath := by
  rw [second, replaceBath, (accounting s).1]
  have fixed : pushMap controlledFlip (prodDist bath bath) = prodDist bath bath := by
    refine FinDist.ext fun i => ?_
    rw [weight]
    rfl
  rw [fixed, margFstProdDist]

/-- Both local density matrices, their joint state's quantum mutual information,
and the first contact's entropy production. -/
def report (s : Bool) :=
  (diagonalState (margFst (first s)), diagonalState (margSnd (first s)),
    umegakiRelEnt (diagonalState (first s))
      (diagonalState (prodDist (margFst (first s)) (margSnd (first s)))), production s)

/-- Probability of the plus outcome in the X basis at the second contact. -/
def plusProbability (s : Bool) : ℝ :=
  (∑ e, (channel.applyDensity (diagonalState (first s))).mat (false, e) (false, e)).re

theorem plusProbabilityEq (s : Bool) : plusProbability s = if s then 0 else 1 := by
  rw [plusProbability, channelDiagonal, ← (reducedMatrices _ false false).1]
  change ((diagonalState (second (first s))).mat false false).re = _
  rw [recovered]
  cases s <;> simp [diagonalState, diracDist]

/-- The same first-contact report can lead to opposite certain answers
at the second contact even under the same choice to retain the bath. -/
theorem echoSplit :
    FiberSplit report (fun s => plusProbability s = 1) := by
  refine ⟨false, true, ?_, ?_, ?_⟩
  · obtain ⟨a, b, c, d⟩ := accounting false
    obtain ⟨e, f, g, h⟩ := accounting true
    rw [report, report, (diagonalInformation _).2, (diagonalInformation _).2,
      a, b, c, d, e, f, g, h]
  · simp [plusProbabilityEq]
  · simp [plusProbabilityEq]

end Dao.Analysis.Quantum.ContactEcho
