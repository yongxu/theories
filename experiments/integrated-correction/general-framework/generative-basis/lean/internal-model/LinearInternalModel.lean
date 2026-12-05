import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Logic.Small.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Becoming.Kernel.Modal

/-!
# Polynomial constraints on a controller generating one input course

Equality of two linear output courses extends by linearity to every polynomial
in their step maps. Observability on the span of the excited orbit then transfers
a controller-state annihilator to the exosystem on that span. Without any observability
premise, an excited mode of a generated signal that is observed (`S w = μ • w`, `Γ w ≠ 0`)
is a root of every polynomial killing the controller start, and an eigenvalue of a
finite-dimensional controller (`Generates.isRoot_of_observed_mode`,
`Generates.hasEigenvalue_of_observed_mode`). If observability fails on the excited span, the
shifts of the output sequence span a finite-dimensional space. The shift restricted to that
space generates the signal, some polynomial kills its start and not the exosystem start, and its
minimal polynomial, evaluated at the exosystem step, does not kill the exosystem start
(`not_observable_iff_signalController_witness`, `signalController_minpoly_not_annihilates`). So
observability on the excited span is equivalent to the transfer of start annihilators from every
generating controller, and from every finite-dimensional one, on spaces in the output space's
universe (`observable_iff_annihilators_transfer`, `observable_iff_finite_annihilators_transfer`),
and from every generating controller on coordinates `Fin n → 𝕜`, a form with no universe clause
(`observable_iff_coordinate_annihilators_transfer`). The dimension of the restricted shift's space
is at most the degree of any polynomial that kills its start and not the exosystem start
(`signalSpan_finrank_le_natDegree`). Transfer of start annihilators, its finite-dimensional form,
and the finite-dimensional minimal-polynomial test characterize observability when the field
is small in the controller universe (`observable_iff_annihilators_transfer_of_small`,
`observable_iff_finite_annihilators_transfer_of_small`,
`observable_iff_finite_minpoly_annihilates_of_small`),
and the orbit of `observation_wall` defeats all three equivalences for every field that is not
small there (`small_iff_transfer_characterizes`, `not_small_finite_observation_wall`,
`not_small_minpoly_observation_wall`), with a field in `Type (u + 1)` for each test universe
`Type u` (`exists_field_not_small`).

Reading: on a zero-error course the controller runs by its own step, the linear
counterpart of `Becoming.InternalModel.held_runs_frozen`. With an injective input map, exact
tracking and the regulator equation along the exosystem orbit, the plant premises identify its
output with the required input on that course (`generates_of_zero_error_tracking`).
-/

namespace Becoming.LinearInternalModel

open Polynomial
open scoped Polynomial

variable {𝕜 V U W : Type*} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup U] [Module 𝕜 U]
  [AddCommGroup W] [Module 𝕜 W]

/-- The two runs give the same output at every natural time, including zero. -/
def Generates (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V)
    (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) : Prop :=
  ∀ t : ℕ, K ((F ^ t) z) = Γ ((S ^ t) w)

variable {F : Module.End 𝕜 V} {K : V →ₗ[𝕜] U} {z : V}
  {S : Module.End 𝕜 W} {Γ : W →ₗ[𝕜] U} {w : W} {p : 𝕜[X]}

/-- Matching the outputs of all powers matches the outputs of all polynomials. -/
theorem Generates.polynomial_output (h : Generates F K z S Γ w) (p : 𝕜[X]) :
    K (aeval F p z) = Γ (aeval S p w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, h n]

/-- A polynomial in the step map commutes with every time shift. -/
theorem aeval_apply_pow (S : Module.End 𝕜 W) (p : 𝕜[X]) (t : ℕ) (w : W) :
    aeval S p ((S ^ t) w) = (S ^ t) (aeval S p w) := by
  have eq := congrArg (fun q : 𝕜[X] => aeval S q w) (mul_comm p (X ^ t))
  simpa only [map_mul, map_pow, aeval_X, Module.End.mul_apply] using eq

/-- A polynomial killing the controller start kills every shifted output of the generated run. -/
theorem Generates.annihilates_shifted_output (h : Generates F K z S Γ w)
    (hp : aeval F p z = 0) (t : ℕ) : Γ (aeval S p ((S ^ t) w)) = 0 := by
  have eq := h.polynomial_output (X ^ t * p)
  rw [aeval_apply_pow]
  simpa only [map_mul, map_pow, aeval_X, Module.End.mul_apply, hp, map_zero] using eq.symm

/-- The linear span of the states visited from the exosystem start. -/
abbrev cyclicSpan (S : Module.End 𝕜 W) (w : W) : Submodule 𝕜 W :=
  Submodule.span 𝕜 (Set.range fun t : ℕ => (S ^ t) w)

/-- On the excited span, a state whose entire future output vanishes must be zero. -/
def ObservableOnOrbit (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) : Prop :=
  ∀ u ∈ cyclicSpan S w, (∀ t : ℕ, Γ ((S ^ t) u) = 0) → u = 0

/-- Every polynomial in the linear exosystem step sends the start into its excited span. -/
theorem aeval_mem_cyclicSpan (S : Module.End 𝕜 W) (w : W) (p : 𝕜[X]) :
    aeval S p w ∈ cyclicSpan S w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using (cyclicSpan S w).add_mem hp hq
  | monomial n c =>
    simpa [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply] using
      (cyclicSpan S w).smul_mem c (Submodule.subset_span (Set.mem_range_self n))

/-- With matching outputs and observability on the excited span, a polynomial killing
the controller start also kills the exosystem start. -/
theorem Generates.annihilates_of_observable (h : Generates F K z S Γ w)
    (obs : ObservableOnOrbit S Γ w) (hp : aeval F p z = 0) : aeval S p w = 0 := by
  apply obs _ (aeval_mem_cyclicSpan S w p)
  intro t
  rw [← aeval_apply_pow]
  exact h.annihilates_shifted_output hp t

/-- For a finite-dimensional controller generating the signal, observability on the excited
span makes the controller minimal polynomial annihilate the exosystem start. -/
theorem Generates.minpoly_annihilates_of_observable [FiniteDimensional 𝕜 V]
    (h : Generates F K z S Γ w) (obs : ObservableOnOrbit S Γ w) :
    aeval S (minpoly 𝕜 F) w = 0 :=
  h.annihilates_of_observable obs (by simp)

/-- The exosystem step preserves the excited span. -/
theorem cyclicSpan_invariant (S : Module.End 𝕜 W) (w : W) :
    ∀ u ∈ cyclicSpan S w, S u ∈ cyclicSpan S w := by
  suffices incl : cyclicSpan S w ≤ (cyclicSpan S w).comap S from fun _ hu => incl hu
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact (show S ((S ^ n) w) ∈ cyclicSpan S w by
    simpa [pow_succ', Module.End.mul_apply] using
      (Submodule.subset_span (Set.mem_range_self (n + 1)) :
        (S ^ (n + 1)) w ∈ cyclicSpan S w))

/-- Including an invariant subspace into the ambient space commutes with polynomial
evaluation at the restricted step. -/
theorem coe_aeval_restrict_apply {M : Submodule 𝕜 W} (hM : ∀ x ∈ M, S x ∈ M)
    (p : 𝕜[X]) (x : M) :
    (aeval (S.restrict hM) p x : W) = aeval S p (x : W) := by
  have gen : Generates (S.restrict hM) M.subtype x S LinearMap.id (x : W) :=
    fun t => by rw [Module.End.pow_restrict]; rfl
  exact gen.polynomial_output p

/-- A polynomial kills the step on the entire cyclic span exactly when it kills the start. -/
theorem aeval_cyclic_restrict_eq_zero_iff :
    aeval (S.restrict (cyclicSpan_invariant S w)) p = 0 ↔ aeval S p w = 0 := by
  constructor
  · intro h
    have hw : w ∈ cyclicSpan S w := by simpa using aeval_mem_cyclicSpan S w 1
    rw [← coe_aeval_restrict_apply (cyclicSpan_invariant S w) p ⟨w, hw⟩, h]
    rfl
  · intro hw
    have incl : cyclicSpan S w ≤ LinearMap.ker (aeval S p) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      change aeval S p ((S ^ t) w) = 0
      rw [aeval_apply_pow, hw, map_zero]
    exact LinearMap.ext fun x => Subtype.ext
      ((coe_aeval_restrict_apply (cyclicSpan_invariant S w) p x).trans (incl x.property))

/-- With generation and observability on the excited span, the minimal polynomial of the
restricted exosystem divides every polynomial killing the controller start. No dimension is
assumed: where the excited span is not finite-dimensional that minimal polynomial is zero
(`cyclic_minpoly_eq_zero_iff`), and the divisibility says that the only polynomial killing the
controller start is zero. -/
theorem Generates.cyclic_minpoly_dvd (h : Generates F K z S Γ w)
    (obs : ObservableOnOrbit S Γ w) (hp : aeval F p z = 0) :
    minpoly 𝕜 (S.restrict (cyclicSpan_invariant S w)) ∣ p := by
  exact minpoly.dvd _ _ (aeval_cyclic_restrict_eq_zero_iff.mpr
    (h.annihilates_of_observable obs hp))

/-- With generation, observability on the excited span, and a finite-dimensional controller,
the minimal polynomial of the restricted exosystem divides the controller minimal polynomial. -/
theorem Generates.cyclic_minpoly_dvd_minpoly [FiniteDimensional 𝕜 V]
    (h : Generates F K z S Γ w) (obs : ObservableOnOrbit S Γ w) :
    minpoly 𝕜 (S.restrict (cyclicSpan_invariant S w)) ∣ minpoly 𝕜 F :=
  h.cyclic_minpoly_dvd obs (by simp)

/-- The excited span consists exactly of polynomial images of the exosystem start. -/
theorem mem_cyclicSpan_iff {u : W} :
    u ∈ cyclicSpan S w ↔ ∃ p : 𝕜[X], aeval S p w = u := by
  constructor
  · let evalAt : 𝕜[X] →ₗ[𝕜] W := (LinearMap.applyₗ w).comp (aeval S).toLinearMap
    suffices incl : cyclicSpan S w ≤ LinearMap.range evalAt from fun hu => incl hu
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact ⟨X ^ t, by change aeval S (X ^ t : 𝕜[X]) w = _; simp⟩
  · rintro ⟨p, rfl⟩
    exact aeval_mem_cyclicSpan S w p

/-- A nonzero start annihilator gives a surjection onto the cyclic span from scalar
coordinates indexed by the degrees below its degree. -/
theorem exists_surjective_cyclicSpan_of_annihilated (hp : p ≠ 0) (hw : aeval S p w = 0) :
    ∃ f : (Fin p.natDegree → 𝕜) →ₗ[𝕜] cyclicSpan S w, Function.Surjective f := by
  let evalAt : 𝕜[X] →ₗ[𝕜] W := (LinearMap.applyₗ w).comp (aeval S).toLinearMap
  let evalSmall := ((evalAt.codRestrict (cyclicSpan S w) (aeval_mem_cyclicSpan S w)).comp
    (degreeLT 𝕜 p.natDegree).subtype)
  let e := (degreeLTEquiv 𝕜 p.natDegree).symm
  suffices onto : Function.Surjective evalSmall from
    ⟨evalSmall.comp e.toLinearMap, onto.comp e.surjective⟩
  intro x
  obtain ⟨q, hq⟩ := mem_cyclicSpan_iff.mp x.property
  have small : q % p ∈ degreeLT 𝕜 p.natDegree := mem_degreeLT.mpr
    ((degree_mod_lt q hp).trans_eq (degree_eq_natDegree hp))
  refine ⟨⟨q % p, small⟩, Subtype.ext ?_⟩
  change aeval S (q % p) w = x.val
  have eq := congrArg (fun r : 𝕜[X] => aeval S r w) (EuclideanDomain.mod_add_div' q p)
  simpa [Module.End.mul_apply, hw, hq] using eq

/-- A nonzero polynomial killing the start makes its cyclic span finite-dimensional. -/
theorem cyclicSpan_finiteDimensional_of_annihilated (hp : p ≠ 0) (hw : aeval S p w = 0) :
    FiniteDimensional 𝕜 (cyclicSpan S w) := by
  obtain ⟨f, hf⟩ := exists_surjective_cyclicSpan_of_annihilated hp hw
  exact Module.Finite.of_surjective f hf

/-- A nonzero polynomial killing the start bounds the dimension of the cyclic span by its degree. -/
theorem cyclicSpan_finrank_le_natDegree (hp : p ≠ 0) (hw : aeval S p w = 0) :
    Module.finrank 𝕜 (cyclicSpan S w) ≤ p.natDegree := by
  obtain ⟨f, hf⟩ := exists_surjective_cyclicSpan_of_annihilated hp hw
  exact (LinearMap.finrank_le_finrank_of_surjective hf).trans_eq (Module.finrank_fin_fun 𝕜)

/-- On a finite-dimensional cyclic span, the restricted step's minimal polynomial has
degree equal to the dimension of the span. -/
theorem cyclicSpan_finrank_eq_minpoly_natDegree [FiniteDimensional 𝕜 (cyclicSpan S w)] :
    Module.finrank 𝕜 (cyclicSpan S w) =
      (minpoly 𝕜 (S.restrict (cyclicSpan_invariant S w))).natDegree := by
  let T := S.restrict (cyclicSpan_invariant S w)
  apply Nat.le_antisymm
  · exact cyclicSpan_finrank_le_natDegree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral T))
      (aeval_cyclic_restrict_eq_zero_iff.mp (minpoly.aeval 𝕜 T))
  · exact (natDegree_le_of_dvd T.minpoly_dvd_charpoly T.charpoly_monic.ne_zero).trans_eq
      T.charpoly_natDegree

/-- The cyclic span is finite-dimensional exactly when its start has a nonzero
polynomial annihilator. -/
theorem cyclicSpan_finiteDimensional_iff :
    FiniteDimensional 𝕜 (cyclicSpan S w) ↔ ∃ p : 𝕜[X], p ≠ 0 ∧ aeval S p w = 0 := by
  constructor
  · intro h
    let T := S.restrict (cyclicSpan_invariant S w)
    exact ⟨minpoly 𝕜 T, minpoly.ne_zero (Algebra.IsIntegral.isIntegral T),
      aeval_cyclic_restrict_eq_zero_iff.mp (minpoly.aeval 𝕜 T)⟩
  · rintro ⟨p, hp, hw⟩
    exact cyclicSpan_finiteDimensional_of_annihilated hp hw

/-- The step restricted to its cyclic span has zero minimal polynomial exactly when
that span is infinite-dimensional. -/
theorem cyclic_minpoly_eq_zero_iff :
    minpoly 𝕜 (S.restrict (cyclicSpan_invariant S w)) = 0 ↔
      ¬ FiniteDimensional 𝕜 (cyclicSpan S w) := by
  let T := S.restrict (cyclicSpan_invariant S w)
  constructor
  · intro hz h
    exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral T) hz
  · intro h
    by_contra hn
    exact h (cyclicSpan_finiteDimensional_of_annihilated hn
      (aeval_cyclic_restrict_eq_zero_iff.mp (minpoly.aeval 𝕜 T)))

/-- The controller step on output sequences drops the first sample. -/
abbrev signalShift (𝕜 U : Type*) [Field 𝕜] [AddCommGroup U] [Module 𝕜 U] :
    Module.End 𝕜 (ℕ → U) := LinearMap.funLeft 𝕜 U Nat.succ

/-- After n steps of the sequence controller, sample t is the original sample t+n. -/
theorem signalShift_pow_apply (f : ℕ → U) (n t : ℕ) :
    ((signalShift 𝕜 U ^ n) f) t = f (t + n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((signalShift 𝕜 U ^ n) f) (t + 1) = _
    rw [ih]
    congr 1
    omega

/-- Started at the exosystem's output sequence and read at index t, the shift generates
the exosystem signal read through Γ after an additional t steps. -/
theorem signalShift_generates_at (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) (t : ℕ) :
    Generates (signalShift 𝕜 U) (LinearMap.proj t) (fun k => Γ ((S ^ k) w))
      S (Γ.comp (S ^ t)) w := by
  intro k
  simp [signalShift_pow_apply, pow_add, Module.End.mul_apply]

/-- Observability on the excited span fails exactly when some polynomial `p` kills the output
sequence under the shift on `ℕ → U` while `p(S) w` is nonzero. The shift,
read at zero and started at the output sequence, generates the signal whatever `S`, `Γ` and `w`
are (`signalShift_generates_at`), so the `Generates` conjunct carries no condition. Where the
output space is nontrivial, `ℕ → U` is not finite-dimensional
(`not_finiteDimensional_signalSpace`). The shift restricted to the span of the output sequence's
shifts gives a witness of the same failure on a space that is finite-dimensional whenever
observability fails
(`signalSpan_finiteDimensional_of_not_observable`,
`not_observable_iff_signalController_witness`). -/
theorem not_observable_iff_shift_witness :
    ¬ ObservableOnOrbit S Γ w ↔ ∃ p : 𝕜[X],
      Generates (signalShift 𝕜 U) (LinearMap.proj 0) (fun t => Γ ((S ^ t) w)) S Γ w ∧
      aeval (signalShift 𝕜 U) p (fun t => Γ ((S ^ t) w)) = 0 ∧ aeval S p w ≠ 0 := by
  constructor
  · intro fails
    unfold ObservableOnOrbit at fails
    push Not at fails
    obtain ⟨u, hu, silent, nz⟩ := fails
    obtain ⟨p, rfl⟩ := mem_cyclicSpan_iff.mp hu
    refine ⟨p, ?_, ?_, nz⟩
    · simpa using signalShift_generates_at S Γ w 0
    · funext t
      exact ((signalShift_generates_at S Γ w t).polynomial_output p).trans (silent t)
  · rintro ⟨p, gen, hp, nz⟩ obs
    exact nz (gen.annihilates_of_observable obs hp)

/-- The span of the shifts of the exosystem output sequence. -/
abbrev signalSpan (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) : Submodule 𝕜 (ℕ → U) :=
  cyclicSpan (signalShift 𝕜 U) (fun t => Γ ((S ^ t) w))

/-- The shift restricted to the span of the shifted output sequences. -/
def signalController (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) :
    Module.End 𝕜 (signalSpan S Γ w) :=
  (signalShift 𝕜 U).restrict (cyclicSpan_invariant _ _)

/-- The restricted controller reads the sample at index zero. -/
def signalReadout (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) :
    signalSpan S Γ w →ₗ[𝕜] U :=
  (LinearMap.proj 0).comp (signalSpan S Γ w).subtype

/-- The restricted controller starts at the exosystem output sequence. -/
def signalStart (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) : signalSpan S Γ w :=
  ⟨fun t => Γ ((S ^ t) w), by
    simpa using aeval_mem_cyclicSpan (signalShift 𝕜 U) (fun t => Γ ((S ^ t) w)) 1⟩

/-- The shift restricted to the signal span generates the exosystem output from its start. -/
theorem signalController_generates :
    Generates (signalController S Γ w) (signalReadout S Γ w) (signalStart S Γ w) S Γ w := by
  intro t
  rw [signalController, Module.End.pow_restrict]
  change ((signalShift 𝕜 U ^ t) (fun k => Γ ((S ^ k) w))) 0 = Γ ((S ^ t) w)
  simp [signalShift_pow_apply]

/-- A polynomial applied to the restricted controller start gives the entire future
output of the same polynomial applied to the exosystem start. -/
theorem signalController_aeval_start (p : 𝕜[X]) :
    (aeval (signalController S Γ w) p (signalStart S Γ w) : ℕ → U) =
      fun t => Γ ((S ^ t) (aeval S p w)) := by
  unfold signalController
  rw [coe_aeval_restrict_apply]
  exact funext fun t => (signalShift_generates_at S Γ w t).polynomial_output p

/-- Failure of observability on the excited span makes the signal span finite-dimensional. -/
theorem signalSpan_finiteDimensional_of_not_observable (h : ¬ ObservableOnOrbit S Γ w) :
    FiniteDimensional 𝕜 (signalSpan S Γ w) := by
  obtain ⟨p, _, hp, hs⟩ := not_observable_iff_shift_witness.mp h
  exact cyclicSpan_finiteDimensional_of_annihilated (fun hz => hs (by simp [hz])) hp

/-- If a polynomial kills the restricted controller start and leaves a nonzero
exosystem state, its degree bounds the dimension of the signal span. -/
theorem signalSpan_finrank_le_natDegree
    (hp : aeval (signalController S Γ w) p (signalStart S Γ w) = 0) (hs : aeval S p w ≠ 0) :
    Module.finrank 𝕜 (signalSpan S Γ w) ≤ p.natDegree := by
  apply cyclicSpan_finrank_le_natDegree (p := p) (fun hz => hs (by simp [hz]))
  exact (coe_aeval_restrict_apply _ p (signalStart S Γ w)).symm.trans (congrArg Subtype.val hp)

/-- Observability on the excited span fails exactly when some polynomial kills the
restricted controller start and leaves a nonzero exosystem state. -/
theorem not_observable_iff_signalController_witness :
    ¬ ObservableOnOrbit S Γ w ↔ ∃ p : 𝕜[X],
      aeval (signalController S Γ w) p (signalStart S Γ w) = 0 ∧ aeval S p w ≠ 0 := by
  constructor
  · intro h
    obtain ⟨p, _, hp, hs⟩ := not_observable_iff_shift_witness.mp h
    exact ⟨p, Subtype.ext ((coe_aeval_restrict_apply _ p (signalStart S Γ w)).trans hp), hs⟩
  · rintro ⟨p, hp, hs⟩ obs
    exact hs (signalController_generates.annihilates_of_observable obs hp)

/-- When observability on the excited span fails, the restricted controller's minimal
polynomial, evaluated at the exosystem step, does not kill the exosystem start. -/
theorem signalController_minpoly_not_annihilates (h : ¬ ObservableOnOrbit S Γ w) :
    aeval S (minpoly 𝕜 (signalController S Γ w)) w ≠ 0 := by
  obtain ⟨p, _, hp, hs⟩ := not_observable_iff_shift_witness.mp h
  have hd : minpoly 𝕜 (signalController S Γ w) ∣ p :=
    minpoly.dvd _ _ (aeval_cyclic_restrict_eq_zero_iff.mpr hp)
  obtain ⟨q, rfl⟩ := hd
  intro hz
  apply hs
  rw [mul_comm, map_mul, Module.End.mul_apply, hz, map_zero]

section ChangeOfCoordinates

variable {V' : Type*} [AddCommGroup V'] [Module 𝕜 V']

/-- A linear change of controller coordinates transports every polynomial image of its start. -/
theorem aeval_conj_apply (e : V ≃ₗ[𝕜] V') (F : Module.End 𝕜 V) (p : 𝕜[X]) (z : V) :
    aeval (e.conj F) p (e z) = e (aeval F p z) := by
  change aeval (e.conjAlgEquiv 𝕜 F) p (e z) = _
  rw [aeval_algHom_apply, LinearEquiv.conjAlgEquiv_apply]
  simp

/-- Changing controller coordinates and transporting the readout preserves generation. -/
theorem generates_conj_iff (e : V ≃ₗ[𝕜] V') :
    Generates (e.conj F) (K.comp e.symm.toLinearMap) (e z) S Γ w ↔ Generates F K z S Γ w := by
  have step (t : ℕ) : ((e.conj F) ^ t) (e z) = e ((F ^ t) z) := by
    simpa using aeval_conj_apply e F (X ^ t) z
  simp [Generates, step]

end ChangeOfCoordinates

section Transfer

universe u
variable {U : Type u} [AddCommGroup U] [Module 𝕜 U] {Γ : W →ₗ[𝕜] U}

/-- Observability on the excited span is equivalent to transfer of start annihilators
from every generating controller in the output space's universe. -/
theorem observable_iff_annihilators_transfer :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
        (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0 := by
  constructor
  · intro obs V _ _ F K z p gen hp
    exact gen.annihilates_of_observable obs hp
  · intro transfer
    by_contra h
    obtain ⟨p, hp, hs⟩ := not_observable_iff_signalController_witness.mp h
    exact hs (transfer _ _ _ _ p signalController_generates hp)

/-- Observability on the excited span is equivalent to transfer of start annihilators
from every finite-dimensional generating controller in the output space's universe. -/
theorem observable_iff_finite_annihilators_transfer :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0 := by
  constructor
  · intro obs V _ _ _ F K z p gen hp
    exact gen.annihilates_of_observable obs hp
  · intro transfer
    by_contra h
    letI := signalSpan_finiteDimensional_of_not_observable h
    obtain ⟨p, hp, hs⟩ := not_observable_iff_signalController_witness.mp h
    exact hs (transfer _ _ _ _ p signalController_generates hp)

/-- The excited span is observable exactly when every finite-dimensional generating
controller in the output space's universe has a minimal polynomial killing the exosystem start. -/
theorem observable_iff_finite_minpoly_annihilates :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V),
        Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0 := by
  constructor
  · intro obs V _ _ _ F K z gen
    exact gen.minpoly_annihilates_of_observable obs
  · intro transfer
    by_contra h
    letI := signalSpan_finiteDimensional_of_not_observable h
    exact signalController_minpoly_not_annihilates h (transfer _ _ _ _ signalController_generates)

end Transfer

/-- The excited span is observable exactly when start annihilators transfer from every
generating controller on finite scalar coordinates. -/
theorem observable_iff_coordinate_annihilators_transfer :
    ObservableOnOrbit S Γ w ↔
      ∀ (n : ℕ) (F : Module.End 𝕜 (Fin n → 𝕜)) (K : (Fin n → 𝕜) →ₗ[𝕜] U)
        (z : Fin n → 𝕜) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0 := by
  constructor
  · intro obs n F K z p gen hp
    exact gen.annihilates_of_observable obs hp
  · intro transfer
    apply observable_iff_finite_annihilators_transfer.mpr
    intro V _ _ _ F K z p gen hp
    let e := (Module.finBasis 𝕜 V).equivFun
    apply transfer _ _ _ _ p ((generates_conj_iff e).mpr gen)
    rw [aeval_conj_apply, hp, map_zero]

/-- The excited span is observable exactly when the minimal polynomial of every generating
controller on finite scalar coordinates kills the exosystem start under the exosystem step. -/
theorem observable_iff_coordinate_minpoly_annihilates :
    ObservableOnOrbit S Γ w ↔
      ∀ (n : ℕ) (F : Module.End 𝕜 (Fin n → 𝕜)) (K : (Fin n → 𝕜) →ₗ[𝕜] U)
        (z : Fin n → 𝕜), Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0 := by
  constructor
  · intro obs n F K z gen
    exact gen.minpoly_annihilates_of_observable obs
  · intro transfer
    apply observable_iff_finite_minpoly_annihilates.mpr
    intro V _ _ _ F K z gen
    let e := (Module.finBasis 𝕜 V).equivFun
    rw [← minpoly.algEquiv_eq (e.conjAlgEquiv 𝕜) F]
    exact transfer _ _ _ _ ((generates_conj_iff e).mpr gen)

section ControllerUniverse

universe u k v

/-- Over a field that is not small in the controller universe, every controller space
in that universe is a subsingleton. -/
theorem subsingleton_of_not_small (h : ¬ Small.{u} 𝕜) (V : Type u)
    [AddCommGroup V] [Module 𝕜 V] : Subsingleton V := by
  by_contra! hV
  obtain ⟨z, hz⟩ := exists_ne (0 : V)
  exact h (small_of_injective (smul_left_injective 𝕜 hz))

/-- The fraction field of the rational polynomial ring in variables indexed by `Type u`
is not small in `Type u`. -/
theorem not_small_fractionRing : ¬ Small.{u} (FractionRing (MvPolynomial (Type u) ℚ)) := by
  intro h
  let R := MvPolynomial (Type u) ℚ
  exact not_small_type.{u, u} (small_of_injective
    ((IsFractionRing.injective R (FractionRing R)).comp MvPolynomial.X_injective))

/-- There is a field in `Type (u + 1)` that is not small in `Type u`. -/
theorem exists_field_not_small : ∃ (𝕜 : Type (u + 1)) (_ : Field 𝕜), ¬ Small.{u} 𝕜 := by
  exact ⟨FractionRing (MvPolynomial (Type u) ℚ), inferInstance, not_small_fractionRing⟩

/-- If the field is not small in `Type u`, no controller on a space in `Type u` generates
the first-coordinate signal of `observation_wall`. -/
theorem not_small_not_generates (h : ¬ Small.{u} 𝕜) :
    let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
    let Γ := LinearMap.fst 𝕜 𝕜 𝕜
    let w : 𝕜 × 𝕜 := (1, 1)
    ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
      (K : V →ₗ[𝕜] 𝕜) (z : V), ¬ Generates F K z S Γ w := by
  intro S Γ w V _ _ F K z gen
  haveI := subsingleton_of_not_small h V
  simpa [Subsingleton.elim z 0, Γ, w] using gen 0

/-- If the field is not small in `Type u`, the excited span is unobservable and start
annihilators transfer from every generating controller on a space in `Type u`, since no such
controller generates the signal (`not_small_not_generates`). -/
theorem not_small_observation_wall (h : ¬ Small.{u} 𝕜) :
    let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
    let Γ := LinearMap.fst 𝕜 𝕜 𝕜
    let w : 𝕜 × 𝕜 := (1, 1)
    ¬ ObservableOnOrbit S Γ w ∧
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
        (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0 := by
  intro S Γ w
  constructor
  · intro obs
    have mem : (0, 1) ∈ cyclicSpan S w :=
      mem_cyclicSpan_iff.mpr ⟨1 - X, by ext <;> simp [S, w]⟩
    have silent (t : ℕ) : Γ ((S ^ t) (0, 1)) = 0 := by
      cases t with
      | zero => rfl
      | succ t => rw [pow_succ, Module.End.mul_apply, show S (0, 1) = 0 by rfl, map_zero, map_zero]
    exact one_ne_zero (congrArg Prod.snd (obs _ mem silent))
  · intro V _ _ F K z p gen _
    exact (not_small_not_generates h V F K z gen).elim

/-- If the field is not small in `Type u`, the same wall holds for finite-dimensional controllers
on spaces in `Type u`. -/
theorem not_small_finite_observation_wall (h : ¬ Small.{u} 𝕜) :
    let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
    let Γ := LinearMap.fst 𝕜 𝕜 𝕜
    let w : 𝕜 × 𝕜 := (1, 1)
    ¬ ObservableOnOrbit S Γ w ∧
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0 := by
  exact ⟨(not_small_observation_wall h).1,
    fun V _ _ _ F K z _ gen _ => (not_small_not_generates h V F K z gen).elim⟩

/-- If the field is not small in `Type u`, the orbit of `observation_wall` is unobservable
yet passes the minimal-polynomial test from every finite-dimensional generating controller
on a space in `Type u`. -/
theorem not_small_minpoly_observation_wall (h : ¬ Small.{u} 𝕜) :
    let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
    let Γ := LinearMap.fst 𝕜 𝕜 𝕜
    let w : 𝕜 × 𝕜 := (1, 1)
    ¬ ObservableOnOrbit S Γ w ∧
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] 𝕜) (z : V),
        Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0 := by
  exact ⟨(not_small_observation_wall h).1,
    fun V _ _ _ F K z gen => (not_small_not_generates h V F K z gen).elim⟩

/-- For every universe `u` there is a field in `Type (u+1)` over which the orbit of
`observation_wall` is unobservable yet passes the transfer test from every controller
on a space in `Type u`. -/
theorem exists_field_observation_wall :
    ∃ (𝕜 : Type (u + 1)) (_ : Field 𝕜),
      let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
      let Γ := LinearMap.fst 𝕜 𝕜 𝕜
      let w : 𝕜 × 𝕜 := (1, 1)
      ¬ ObservableOnOrbit S Γ w ∧
        ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
          (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
          Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0 := by
  obtain ⟨𝕜, inst, h⟩ := exists_field_not_small.{u}
  exact ⟨𝕜, inst, not_small_observation_wall h⟩

variable {𝕜 : Type k} [Field 𝕜] {U W : Type*}
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup W] [Module 𝕜 W]
  {S : Module.End 𝕜 W} {Γ : W →ₗ[𝕜] U} {w : W}

/-- Observability is equivalent to transfer of start annihilators from every finite-dimensional
generating controller on a space in `Type u` when the field is small in `Type u`. -/
theorem observable_iff_finite_annihilators_transfer_of_small [Small.{u} 𝕜] :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0 := by
  constructor
  · intro obs V _ _ _ F K z p gen hp
    exact gen.annihilates_of_observable obs hp
  · intro transfer
    apply observable_iff_coordinate_annihilators_transfer.mpr
    intro n F K z p gen hp
    let e : (Fin n → 𝕜) ≃ₗ[𝕜] Shrink.{u} (Fin n → 𝕜) := (Shrink.linearEquiv 𝕜 _).symm
    apply transfer _ _ _ _ p ((generates_conj_iff e).mpr gen)
    rw [aeval_conj_apply, hp, map_zero]

/-- Observability is equivalent to transfer of start annihilators from every generating
controller on a space in `Type u` when the field is small in `Type u`. -/
theorem observable_iff_annihilators_transfer_of_small [Small.{u} 𝕜] :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
        (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0 := by
  constructor
  · intro obs V _ _ F K z p gen hp
    exact gen.annihilates_of_observable obs hp
  · intro transfer
    exact observable_iff_finite_annihilators_transfer_of_small.mpr (fun V _ _ _ => transfer V)

/-- When the field is small in `Type u`, the excited span is observable exactly when every
finite-dimensional generating controller on a space in `Type u` has a minimal polynomial
that annihilates the exosystem start under the exosystem step. -/
theorem observable_iff_finite_minpoly_annihilates_of_small [Small.{u} 𝕜] :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V),
        Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0 := by
  constructor
  · intro obs V _ _ _ F K z gen
    exact gen.minpoly_annihilates_of_observable obs
  · intro transfer
    apply observable_iff_coordinate_minpoly_annihilates.mpr
    intro n F K z gen
    let e : (Fin n → 𝕜) ≃ₗ[𝕜] Shrink.{u} (Fin n → 𝕜) := (Shrink.linearEquiv 𝕜 _).symm
    rw [← minpoly.algEquiv_eq (e.conjAlgEquiv 𝕜) F]
    exact transfer _ _ _ _ ((generates_conj_iff e).mpr gen)

/-- For the orbit of `observation_wall`, transfer from all controllers in `Type u`
characterizes observability exactly when the field is small in `Type u`. -/
theorem small_iff_transfer_characterizes :
    let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
    let Γ := LinearMap.fst 𝕜 𝕜 𝕜
    let w : 𝕜 × 𝕜 := (1, 1)
    Small.{u} 𝕜 ↔ (ObservableOnOrbit S Γ w ↔
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
        (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0) := by
  intro S Γ w
  constructor
  · intro h
    exact observable_iff_annihilators_transfer_of_small
  · intro characterizes
    by_contra h
    obtain ⟨unobservable, transfer⟩ := not_small_observation_wall h
    exact unobservable (characterizes.mpr transfer)

/-- Observability is equivalent to transfer of start annihilators from every finite-dimensional
generating controller on a space in a universe at least the field's. -/
theorem observable_iff_finite_annihilators_transfer_max :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0 := by
  haveI : Small.{max k v} 𝕜 := small_max 𝕜
  exact observable_iff_finite_annihilators_transfer_of_small

/-- Observability is equivalent to transfer of start annihilators from every generating
controller on a space in a universe at least the field's. -/
theorem observable_iff_annihilators_transfer_max :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
        (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0 := by
  haveI : Small.{max k v} 𝕜 := small_max 𝕜
  exact observable_iff_annihilators_transfer_of_small

/-- Fix a controller universe at least the field's. The excited span is observable exactly
when every finite-dimensional generating controller in that universe has a minimal polynomial
that annihilates the exosystem start under the exosystem step. -/
theorem observable_iff_finite_minpoly_annihilates_max :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V),
        Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0 := by
  haveI : Small.{max k v} 𝕜 := small_max 𝕜
  exact observable_iff_finite_minpoly_annihilates_of_small

end ControllerUniverse

/-- Sequences with values in a nontrivial output space form an infinite-dimensional space. -/
theorem not_finiteDimensional_signalSpace [Nontrivial U] : ¬ FiniteDimensional 𝕜 (ℕ → U) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  exact Module.Finite.not_linearIndependent_of_infinite (R := 𝕜) _
    (Pi.linearIndependent_single_of_ne_zero (fun _ : ℕ => hv))

/-- For a generated signal, an excited mode `S w = μ • w` observed by `Γ w ≠ 0` makes
`μ` a root of every polynomial killing the controller start. No observability on the span is
needed. The eigenvalue form below additionally assumes a finite-dimensional controller. -/
theorem Generates.isRoot_of_observed_mode (h : Generates F K z S Γ w)
    {μ : 𝕜} (mode : S w = μ • w) (seen : Γ w ≠ 0) (hp : aeval F p z = 0) :
    p.IsRoot μ := by
  have eq := h.polynomial_output p
  rw [hp, map_zero, Module.End.aeval_apply_of_mem_apply_eq_smul mode, map_smul] at eq
  exact (smul_eq_zero.mp eq.symm).resolve_right seen

/-- For a finite-dimensional controller generating the signal, an excited mode `S w = μ • w`
observed by `Γ w ≠ 0` makes `μ` a controller eigenvalue. No observability on the span is needed. -/
theorem Generates.hasEigenvalue_of_observed_mode [FiniteDimensional 𝕜 V]
    (h : Generates F K z S Γ w) {μ : 𝕜} (mode : S w = μ • w) (seen : Γ w ≠ 0) :
    F.HasEigenvalue μ :=
  Module.End.hasEigenvalue_of_isRoot (h.isRoot_of_observed_mode mode seen (by simp))

section ClosedLoop

variable {P Y : Type*} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup Y] [Module 𝕜 Y]

/-- If the controller update adds a linear image of the error and every error vanishes
from time zero, the state at each time is a power of the controller step on its start. -/
theorem controller_of_zero_error {G : Y →ₗ[𝕜] V} {e : ℕ → Y} {c : ℕ → V}
    (update : ∀ t, c (t + 1) = F (c t) + G (e t)) (zeroError : ∀ t, e t = 0)
    (t : ℕ) : c t = (F ^ t) (c 0) := by
  induction t with
  | zero => simp
  | succ t ih => simp [update t, zeroError t, ih, pow_succ', Module.End.mul_apply]

/-- On a closed-loop course with zero error and exact tracking of Π, an injective input
map and the regulator equation along the exosystem orbit identify the controller output
at every step. -/
theorem generates_of_zero_error_tracking {A : Module.End 𝕜 P} {B : U →ₗ[𝕜] P}
    {E trackMap : W →ₗ[𝕜] P} {C : P →ₗ[𝕜] Y} {D : W →ₗ[𝕜] Y} {G : Y →ₗ[𝕜] V}
    {x : ℕ → P} {c : ℕ → V}
    (plant : ∀ t, x (t + 1) = A (x t) + B (K (c t)) + E ((S ^ t) w))
    (controller : ∀ t, c (t + 1) = F (c t) + G (C (x t) + D ((S ^ t) w)))
    (zeroError : ∀ t : ℕ, C (x t) + D ((S ^ t) w) = 0)
    (track : ∀ t : ℕ, x t = trackMap ((S ^ t) w)) (inj : Function.Injective B)
    (regulator : ∀ t : ℕ, trackMap (S ((S ^ t) w)) =
      A (trackMap ((S ^ t) w)) + B (Γ ((S ^ t) w)) + E ((S ^ t) w)) :
    Generates F K (c 0) S Γ w := by
  intro t
  rw [← controller_of_zero_error controller zeroError t]
  apply inj
  have eq := plant t
  rw [track (t + 1), pow_succ', Module.End.mul_apply, regulator t, track t] at eq
  exact add_left_cancel (add_right_cancel eq.symm)

/-- With all spaces scalar, take the plant maps, tracking map, error maps and feedback
gain zero. Take identity controller and exosystem steps and readouts, zero plant and
controller courses, and exosystem start one. Both updates, zero error, tracking and the
orbit regulator equation hold, but the input map is noninjective and generation fails. -/
theorem noninjective_input_tracking_without_generation :
    let Z : Module.End 𝕜 𝕜 := 0
    let I : Module.End 𝕜 𝕜 := 1
    let x : ℕ → 𝕜 := fun _ => 0
    let c : ℕ → 𝕜 := fun _ => 0
    let v : ℕ → 𝕜 := fun t => (I ^ t) 1
    ¬ Function.Injective Z ∧
    (∀ t, x (t + 1) = Z (x t) + Z (I (c t)) + Z (v t)) ∧
    (∀ t, c (t + 1) = I (c t) + Z (Z (x t) + Z (v t))) ∧
    (∀ t, Z (x t) + Z (v t) = 0) ∧ (∀ t, x t = Z (v t)) ∧
    (∀ t, Z (I (v t)) = Z (Z (v t)) + Z (I (v t)) + Z (v t)) ∧
    ¬ Generates I I (c 0) I I 1 := by
  dsimp only
  refine ⟨fun h => zero_ne_one (h (show (0 : Module.End 𝕜 𝕜) 0 = (0 : Module.End 𝕜 𝕜) 1 by rfl)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (intro t; simp) | (intro h; simpa using h 0)

end ClosedLoop

/-- For a fixed start and either kind of silent exosystem, generation is exactly
silence along the controller orbit. -/
theorem generates_silent_iff (silent : Γ = 0 ∨ w = 0) :
    Generates F K z S Γ w ↔ ∀ t : ℕ, K ((F ^ t) z) = 0 := by
  rcases silent with rfl | rfl <;> simp [Generates]

/-- If the exosystem readout or start is zero, every controller generates its signal
from controller start zero. -/
theorem zero_start_generates_silent (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U)
    (silent : Γ = 0 ∨ w = 0) : Generates F K 0 S Γ w :=
  (generates_silent_iff silent).2 (by simp)

/-- With scalar identity steps, the identity controller readout from start one fails to
match either the zero readout from start one or the identity readout from start zero. -/
theorem silent_prescribed_start_fails :
    ¬ Generates (1 : Module.End 𝕜 𝕜) LinearMap.id 1 1 (0 : Module.End 𝕜 𝕜) 1 ∧
    ¬ Generates (1 : Module.End 𝕜 𝕜) LinearMap.id 1 1 (1 : Module.End 𝕜 𝕜) 0 := by
  constructor <;> intro h <;> simpa using h 0

/-- On the pair (1,1), keep the first coordinate and erase the second at each step.
The scalar identity controller and readout started at one generate its constant-one
first-coordinate signal. The polynomial X−1 kills the controller start but leaves a
nonzero second coordinate in the exosystem, so the excited span is unobservable. -/
theorem observation_wall :
    let I : Module.End 𝕜 𝕜 := 1
    let S := I.prodMap (0 : Module.End 𝕜 𝕜)
    let Γ := LinearMap.fst 𝕜 𝕜 𝕜
    let w : 𝕜 × 𝕜 := (1, 1)
    let p : 𝕜[X] := X - 1
    Generates I I 1 S Γ w ∧ aeval I p 1 = 0 ∧ aeval S p w ≠ 0 ∧
      ¬ ObservableOnOrbit S Γ w := by
  intro I S Γ w p
  have gen : Generates I I 1 S Γ w := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simpa [pow_succ', Module.End.mul_apply, S, Γ, I] using ih
  have hp : aeval I p 1 = 0 := by simp [I, p]
  have nz : aeval S p w ≠ 0 := by
    intro eq
    have coord := congrArg Prod.snd eq
    simp [S, w, p, I] at coord
  exact ⟨gen, hp, nz, fun obs => nz (gen.annihilates_of_observable obs hp)⟩

/-- On scalar spaces take both starts one, both readouts zero, controller step zero and
exosystem step one. Generation holds and the excited eigenvector at one is unobserved.
X kills the controller start, one is not its root, and the controller has no eigenvalue one. -/
theorem unobserved_mode_wall :
    let F : Module.End 𝕜 𝕜 := 0
    let S : Module.End 𝕜 𝕜 := 1
    let Γ : Module.End 𝕜 𝕜 := 0
    Generates F Γ 1 S Γ 1 ∧ S 1 = (1 : 𝕜) • (1 : 𝕜) ∧ Γ 1 = 0 ∧
      aeval F (X : 𝕜[X]) 1 = 0 ∧ ¬ (X : 𝕜[X]).IsRoot 1 ∧ ¬ F.HasEigenvalue 1 := by
  intro F S Γ
  refine ⟨fun _ => rfl, by simp [S], rfl, by simp [F], by simp [Polynomial.IsRoot], ?_⟩
  intro ev
  obtain ⟨v, hv, hn⟩ := ev.exists_hasEigenvector
  exact hn (by simpa [F] using (Module.End.mem_eigenspace_iff.mp hv).symm)

section Rotation

abbrev Plane := Fin 2 → ℝ

/-- Counterclockwise quarter-turn in the standard coordinates. -/
noncomputable def rotation : Module.End ℝ Plane :=
  (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin

abbrev firstCoord : Plane →ₗ[ℝ] ℝ := LinearMap.proj 0

/-- At every real coordinate pair, the quarter-turn sends `(x,y)` to `(-y,x)`. -/
theorem rotation_coords (v : Plane) :
    rotation v 0 = -v 1 ∧ rotation v 1 = v 0 := by
  simp [rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The first two samples detect the entire plane for the quarter-turn. -/
theorem rotation_observable (w : Plane) : ObservableOnOrbit rotation firstCoord w := by
  intro u _ hu
  have h₀ : u 0 = 0 := by simpa [firstCoord] using hu 0
  have h₁ : rotation u 0 = 0 := by simpa [firstCoord] using hu 1
  rw [(rotation_coords u).1, neg_eq_zero] at h₁
  funext i
  fin_cases i <;> assumption

/-- For any one-dimensional real controller space, linear step, linear scalar readout and
controller start, generation of the first-coordinate quarter-turn signal fails at every
nonzero exosystem start. -/
theorem rotation_not_generated_in_dimension_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dim : Module.finrank ℝ V = 1) (F : Module.End ℝ V) (K : V →ₗ[ℝ] ℝ) (z : V)
    {w : Plane} (hw : w ≠ 0) : ¬ Generates F K z rotation firstCoord w := by
  intro h
  obtain ⟨a, ha⟩ : ∃ a : ℝ, F z = a • z := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · obtain ⟨a, eq⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp dim (F z)
      exact ⟨a, eq.symm⟩
  have hp : aeval F (X - C a) z = 0 := by simp [Module.algebraMap_end_apply, ha]
  have hs := h.annihilates_of_observable (rotation_observable w) hp
  have mode : rotation w = a • w := sub_eq_zero.mp (by simpa [Module.algebraMap_end_apply] using hs)
  have eq₀ := congrFun mode 0
  have eq₁ := congrFun mode 1
  change rotation w 0 = a * w 0 at eq₀
  change rotation w 1 = a * w 1 at eq₁
  rw [(rotation_coords w).1] at eq₀
  rw [(rotation_coords w).2] at eq₁
  have product : (1 + a * a) * w 1 = 0 := by linear_combination -(eq₀) - a * eq₁
  have pos : 0 < 1 + a * a := by nlinarith [sq_nonneg a]
  have h₁ := (mul_eq_zero.mp product).resolve_left pos.ne'
  apply hw
  funext i
  fin_cases i
  · simpa [h₁] using eq₁
  · exact h₁

/-- The real coordinate plane has dimension two, and the quarter-turn with its
first-coordinate readout generates its own signal from each start. -/
theorem rotation_generated_in_dimension_two (w : Plane) :
    Module.finrank ℝ Plane = 2 ∧ Generates rotation firstCoord w rotation firstCoord w :=
  ⟨Module.finrank_fin_fun ℝ, fun _ => rfl⟩

end Rotation

section CoreKernelBridge

variable {𝕜 V U W : Type*} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup U] [Module 𝕜 U]
  [AddCommGroup W] [Module 𝕜 W]

/-- Output-trace agreement on the excited orbit span `cyclicSpan S w`. -/
def outputAgreeOnSpan (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W)
    (u₁ u₂ : cyclicSpan S w) : Prop :=
  ∀ t : ℕ, Γ ((S ^ t) u₁.1) = Γ ((S ^ t) u₂.1)

/-- **Observability as Core Kernel I Modal Closure (`observableOnOrbit_iff_zero_closed_outputAgree`):**
`ObservableOnOrbit S Γ w` holds iff `{u | u.1 = 0}` is `Becoming.Kernel.Modal.Closed` under
output-trace agreement on `cyclicSpan S w`. -/
theorem observableOnOrbit_iff_zero_closed_outputAgree
    (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) :
    ObservableOnOrbit S Γ w ↔
      Becoming.Kernel.Modal.Closed (outputAgreeOnSpan S Γ w) (fun u => u.1 = 0) := by
  constructor
  · intro obs u₁ hu₁ u₂ hAgree
    apply obs u₂.1 u₂.2
    intro t
    have hEq := (hAgree t).symm
    simpa [hu₁] using hEq
  · intro hClosed u hu hZero
    have h0 : (⟨0, Submodule.zero_mem _⟩ : cyclicSpan S w).1 = 0 := rfl
    have hAgree : outputAgreeOnSpan S Γ w ⟨0, Submodule.zero_mem _⟩ ⟨u, hu⟩ := by
      intro t
      simpa using (hZero t).symm
    exact hClosed ⟨0, Submodule.zero_mem _⟩ h0 ⟨u, hu⟩ hAgree

/-- **Exact Zero-State Certificate Equivalence (`observableOnOrbit_iff_factorizing_zero_cert`):**
Directly instantiates `Becoming.Kernel.Modal.factorizing_cert_iff_closed`. -/
theorem observableOnOrbit_iff_factorizing_zero_cert
    (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) :
    ObservableOnOrbit S Γ w ↔
      ∃ cert : cyclicSpan S w → Prop,
        Becoming.Kernel.Modal.Closed (outputAgreeOnSpan S Γ w) cert ∧
        ∀ u, cert u ↔ u.1 = 0 :=
  (observableOnOrbit_iff_zero_closed_outputAgree S Γ w).trans
    Becoming.Kernel.Modal.factorizing_cert_iff_closed.symm

/-- **Unobservable-Mode Refutation (`not_observableOnOrbit_refutes_closed_cert`):**
Whenever observability fails on `cyclicSpan S w`, `Becoming.Kernel.Modal.agree_refutes_closed_cert`
refutes every output-agreement-closed sound-and-complete zero-state certificate. -/
theorem not_observableOnOrbit_refutes_closed_cert
    {S : Module.End 𝕜 W} {Γ : W →ₗ[𝕜] U} {w : W}
    (hNotObs : ¬ ObservableOnOrbit S Γ w)
    (cert : cyclicSpan S w → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed (outputAgreeOnSpan S Γ w) cert) :
    ¬ ((∀ u, u.1 = 0 → cert u) ∧ (∀ u, cert u → u.1 = 0)) := by
  classical
  have hEx : ∃ u : cyclicSpan S w, (∀ t : ℕ, Γ ((S ^ t) u.1) = 0) ∧ u.1 ≠ 0 := by
    by_contra hAll
    apply hNotObs
    intro u hu hZero
    by_contra hNe
    exact hAll ⟨⟨u, hu⟩, hZero, hNe⟩
  obtain ⟨u, hZero, hNe⟩ := hEx
  have hAgree : outputAgreeOnSpan S Γ w ⟨0, Submodule.zero_mem _⟩ u := by
    intro t
    simpa using (hZero t).symm
  exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := outputAgreeOnSpan S Γ w)
    (PropU := fun x : cyclicSpan S w => x.1 = 0)
    hAgree rfl hNe cert hClosed).2.2

end CoreKernelBridge
end Becoming.LinearInternalModel
