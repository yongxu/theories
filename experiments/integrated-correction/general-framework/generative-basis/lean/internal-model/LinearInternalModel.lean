import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Polynomial constraints on a controller generating one input course

Equality of two linear output courses extends by linearity to every polynomial
in their step maps. Observability on the span of the excited orbit then transfers
a controller-state annihilator to the exosystem on that span. Without any observability
premise, an excited mode of a generated signal that is observed (`S w = μ • w`, `Γ w ≠ 0`)
is a root of every polynomial killing the controller start, and an eigenvalue of a
finite-dimensional controller (`Generates.isRoot_of_observed_mode`,
`Generates.hasEigenvalue_of_observed_mode`). If observability fails, the shift on the
output sequence generates the signal and has a start annihilator that leaves a nonzero
exosystem state.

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

/-- With generation and observability on the excited span, the minimal polynomial of the
restricted exosystem divides every polynomial killing the controller start. No dimension is
assumed. Argued here, not proved in Lean: if the excited span is infinite-dimensional, its cyclic
generator admits no nonzero annihilator (a monic relation of degree d would put every iterate in
the span of the first d iterates), so Mathlib's minimal polynomial of the restriction is zero and
the divisibility says that the only polynomial killing the controller start is zero. -/
theorem Generates.cyclic_minpoly_dvd (h : Generates F K z S Γ w)
    (obs : ObservableOnOrbit S Γ w) (hp : aeval F p z = 0) :
    minpoly 𝕜 (S.restrict (cyclicSpan_invariant S w)) ∣ p := by
  have hw := h.annihilates_of_observable obs hp
  have incl : cyclicSpan S w ≤ LinearMap.ker (aeval S p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    change aeval S p ((S ^ t) w) = 0
    rw [aeval_apply_pow, hw, map_zero]
  apply minpoly.dvd
  apply LinearMap.ext
  intro u
  have gen : Generates (S.restrict (cyclicSpan_invariant S w)) (cyclicSpan S w).subtype u
      S LinearMap.id u.val := fun t => by rw [Module.End.pow_restrict]; rfl
  exact Subtype.ext ((gen.polynomial_output p).trans (incl u.property))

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

/-- Observability on the excited span fails exactly when, for one controller that always
generates the signal, some polynomial kills its start while leaving a nonzero exosystem state.
The controller is the shift on the space of output sequences `ℕ → U`, read at zero and started
at the exosystem's own output sequence; it generates the signal whatever `S`, `Γ` and `w` are
(`signalShift_generates_at`), so the `Generates` conjunct carries no condition. With
`annihilates_of_observable` this makes observability on the excited span exactly the premise
under which annihilators transfer for every controller. The witness's state space `ℕ → U` is
infinite-dimensional unless `U` is zero (argued, not proved here). For an arbitrary unobservable
exosystem no finite-dimensional controller for which the transfer fails is constructed;
`observation_wall` gives one, a scalar controller, for one exosystem. -/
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
end Becoming.LinearInternalModel
