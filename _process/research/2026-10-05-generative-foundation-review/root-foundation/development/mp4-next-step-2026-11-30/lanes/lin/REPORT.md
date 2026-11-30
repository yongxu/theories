# MP4 · Linear internal model

## 1. What the lane proves

Over a field, if the controller and exosystem produce the same output at every time, every polynomial killing the controller start kills every shifted exosystem output. Observability on the excited span makes its restricted minimal polynomial divide every such polynomial, including the minimal polynomial of a finite-dimensional controller. If observability fails, the shift on the output sequence generates the signal and has a start annihilator that leaves a nonzero exosystem state. For a finite-dimensional controller, generation from an exosystem eigenvector with nonzero output forces its eigenvalue to occur in the controller. On a tracked closed-loop course, zero error from time zero gives generation when the plant input map is injective and the regulator equation holds along the exosystem orbit.

## 2. Theorems and proof dependencies

Names are relative to `Becoming.LinearInternalModel`. Write `H` for generation from the specified starts, `M` for the span of the vectors `S^t w`, and `O` for observability on `M`. An annihilator of `z` means a polynomial `p` with `p(F)z = 0`.

| Theorem | Statement | Main proof dependencies |
|---|---|---|
| `Generates.polynomial_output` | Under `H`, `K(p(F)z) = Γ(p(S)w)` for every polynomial. | `Polynomial.induction_on'`, `Polynomial.aeval_monomial`, linearity |
| `aeval_apply_pow` | For every `S,p,t,w`, `p(S) S^t w = S^t p(S)w`. | Polynomial multiplication commutes, and `aeval` preserves products and powers. |
| `Generates.annihilates_shifted_output` | Under `H`, each annihilator of `z` gives `Γ(p(S) S^t w) = 0` at every time. | `polynomial_output` at `X^t * p`, `aeval_apply_pow` |
| `aeval_mem_cyclicSpan` | For every polynomial, `p(S)w ∈ M`. | `Polynomial.induction_on'`, `Polynomial.aeval_monomial`, `Submodule.subset_span`, closure under addition and scaling |
| `Generates.annihilates_of_observable` | Under `H` and `O`, every annihilator of `z` kills `w` under `S`. | `aeval_mem_cyclicSpan`, `aeval_apply_pow`, `annihilates_shifted_output` |
| `Generates.minpoly_annihilates_of_observable` | Under `H` and `O`, with finite-dimensional controller, `(minpoly 𝕜 F)(S)w = 0`. | `annihilates_of_observable`, `minpoly.aeval` |
| `cyclicSpan_invariant` | `S` maps `M` into itself. | `Submodule.span_le`, `Submodule.subset_span`, `pow_succ'` |
| `Generates.cyclic_minpoly_dvd` | Under `H` and `O`, the minimal polynomial of `S` restricted to `M` divides every annihilator of `z`. | `annihilates_of_observable`, `aeval_apply_pow`, `Submodule.span_le`, `Module.End.pow_restrict`, `polynomial_output`, `minpoly.dvd` |
| `Generates.cyclic_minpoly_dvd_minpoly` | Under `H` and `O`, if the controller is finite-dimensional, the minimal polynomial of the restriction to `M` divides the controller minimal polynomial. | `cyclic_minpoly_dvd`, `minpoly.aeval` |
| `mem_cyclicSpan_iff` | A state belongs to `M` exactly when it equals `p(S)w` for some polynomial. | `LinearMap.applyₗ`, `Submodule.span_le`, evaluation of `X^t`, `aeval_mem_cyclicSpan` |
| `signalShift_pow_apply` | After `n` shifts of any sequence, its sample at `t` is the original sample at `t+n`. | `pow_succ'`, `Module.End.mul_apply`, induction |
| `signalShift_generates_at` | From the sequence `f(k) = Γ(S^k w)`, the shift with readout at index `t` generates the signal of `S,w` with readout `Γ ∘ S^t`. | `signalShift_pow_apply`, `pow_add`, `Module.End.mul_apply` |
| `not_observable_iff_shift_witness` | Observability on `M` fails iff some polynomial kills the output-sequence start of the generating shift controller read at index zero and leaves `p(S)w ≠ 0`. | `mem_cyclicSpan_iff`, `signalShift_generates_at`, `polynomial_output`, `annihilates_of_observable` |
| `Generates.isRoot_of_observed_mode` | Under `H`, if `S w = μ • w` and `Γ w ≠ 0`, every annihilator of `z` has root `μ`. | `polynomial_output`, `Module.End.aeval_apply_of_mem_apply_eq_smul`, `smul_eq_zero` |
| `Generates.hasEigenvalue_of_observed_mode` | Under the same generation and mode premises, finite-dimensional `F` has eigenvalue `μ`. | `isRoot_of_observed_mode`, `minpoly.aeval`, `Module.End.hasEigenvalue_of_isRoot` |
| `controller_of_zero_error` | If `c(t+1) = F(c t) + G(e t)` and every error vanishes from time zero, then `c t = F^t(c 0)` for every `t`. | Induction, `map_zero`, `pow_succ'`, `Module.End.mul_apply` |
| `generates_of_zero_error_tracking` | Under the stated plant and controller updates, zero error, `x t = Π(S^t w)`, injective `B`, and `Π S = A Π + B Γ + E` on the orbit of `w`, generation holds from `c 0,w`. | `controller_of_zero_error`, `pow_succ'`, additive cancellation, injectivity of `B` |
| `noninjective_input_tracking_without_generation` | With scalar identity controller and exosystem steps and readouts, zero plant, tracking, error and feedback maps, zero plant and controller courses, and exosystem start one, all course premises hold, the input map is noninjective, and generation fails. | Zero and identity map evaluation, `zero_ne_one`, generation at time zero |
| `generates_silent_iff` | If `Γ = 0` or `w = 0`, then `H` holds exactly when `K(F^t z) = 0` for all `t`. | Unfolding `Generates`, linearity at zero |
| `zero_start_generates_silent` | If `Γ = 0` or `w = 0`, every pair `F,K` generates from controller start zero. | `noninjective_input_tracking_without_generation` | With scalar identity controller and exosystem steps and readouts, zero plant, tracking, error and feedback maps, zero plant and controller courses, and exosystem start one, all course premises hold, the input map is noninjective, and generation fails. | Zero and identity map evaluation, `zero_ne_one`, generation at time zero |
| `generates_silent_iff`, `map_zero` |
| `silent_prescribed_start_fails` | The scalar identity controller and readout started at one fail to generate for `S = 1` in both cases `(Γ,w) = (0,1), (1,0)`. | Generation at time zero, `one_ne_zero` |
| `observation_wall` | From `w = (1,1)` with `S(x,y) = (x,0)` and first-coordinate readout, the identity scalar controller and readout from one generate the signal. The polynomial `X−1` kills the controller start and survives on `w`, witnessing failure of `O`. | `pow_succ'`, `Module.End.mul_apply`, coordinate evaluation of `LinearMap.prodMap`, `annihilates_of_observable` |
| `unobserved_mode_wall` | For scalar starts one, zero readouts, `F = 0` and `S = 1`, generation holds. The excited mode at one is unobserved, `X` kills the controller start, `X(1) ≠ 0`, and one is absent from the controller eigenvalues. | Polynomial evaluation of `X`, `Module.End.HasEigenvalue.exists_hasEigenvector`, `Module.End.mem_eigenspace_iff` |
| `rotation_coords` | The given real matrix sends `(x,y)` to `(-y,x)`. | `Matrix.mulVecLin_apply`, `Matrix.mulVec`, `Fin.sum_univ_two` |
| `rotation_observable` | For every quarter-turn start, first-coordinate observation satisfies `O`. | Time-zero and time-one outputs, `rotation_coords`, cases on `Fin 2` |
| `rotation_not_generated_in_dimension_one` | For every real controller space of dimension one, every `F,K,z`, and every nonzero rotation start, generation fails. | `finrank_eq_one_iff_of_nonzero'`, `annihilates_of_observable` at `X - C a`, `rotation_observable`, `rotation_coords`, positivity of `1 + a²` |
| `rotation_generated_in_dimension_two` | The coordinate plane has real dimension two, and the rotation with its first-coordinate readout generates its signal from every start. | `Module.finrank_fin_fun`, reflexivity at each time |

Lean also emitted `Generates.eq_1` and `rotation.eq_1`, the defining equations for output equality at every time and for the quarter-turn matrix map.

## 3. Last build

**Clean.** The guarded Lean 4.30.0-rc2 build exited 0 with warnings treated as errors. The module was compiled to a lane-local olean and reimported for the axiom check. The count was **27 authored theorems, 29 including the two generated equations**. Across all module declarations the axiom set was exactly `propext`, `Classical.choice`, and `Quot.sound`. [Build log](build.log)

SHA-256 of [LinearInternalModel.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/LinearInternalModel.lean) is `904ad98ab7a7f2dd0540d8e7aa9652c7d1dd63c8eceff8d58407efe3a93dcd8e`.

## 4. Frozen targets

1. **Proved.** `Generates` is output equality at all natural times, including zero.
2. **Proved.** Annihilators transfer to every shifted output.
3. **Proved and pushed further.** Observability gives state annihilation, the finite-dimensional controller corollary, and divisibility on the excited span. Divisibility for an arbitrary start annihilator uses no dimension bound. The docstring explains the infinite-dimensional cyclic case, where the restricted minimal polynomial is zero. The converse is proved by exhibiting a generating controller whenever observability fails.
4. **Proved.** A mode with nonzero output gives the root conclusion and, for a finite-dimensional controller, the eigenvalue conclusion.
5. **Proved.** Zero error yields the autonomous controller course. Exact tracking, the regulator equation along the orbit, and input injectivity identify the input along that course. The noninjective scalar example checks every other premise.
6. **Corrected and proved as an iff.** Silence of the required signal allows every controller to generate from zero. At a prescribed start its own output must vanish at every time. The scalar witnesses in `silent_prescribed_start_fails` fail already at time zero, where the controller outputs one and the exosystem outputs zero. Separate observation and mode witnesses satisfy generation and exhibit the failed state, root and eigenvalue conclusions.
7. **Proved.** Every nonzero quarter-turn start rules out dimension one. The explicit two-dimensional realization works for every start.

## 5. What was already in stock

MP2's `InternalModel.held_runs_frozen` gives the frozen iterate formula from step one under holding. Its `world_of_frozen` gives equality of world parts at equal frozen iterates under holding and detection. These supply the interpretation. The zero-error identity is proved by induction in this file. The linear proofs use Mathlib directly, including its polynomial evaluation on an eigenvector, its minimal-polynomial divisibility lemma, and its passage from a minimal-polynomial root to an eigenvalue. The stock and record sweep found no existing linear result with the generation and cyclic-observability premises.

## 6. What stays open

Regulation that survives perturbations of the plant remains open here. The closed-loop proof assumes exact tracking and zero error on the specified course.

## After the confirm read (row owner, by hand)

Two docstrings were reworded and no statement changed. The divisibility theorem's remark on an infinite-dimensional excited span is marked as argued, not proved in Lean. The converse's docstring says that its witness controller is the shift on the space of output sequences, which is infinite-dimensional, and that a finite-dimensional controller for which the transfer fails is not constructed. The file is recompiled at assembly.
