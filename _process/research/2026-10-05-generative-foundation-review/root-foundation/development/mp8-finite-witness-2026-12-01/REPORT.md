# Row MP8: the implementer's report

*The implementer's report, as returned (GPT Astra through `cx`), with its two links into the working folder replaced by plain text. In round two it shows `exists_surjective_cyclicSpan_of_annihilated` as private; the coordinator made it public before the last build, so the file has no private declaration.*

**T1–T7 are proved.** When observability fails on the excited span, the shifts of the output sequence span a finite-dimensional generating controller. Its minimal polynomial kills the controller start and leaves a nonzero state when evaluated at the exosystem step and applied to the exosystem start. This gives a witness for every unobservable excited span, with no dimension assumption on the exosystem or output space. The Lean source is `internal-model/LinearInternalModel.lean`.

## Targets and proofs

The full Lean statements appear once below, in the statement diff. Throughout, `𝕜` is a field, `W` and `U` are `𝕜`-modules with additive commutative group structures, `S : Module.End 𝕜 W`, `Γ : W →ₗ[𝕜] U`, and `w : W`. In the three universal equivalences, `U : Type u` and the quantified controller space `V : Type u` share the same universe.

**Two cyclic-span helpers**

- `coe_aeval_restrict_apply` uses `Module.End.pow_restrict` to match every power under inclusion, then `Generates.polynomial_output` to match every polynomial.
- `aeval_cyclic_restrict_eq_zero_iff` evaluates the zero restriction at the start in one direction. In the other, `aeval_apply_pow` puts every iterate in the kernel, so `Submodule.span_le` puts the whole span there.

**T1. Proved as stated, including the converse.**

- `cyclicSpan_finiteDimensional_of_annihilated` represents each state by a polynomial using `mem_cyclicSpan_iff`. The remainder has the same value at the start by `EuclideanDomain.mod_add_div'`, and lies in `degreeLT` by `degree_mod_lt`. The result follows from `degreeLTEquiv` and `Module.Finite.of_surjective`.
- `cyclicSpan_finiteDimensional_iff` takes the restricted step’s minimal polynomial as the converse witness, using `Algebra.IsIntegral.isIntegral`, `minpoly.ne_zero`, `minpoly.aeval`, and `aeval_cyclic_restrict_eq_zero_iff`.

**T2. Proved as stated, with equality of the underlying sequences.**

- `signalSpan` is `cyclicSpan` of the output sequence under `signalShift`.
- `signalController` restricts the shift using `cyclicSpan_invariant`.
- `signalReadout` composes the submodule inclusion with `LinearMap.proj 0`.
- `signalStart` is the original output sequence. Its membership follows from `aeval_mem_cyclicSpan` at the constant polynomial one.
- `signalController_generates` uses `Module.End.pow_restrict` and `signalShift_pow_apply` to identify sample zero after `t` steps with the original sample at `t`.
- `signalController_aeval_start` removes the restriction with `coe_aeval_restrict_apply`, then applies `Generates.polynomial_output` to `signalShift_generates_at` at each index.

**T3. Both statements proved as stated.**

- `signalSpan_finiteDimensional_of_not_observable` takes the annihilator from `not_observable_iff_shift_witness`. Its nonzero exosystem image forces the polynomial to be nonzero, so T1 applies.
- `not_observable_iff_signalController_witness` carries that annihilator to the restriction by `coe_aeval_restrict_apply` and `Subtype.ext`. The reverse implication uses `signalController_generates` and `Generates.annihilates_of_observable`.

**T4. Both equivalences proved as stated.**

- `observable_iff_annihilators_transfer` uses `Generates.annihilates_of_observable` forwards and instantiates universal transfer at the T3 witness backwards.
- `observable_iff_finite_annihilators_transfer` uses the same two implications, with T3 supplying the finite-dimensional instance for the witness.

**T5. Proved in both directions.**

- `cyclic_minpoly_eq_zero_iff` uses `minpoly.ne_zero` for the finite-dimensional restriction. If the restricted minimal polynomial were nonzero on an infinite-dimensional span, `minpoly.aeval` and `aeval_cyclic_restrict_eq_zero_iff` would give a start annihilator to which T1 applies.

**T6. Both the witness and the universal equivalence are proved as stated.**

- `signalController_minpoly_not_annihilates` uses `aeval_cyclic_restrict_eq_zero_iff` and `minpoly.dvd` to show that the controller minimal polynomial divides the shift witness polynomial. If the divisor killed the exosystem start, evaluating the product would kill it too.
- `observable_iff_finite_minpoly_annihilates` uses `Generates.minpoly_annihilates_of_observable` forwards. T3 makes the restricted shift a finite-dimensional generating controller, and the T6 witness contradicts universal minimal-polynomial transfer when observability fails.

**T7. Proved as stated.**

- `not_finiteDimensional_signalSpace` places a fixed nonzero vector at each single time index. `Pi.linearIndependent_single_of_ne_zero` gives linear independence, contradicting `Module.Finite.not_linearIndependent_of_infinite` in finite dimension.

## Verification

The final `./build.sh --audit` ran with warnings as errors.

```text
== lean LinearInternalModel (01:31:08)
exit 0 (01:31:25)
== axioms
MODULE LinearInternalModel constants 60 axioms [Quot.sound, Classical.choice, propext] beyond-standard []
exit 0
```

The statement diff contains 18 additions. A separate byte comparison confirmed all 34 original declaration headers through `:=`. The output of `diff olean/a.txt olean/b.txt` follows.

```diff
39a40,48
> ### coe_aeval_restrict_apply
> theorem coe_aeval_restrict_apply {M : Submodule 𝕜 W} (hM : ∀ x ∈ M, S x ∈ M)
>     (p : 𝕜[X]) (x : M) :
>     (aeval (S.restrict hM) p x : W) = aeval S p (x : W)
> 
> ### aeval_cyclic_restrict_eq_zero_iff
> theorem aeval_cyclic_restrict_eq_zero_iff :
>     aeval (S.restrict (cyclicSpan_invariant S w)) p = 0 ↔ aeval S p w = 0
> 
53a63,75
> ### cyclicSpan_finiteDimensional_of_annihilated
> theorem cyclicSpan_finiteDimensional_of_annihilated (hp : p ≠ 0) (hw : aeval S p w = 0) :
>     FiniteDimensional 𝕜 (cyclicSpan S w)
> 
> ### cyclicSpan_finiteDimensional_iff
> theorem cyclicSpan_finiteDimensional_iff :
>     FiniteDimensional 𝕜 (cyclicSpan S w) ↔ ∃ p : 𝕜[X], p ≠ 0 ∧ aeval S p w = 0
> 
> ### cyclic_minpoly_eq_zero_iff
> theorem cyclic_minpoly_eq_zero_iff :
>     minpoly 𝕜 (S.restrict (cyclicSpan_invariant S w)) = 0 ↔
>       ¬ FiniteDimensional 𝕜 (cyclicSpan S w)
> 
72a95,154
> ### signalSpan
> abbrev signalSpan (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) : Submodule 𝕜 (ℕ → U)
> 
> ### signalController
> def signalController (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) :
>     Module.End 𝕜 (signalSpan S Γ w)
> 
> ### signalReadout
> def signalReadout (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) :
>     signalSpan S Γ w →ₗ[𝕜] U
> 
> ### signalStart
> def signalStart (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) : signalSpan S Γ w
> 
> ### signalController_generates
> theorem signalController_generates :
>     Generates (signalController S Γ w) (signalReadout S Γ w) (signalStart S Γ w) S Γ w
> 
> ### signalController_aeval_start
> theorem signalController_aeval_start (p : 𝕜[X]) :
>     (aeval (signalController S Γ w) p (signalStart S Γ w) : ℕ → U) =
>       fun t => Γ ((S ^ t) (aeval S p w))
> 
> ### signalSpan_finiteDimensional_of_not_observable
> theorem signalSpan_finiteDimensional_of_not_observable (h : ¬ ObservableOnOrbit S Γ w) :
>     FiniteDimensional 𝕜 (signalSpan S Γ w)
> 
> ### not_observable_iff_signalController_witness
> theorem not_observable_iff_signalController_witness :
>     ¬ ObservableOnOrbit S Γ w ↔ ∃ p : 𝕜[X],
>       aeval (signalController S Γ w) p (signalStart S Γ w) = 0 ∧ aeval S p w ≠ 0
> 
> ### signalController_minpoly_not_annihilates
> theorem signalController_minpoly_not_annihilates (h : ¬ ObservableOnOrbit S Γ w) :
>     aeval S (minpoly 𝕜 (signalController S Γ w)) w ≠ 0
> 
> ### observable_iff_annihilators_transfer
> theorem observable_iff_annihilators_transfer :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
>         (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> 
> ### observable_iff_finite_annihilators_transfer
> theorem observable_iff_finite_annihilators_transfer :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> 
> ### observable_iff_finite_minpoly_annihilates
> theorem observable_iff_finite_minpoly_annihilates :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V),
>         Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0
> 
> ### not_finiteDimensional_signalSpace
> theorem not_finiteDimensional_signalSpace [Nontrivial U] : ¬ FiniteDimensional 𝕜 (ℕ → U)
> 
```

## Prose changes

**Header, end of the first paragraph**

Old

> If observability fails, the shift on the output sequence generates the signal and has a start annihilator that leaves a nonzero exosystem state.

New

> If observability fails on the excited span, the shifts of the output sequence span a finite-dimensional space. The shift restricted to that space generates the signal, and its minimal polynomial leaves a nonzero state when applied to the exosystem start. Thus observability on the excited span is equivalent to transfer of start annihilators from every finite-dimensional generating controller in the output space's universe (`observable_iff_finite_annihilators_transfer`).

**`not_observable_iff_shift_witness`**

Old

> Observability on the excited span fails exactly when, for one controller that always generates the signal, some polynomial kills its start while leaving a nonzero exosystem state. The controller is the shift on the space of output sequences `ℕ → U`, read at zero and started at the exosystem's own output sequence; it generates the signal whatever `S`, `Γ` and `w` are (`signalShift_generates_at`), so the `Generates` conjunct carries no condition. With `annihilates_of_observable` this makes observability on the excited span exactly the premise under which annihilators transfer for every controller. The witness's state space `ℕ → U` is infinite-dimensional unless `U` is zero (argued, not proved here). For an arbitrary unobservable exosystem no finite-dimensional controller for which the transfer fails is constructed; `observation_wall` gives one, a scalar controller, for one exosystem.

New

> Observability on the excited span fails exactly when some polynomial kills the output sequence under the shift and leaves a nonzero state at the exosystem start. The shift read at zero generates the signal for every `S`, `Γ` and `w` (`signalShift_generates_at`). If the output space is nontrivial, the full sequence space is infinite-dimensional (`not_finiteDimensional_signalSpace`). When observability fails, the shifts of the output sequence span a finite-dimensional space (`signalSpan_finiteDimensional_of_not_observable`), and the restricted shift witnesses the same failure (`not_observable_iff_signalController_witness`).

**`Generates.cyclic_minpoly_dvd`**

Old

> With generation and observability on the excited span, the minimal polynomial of the restricted exosystem divides every polynomial killing the controller start. No dimension is assumed. Argued here, not proved in Lean: if the excited span is infinite-dimensional, its cyclic generator admits no nonzero annihilator (a monic relation of degree d would put every iterate in the span of the first d iterates), so Mathlib's minimal polynomial of the restriction is zero and the divisibility says that the only polynomial killing the controller start is zero.

New

> With generation and observability on the excited span, the minimal polynomial of the restricted exosystem divides every polynomial killing the controller start. If the excited span is infinite-dimensional, `cyclic_minpoly_eq_zero_iff` makes this divisor zero, so every polynomial killing the controller start is zero.

## Doubts and implementation decisions

The paper argument went through with the requested premises. The signal-span dimension claim is conditional on failed observability. The full sequence-space dimension claim assumes `[Nontrivial U]`. The only existing proof refactored was `Generates.cyclic_minpoly_dvd`, whose argument from the start to the whole cyclic span is also needed for the minimal-polynomial witness and now lives in `aeval_cyclic_restrict_eq_zero_iff`. I found no remaining discrepancy between the revised prose and the statements.

## Round two

**T8 and T9 are proved as stated, including both optional conclusions.** The degree of each failing polynomial bounds the dimension of the restricted signal controller. On any finite-dimensional cyclic span, the degree of the restricted step’s minimal polynomial equals the dimension exactly. Both observability tests now have coordinate forms quantifying only over `n : ℕ` and controllers on `Fin n → 𝕜`, with independent universes for `𝕜`, `U`, and `W`. The Lean source is `internal-model/LinearInternalModel.lean`.

**T10 was not proved.** The proposed arbitrary `Type v` can be too small to contain a nontrivial `𝕜`-module. For any nonzero vector `z`, the map `a ↦ a • z` embeds the field into the state space. If the field is too large for that universe, every controller there has zero output. Applied to the nonzero, unobservable signal in `observation_wall`, both universal transfer conditions would then hold vacuously. `ULift` can move coordinates to a larger universe. Moving them to an independently chosen smaller one requires a smallness assumption. This obstruction is a mathematical argument in the report.

### Declarations and proofs

The statement diff below gives the full Lean headers. Of the existing declarations, only the proof of `cyclicSpan_finiteDimensional_of_annihilated` changed this round.

| Declaration | Proof |
|---|---|
| `exists_surjective_cyclicSpan_of_annihilated` (private) | Represent each state by `q` using `mem_cyclicSpan_iff`. Its remainder modulo `p` has the same image by `EuclideanDomain.mod_add_div'` and lies in `degreeLT` by `degree_mod_lt`. Compose evaluation with the inverse of `degreeLTEquiv`. |
| `cyclicSpan_finiteDimensional_of_annihilated` | Apply `Module.Finite.of_surjective` to the shared surjection. |
| `cyclicSpan_finrank_le_natDegree` | Apply `LinearMap.finrank_le_finrank_of_surjective` to that same map and use `Module.finrank_fin_fun` for its domain. |
| `cyclicSpan_finrank_eq_minpoly_natDegree` | Apply the degree bound to the restricted minimal polynomial using `minpoly.ne_zero`, `minpoly.aeval`, and `aeval_cyclic_restrict_eq_zero_iff`. The reverse inequality follows from `LinearMap.minpoly_dvd_charpoly` and `LinearMap.charpoly_natDegree`. |
| `signalSpan_finrank_le_natDegree` | The nonzero exosystem image implies `p ≠ 0`. Use `coe_aeval_restrict_apply` to recover annihilation under the full shift, then apply the cyclic-span bound. |
| `aeval_conj_apply` | Apply `aeval_algHom_apply` to `e.conjAlgEquiv 𝕜` and evaluate at `e z`. |
| `generates_conj_iff` | Specialize `aeval_conj_apply` to `X ^ t`. At each time the transported readout cancels the change of coordinates. |
| `observable_iff_coordinate_annihilators_transfer` | Forward transfer is `Generates.annihilates_of_observable`. For the converse, use `(Module.finBasis 𝕜 V).equivFun` and the two transport lemmas to recover the round-one finite-controller criterion. |
| `observable_iff_coordinate_minpoly_annihilates` | Forward transfer is `Generates.minpoly_annihilates_of_observable`. For the converse, transport generation using the same basis and preserve the minimal polynomial by `minpoly.algEquiv_eq`. |

### Verification

Final `./build.sh --audit` output, with warnings treated as errors:

```text
== lean LinearInternalModel (01:45:36)
exit 0 (01:45:50)
== axioms
MODULE LinearInternalModel constants 68 axioms [Quot.sound, Classical.choice, propext] beyond-standard []
exit 0
```

**Round-one comparison.** All 52 incoming declaration headers match byte for byte through `:=`, including the two eligible for T10. The round-two diff against that snapshot contains eight additions. The coordinator’s header and existing docstrings also match byte for byte.

**Base comparison.** All 34 base headers match byte for byte. The complete output of `diff olean/a.txt olean/b.txt` contains only additions.

```diff
39a40,48
> ### coe_aeval_restrict_apply
> theorem coe_aeval_restrict_apply {M : Submodule 𝕜 W} (hM : ∀ x ∈ M, S x ∈ M)
>     (p : 𝕜[X]) (x : M) :
>     (aeval (S.restrict hM) p x : W) = aeval S p (x : W)
> 
> ### aeval_cyclic_restrict_eq_zero_iff
> theorem aeval_cyclic_restrict_eq_zero_iff :
>     aeval (S.restrict (cyclicSpan_invariant S w)) p = 0 ↔ aeval S p w = 0
> 
53a63,88
> ### exists_surjective_cyclicSpan_of_annihilated
> private theorem exists_surjective_cyclicSpan_of_annihilated (hp : p ≠ 0) (hw : aeval S p w = 0) :
>     ∃ f : (Fin p.natDegree → 𝕜) →ₗ[𝕜] cyclicSpan S w, Function.Surjective f
> 
> ### cyclicSpan_finiteDimensional_of_annihilated
> theorem cyclicSpan_finiteDimensional_of_annihilated (hp : p ≠ 0) (hw : aeval S p w = 0) :
>     FiniteDimensional 𝕜 (cyclicSpan S w)
> 
> ### cyclicSpan_finrank_le_natDegree
> theorem cyclicSpan_finrank_le_natDegree (hp : p ≠ 0) (hw : aeval S p w = 0) :
>     Module.finrank 𝕜 (cyclicSpan S w) ≤ p.natDegree
> 
> ### cyclicSpan_finrank_eq_minpoly_natDegree
> theorem cyclicSpan_finrank_eq_minpoly_natDegree [FiniteDimensional 𝕜 (cyclicSpan S w)] :
>     Module.finrank 𝕜 (cyclicSpan S w) =
>       (minpoly 𝕜 (S.restrict (cyclicSpan_invariant S w))).natDegree
> 
> ### cyclicSpan_finiteDimensional_iff
> theorem cyclicSpan_finiteDimensional_iff :
>     FiniteDimensional 𝕜 (cyclicSpan S w) ↔ ∃ p : 𝕜[X], p ≠ 0 ∧ aeval S p w = 0
> 
> ### cyclic_minpoly_eq_zero_iff
> theorem cyclic_minpoly_eq_zero_iff :
>     minpoly 𝕜 (S.restrict (cyclicSpan_invariant S w)) = 0 ↔
>       ¬ FiniteDimensional 𝕜 (cyclicSpan S w)
> 
72a108,193
> ### signalSpan
> abbrev signalSpan (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) : Submodule 𝕜 (ℕ → U)
> 
> ### signalController
> def signalController (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) :
>     Module.End 𝕜 (signalSpan S Γ w)
> 
> ### signalReadout
> def signalReadout (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) :
>     signalSpan S Γ w →ₗ[𝕜] U
> 
> ### signalStart
> def signalStart (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) : signalSpan S Γ w
> 
> ### signalController_generates
> theorem signalController_generates :
>     Generates (signalController S Γ w) (signalReadout S Γ w) (signalStart S Γ w) S Γ w
> 
> ### signalController_aeval_start
> theorem signalController_aeval_start (p : 𝕜[X]) :
>     (aeval (signalController S Γ w) p (signalStart S Γ w) : ℕ → U) =
>       fun t => Γ ((S ^ t) (aeval S p w))
> 
> ### signalSpan_finiteDimensional_of_not_observable
> theorem signalSpan_finiteDimensional_of_not_observable (h : ¬ ObservableOnOrbit S Γ w) :
>     FiniteDimensional 𝕜 (signalSpan S Γ w)
> 
> ### signalSpan_finrank_le_natDegree
> theorem signalSpan_finrank_le_natDegree
>     (hp : aeval (signalController S Γ w) p (signalStart S Γ w) = 0) (hs : aeval S p w ≠ 0) :
>     Module.finrank 𝕜 (signalSpan S Γ w) ≤ p.natDegree
> 
> ### not_observable_iff_signalController_witness
> theorem not_observable_iff_signalController_witness :
>     ¬ ObservableOnOrbit S Γ w ↔ ∃ p : 𝕜[X],
>       aeval (signalController S Γ w) p (signalStart S Γ w) = 0 ∧ aeval S p w ≠ 0
> 
> ### signalController_minpoly_not_annihilates
> theorem signalController_minpoly_not_annihilates (h : ¬ ObservableOnOrbit S Γ w) :
>     aeval S (minpoly 𝕜 (signalController S Γ w)) w ≠ 0
> 
> ### aeval_conj_apply
> theorem aeval_conj_apply (e : V ≃ₗ[𝕜] V') (F : Module.End 𝕜 V) (p : 𝕜[X]) (z : V) :
>     aeval (e.conj F) p (e z) = e (aeval F p z)
> 
> ### generates_conj_iff
> theorem generates_conj_iff (e : V ≃ₗ[𝕜] V') :
>     Generates (e.conj F) (K.comp e.symm.toLinearMap) (e z) S Γ w ↔ Generates F K z S Γ w
> 
> ### observable_iff_annihilators_transfer
> theorem observable_iff_annihilators_transfer :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
>         (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> 
> ### observable_iff_finite_annihilators_transfer
> theorem observable_iff_finite_annihilators_transfer :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> 
> ### observable_iff_finite_minpoly_annihilates
> theorem observable_iff_finite_minpoly_annihilates :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V),
>         Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0
> 
> ### observable_iff_coordinate_annihilators_transfer
> theorem observable_iff_coordinate_annihilators_transfer :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (n : ℕ) (F : Module.End 𝕜 (Fin n → 𝕜)) (K : (Fin n → 𝕜) →ₗ[𝕜] U)
>         (z : Fin n → 𝕜) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> 
> ### observable_iff_coordinate_minpoly_annihilates
> theorem observable_iff_coordinate_minpoly_annihilates :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (n : ℕ) (F : Module.End 𝕜 (Fin n → 𝕜)) (K : (Fin n → 𝕜) →ₗ[𝕜] U)
>         (z : Fin n → 𝕜), Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0
> 
> ### not_finiteDimensional_signalSpace
> theorem not_finiteDimensional_signalSpace [Nontrivial U] : ¬ FiniteDimensional 𝕜 (ℕ → U)
> 
```

### Added docstrings

- `exists_surjective_cyclicSpan_of_annihilated` — “A nonzero start annihilator gives a surjection onto the cyclic span from scalar coordinates indexed by the degrees below its degree.”
- `cyclicSpan_finrank_le_natDegree` — “A nonzero polynomial killing the start bounds the dimension of the cyclic span by its degree.”
- `cyclicSpan_finrank_eq_minpoly_natDegree` — “On a finite-dimensional cyclic span, the restricted step's minimal polynomial has degree equal to the dimension of the span.”
- `signalSpan_finrank_le_natDegree` — “If a polynomial kills the restricted controller start and leaves a nonzero exosystem state, its degree bounds the dimension of the signal span.”
- `aeval_conj_apply` — “A linear change of controller coordinates transports every polynomial image of its start.”
- `generates_conj_iff` — “Changing controller coordinates and transporting the readout preserves generation.”
- `observable_iff_coordinate_annihilators_transfer` — “The excited span is observable exactly when start annihilators transfer from every generating controller on finite scalar coordinates.”
- `observable_iff_coordinate_minpoly_annihilates` — “The excited span is observable exactly when the minimal polynomial of every generating controller on finite scalar coordinates kills the exosystem start under the exosystem step.”

### Doubts

T8 and T9 use the requested premises. The exact dimension equality includes the zero-dimensional cyclic span, and the coordinate tests include `n = 0`. The universe obstruction above concerns only T10.
