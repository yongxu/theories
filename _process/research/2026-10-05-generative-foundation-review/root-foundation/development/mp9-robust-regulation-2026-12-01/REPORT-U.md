*The implementer's report on lane U, as returned (GPT Astra through `cx`), with its links into the working folder replaced by plain text.*

**U1–U4 were all proved as stated.** For U4 the controller ranges over exactly
`Type (max k v)`, with independent universes for the output and exosystem. For U3 the same
unobservable orbit passes all three small-universe tests, including the minimal-polynomial test.
The build passed with warnings treated as errors and only the three standard axioms.
Lean source
· Report

### Statements and proofs

All names are in `Becoming.LinearInternalModel`. In U1 and the conditional U3 statements,
`{𝕜 : Type*} [Field 𝕜]` is implicit.

**U1. Controller spaces**

```lean
theorem subsingleton_of_not_small (h : ¬ Small.{u} 𝕜) (V : Type u)
    [AddCommGroup V] [Module 𝕜 V] : Subsingleton V
```

A nonzero vector would embed the field in `V` by scalar multiplication, contradicting `h`.

**U2. Existence of a large field**

```lean
theorem exists_field_not_small : ∃ (𝕜 : Type (u + 1)) (_ : Field 𝕜), ¬ Small.{u} 𝕜
```

The variables embed `Type u` in `MvPolynomial (Type u) ℚ` and then in its fraction field. Smallness would contradict `not_small_type`.

**U3. Counterexamples**

```lean
theorem not_small_observation_wall (h : ¬ Small.{u} 𝕜) :
    let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
    let Γ := LinearMap.fst 𝕜 𝕜 𝕜
    let w : 𝕜 × 𝕜 := (1, 1)
    ¬ ObservableOnOrbit S Γ w ∧
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
        (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
```

The vector `(0, 1) = (1 − S) w` lies in the excited span, reads zero, and is killed by one step. On the controller side U1 gives `z = 0`, so generation at time zero would give `0 = 1`.

```lean
theorem not_small_finite_observation_wall (h : ¬ Small.{u} 𝕜) :
    let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
    let Γ := LinearMap.fst 𝕜 𝕜 𝕜
    let w : 𝕜 × 𝕜 := (1, 1)
    ¬ ObservableOnOrbit S Γ w ∧
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
```

Restrict the preceding transfer statement to finite-dimensional controller spaces.

```lean
theorem not_small_minpoly_observation_wall (h : ¬ Small.{u} 𝕜) :
    let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
    let Γ := LinearMap.fst 𝕜 𝕜 𝕜
    let w : 𝕜 × 𝕜 := (1, 1)
    ¬ ObservableOnOrbit S Γ w ∧
      ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] 𝕜) (z : V),
        Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0
```

Apply the unrestricted wall to the controller minimal polynomial, which annihilates the controller step in finite dimension.

```lean
theorem exists_field_observation_wall :
    ∃ (𝕜 : Type (u + 1)) (_ : Field 𝕜),
      let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
      let Γ := LinearMap.fst 𝕜 𝕜 𝕜
      let w : 𝕜 × 𝕜 := (1, 1)
      ¬ ObservableOnOrbit S Γ w ∧
        ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
          (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
          Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
```

Instantiate the unrestricted wall at the field supplied by U2.

**U4. Equivalences above the field universe**

The three statements share these parameters.

```lean
universe k v
variable {𝕜 : Type k} [Field 𝕜] {U W : Type*}
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup W] [Module 𝕜 W]
  {S : Module.End 𝕜 W} {Γ : W →ₗ[𝕜] U} {w : W}
```

```lean
theorem observable_iff_finite_annihilators_transfer_max :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
```

Observability transfers annihilators directly. Conversely, lift each coordinate controller to `ULift.{v} (Fin n → 𝕜)` and transport generation and annihilation along `ULift.moduleEquiv.symm`.

```lean
theorem observable_iff_annihilators_transfer_max :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
        (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
        Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
```

Observability gives transfer for every controller. The converse specializes the universal test to finite-dimensional controllers and applies the preceding equivalence.

```lean
theorem observable_iff_finite_minpoly_annihilates_max :
    ObservableOnOrbit S Γ w ↔
      ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
        (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V),
        Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0
```

The forward implication applies the observable minimal-polynomial theorem. For the converse, lift the coordinate controller and use `minpoly.algEquiv_eq` to identify its minimal polynomial under conjugation.

### Verification

Final `./build.sh u --audit` output

```text
== lean LinearInternalModel (02:25:36)
exit 0 (02:25:46)
== axioms
MODULE LinearInternalModel constants 77 axioms [Quot.sound, Classical.choice, propext] beyond-standard []
exit 0
```

Statement diff output follows. The extractor stops at the first `:=`, including the one in
`let S :=`. The four complete wall statements appear above. Removing the three new imports,
the header addition, and the new section also recovered the base source byte for byte.

```diff
190a191,235
> ### subsingleton_of_not_small
> theorem subsingleton_of_not_small (h : ¬ Small.{u} 𝕜) (V : Type u)
>     [AddCommGroup V] [Module 𝕜 V] : Subsingleton V
> 
> ### exists_field_not_small
> theorem exists_field_not_small : ∃ (𝕜 : Type (u + 1)) (_ : Field 𝕜), ¬ Small.{u} 𝕜
> 
> ### not_small_observation_wall
> theorem not_small_observation_wall (h : ¬ Small.{u} 𝕜) :
>     let S
> 
> ### not_small_finite_observation_wall
> theorem not_small_finite_observation_wall (h : ¬ Small.{u} 𝕜) :
>     let S
> 
> ### not_small_minpoly_observation_wall
> theorem not_small_minpoly_observation_wall (h : ¬ Small.{u} 𝕜) :
>     let S
> 
> ### exists_field_observation_wall
> theorem exists_field_observation_wall :
>     ∃ (𝕜 : Type (u + 1)) (_ : Field 𝕜),
>       let S
> 
> ### observable_iff_finite_annihilators_transfer_max
> theorem observable_iff_finite_annihilators_transfer_max :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> 
> ### observable_iff_annihilators_transfer_max
> theorem observable_iff_annihilators_transfer_max :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
>         (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> 
> ### observable_iff_finite_minpoly_annihilates_max
> theorem observable_iff_finite_minpoly_annihilates_max :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V),
>         Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0
> 
```

### Prose changes

The five existing equivalence docstrings are unchanged. The first header paragraph gained one sentence.

**Previous ending**

The dimension of the restricted shift's space is at most the degree of any polynomial that kills its start and not the exosystem start (`signalSpan_finrank_le_natDegree`).

**New ending**

The dimension of the restricted shift's space is at most the degree of any polynomial that kills its start and not the exosystem start (`signalSpan_finrank_le_natDegree`). Transfer from all controllers, transfer from finite-dimensional controllers, and the finite-dimensional minimal-polynomial test each characterize observability when the controller universe is at least as high as the field's (see `observable_iff_finite_annihilators_transfer_max`), and each equivalence can fail when the field is not small in the controller universe (see `not_small_observation_wall`).

### Doubts and premises

The paper argument checked without additional premises. The wall uses the intrinsic condition
`¬ Small.{u} 𝕜`. A field declared in a higher universe could still be equivalent to a type
in `Type u`, so its declared universe alone would not establish this counterexample.

## Round two

**The exact boundary is `Small.{u} 𝕜`.** When it holds, each of the three controller tests in `Type u` characterizes observability on the excited span. When it fails, the orbit of `observation_wall` is unobservable and passes all three tests because no controller in `Type u` generates its signal. Lean source · Report

- **V1 done.** `not_small_not_generates` states non-generation, and all three conditional walls invoke it directly.
- **V2 done.** The three `_of_small` equivalences allow independent universes for the field, output, and exosystem. The three `_max` theorems are corollaries. `small_iff_transfer_characterizes` proves necessity and sufficiency on the specified orbit for the all-controller test.
- **V3 done.** `not_small_fractionRing` names the witness field in its statement. Only the proof and docstring of `exists_field_not_small` changed.

### Full statements and verification

The following is the full statement-only `diff` from the base file. I extracted each declaration through its proof or definition delimiter, retaining each complete `let` line. I compared the original statement strings byte for byte before stripping trailing whitespace for the listing. All 60 base statements and all 69 round-one statements matched in order. Round two added six theorems.

All names below are in `Becoming.LinearInternalModel`. The field-parameterized statements have `{𝕜 : Type*} [Field 𝕜]`. The general equivalences share the following parameters, where `u` and `v` are independent universe levels.

```lean
variable {𝕜 : Type k} [Field 𝕜] {U W : Type*}
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup W] [Module 𝕜 W]
  {S : Module.End 𝕜 W} {Γ : W →ₗ[𝕜] U} {w : W}
```

```diff
148a149,244
> ### subsingleton_of_not_small
> theorem subsingleton_of_not_small (h : ¬ Small.{u} 𝕜) (V : Type u)
>     [AddCommGroup V] [Module 𝕜 V] : Subsingleton V
> ### not_small_fractionRing
> theorem not_small_fractionRing : ¬ Small.{u} (FractionRing (MvPolynomial (Type u) ℚ))
> ### exists_field_not_small
> theorem exists_field_not_small : ∃ (𝕜 : Type (u + 1)) (_ : Field 𝕜), ¬ Small.{u} 𝕜
> ### not_small_not_generates
> theorem not_small_not_generates (h : ¬ Small.{u} 𝕜) :
>     let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
>     let Γ := LinearMap.fst 𝕜 𝕜 𝕜
>     let w : 𝕜 × 𝕜 := (1, 1)
>     ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
>       (K : V →ₗ[𝕜] 𝕜) (z : V), ¬ Generates F K z S Γ w
> ### not_small_observation_wall
> theorem not_small_observation_wall (h : ¬ Small.{u} 𝕜) :
>     let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
>     let Γ := LinearMap.fst 𝕜 𝕜 𝕜
>     let w : 𝕜 × 𝕜 := (1, 1)
>     ¬ ObservableOnOrbit S Γ w ∧
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
>         (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> ### not_small_finite_observation_wall
> theorem not_small_finite_observation_wall (h : ¬ Small.{u} 𝕜) :
>     let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
>     let Γ := LinearMap.fst 𝕜 𝕜 𝕜
>     let w : 𝕜 × 𝕜 := (1, 1)
>     ¬ ObservableOnOrbit S Γ w ∧
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> ### not_small_minpoly_observation_wall
> theorem not_small_minpoly_observation_wall (h : ¬ Small.{u} 𝕜) :
>     let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
>     let Γ := LinearMap.fst 𝕜 𝕜 𝕜
>     let w : 𝕜 × 𝕜 := (1, 1)
>     ¬ ObservableOnOrbit S Γ w ∧
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] 𝕜) (z : V),
>         Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0
> ### exists_field_observation_wall
> theorem exists_field_observation_wall :
>     ∃ (𝕜 : Type (u + 1)) (_ : Field 𝕜),
>       let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
>       let Γ := LinearMap.fst 𝕜 𝕜 𝕜
>       let w : 𝕜 × 𝕜 := (1, 1)
>       ¬ ObservableOnOrbit S Γ w ∧
>         ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
>           (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
>           Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> ### observable_iff_finite_annihilators_transfer_of_small
> theorem observable_iff_finite_annihilators_transfer_of_small [Small.{u} 𝕜] :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> ### observable_iff_annihilators_transfer_of_small
> theorem observable_iff_annihilators_transfer_of_small [Small.{u} 𝕜] :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
>         (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> ### observable_iff_finite_minpoly_annihilates_of_small
> theorem observable_iff_finite_minpoly_annihilates_of_small [Small.{u} 𝕜] :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V),
>         Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0
> ### small_iff_transfer_characterizes
> theorem small_iff_transfer_characterizes :
>     let S := (1 : Module.End 𝕜 𝕜).prodMap (0 : Module.End 𝕜 𝕜)
>     let Γ := LinearMap.fst 𝕜 𝕜 𝕜
>     let w : 𝕜 × 𝕜 := (1, 1)
>     Small.{u} 𝕜 ↔ (ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
>         (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0)
> ### observable_iff_finite_annihilators_transfer_max
> theorem observable_iff_finite_annihilators_transfer_max :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> ### observable_iff_annihilators_transfer_max
> theorem observable_iff_annihilators_transfer_max :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V)
>         (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]),
>         Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0
> ### observable_iff_finite_minpoly_annihilates_max
> theorem observable_iff_finite_minpoly_annihilates_max :
>     ObservableOnOrbit S Γ w ↔
>       ∀ (V : Type (max k v)) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
>         (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V),
>         Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0
```

### Proofs in declaration order

- `subsingleton_of_not_small`. A nonzero vector would embed the field in the controller space by scalar multiplication.
- `not_small_fractionRing`. The indeterminates embed `Type u` into the polynomial ring and then into its fraction field. Smallness would contradict `not_small_type`.
- `exists_field_not_small`. Use the field and non-smallness proof from `not_small_fractionRing`.
- `not_small_not_generates`. The controller space is a subsingleton. Its initial readout is zero, while the exosystem’s initial readout is one.
- `not_small_observation_wall`. The nonzero silent vector `(0, 1) = (1 − S) w` witnesses failure of observability. V1 rules out generation.
- `not_small_finite_observation_wall`. Take unobservability from the unrestricted wall and apply V1 to each finite-dimensional controller.
- `not_small_minpoly_observation_wall`. Use the same unobservability witness. V1 contradicts the generation premise of the minimal-polynomial test.
- `exists_field_observation_wall`. Apply the unrestricted wall to the field from `exists_field_not_small`.
- `observable_iff_finite_annihilators_transfer_of_small`. Observability transfers annihilators. Conversely, conjugate each coordinate controller onto `Shrink.{u} (Fin n → 𝕜)`, preserving generation and annihilation.
- `observable_iff_annihilators_transfer_of_small`. Use direct transfer forward and specialize to finite-dimensional controllers for the converse.
- `observable_iff_finite_minpoly_annihilates_of_small`. Use observable transfer of the minimal polynomial forward. For the converse, shrink coordinates and use `minpoly.algEquiv_eq` under conjugation.
- `small_iff_transfer_characterizes`. Smallness gives the all-controller equivalence. Without smallness the wall satisfies transfer, so its asserted equivalence would imply observability and contradict the wall.
- `observable_iff_finite_annihilators_transfer_max`. Use `small_max` and the finite-dimensional annihilator equivalence under smallness.
- `observable_iff_annihilators_transfer_max`. Use `small_max` and the all-controller equivalence under smallness.
- `observable_iff_finite_minpoly_annihilates_max`. Use `small_max` and the finite-dimensional minimal-polynomial equivalence under smallness.

### Final axiom audit

`./build.sh u --audit` produced

```text
== lean LinearInternalModel (03:12:38)
exit 0 (03:12:46)
== axioms
MODULE LinearInternalModel constants 83 axioms [Quot.sound, Classical.choice, propext] beyond-standard []
exit 0
```

### Docstring and header changes

**Previous header sentence.** Transfer from all controllers, transfer from finite-dimensional controllers, and the finite-dimensional minimal-polynomial test each characterize observability when the controller universe is at least as high as the field's (see `observable_iff_finite_annihilators_transfer_max`), and each equivalence can fail when the field is not small in the controller universe (see `not_small_observation_wall`).

**New header sentence.** Transfer of start annihilators, its finite-dimensional form, and the finite-dimensional minimal-polynomial test characterize observability when the field is small in the controller universe (`observable_iff_annihilators_transfer_of_small`, `observable_iff_finite_annihilators_transfer_of_small`, `observable_iff_finite_minpoly_annihilates_of_small`), and the orbit of `observation_wall` defeats all three equivalences for every field that is not small there (`small_iff_transfer_characterizes`, `not_small_finite_observation_wall`, `not_small_minpoly_observation_wall`), with a field in `Type (u + 1)` for each test universe `Type u` (`exists_field_not_small`).

- `exists_field_not_small`. Previously “Rational functions in variables indexed by `Type u` form a field too large for `Type u`.” Now “There is a field in `Type (u + 1)` that is not small in `Type u`.”
- `not_small_observation_wall`. Previously “The hidden second coordinate defeats observability, while every controller in the smaller universe already fails to match the first sample.” Now “If the field is not small in `Type u`, the excited span is unobservable and start annihilators transfer from every generating controller on a space in `Type u`, since no such controller generates the signal (`not_small_not_generates`).”
- `not_small_minpoly_observation_wall`. Previously “The same unobservable orbit passes the finite-dimensional minimal-polynomial test.” Now “If the field is not small in `Type u`, the orbit of `observation_wall` is unobservable yet passes the minimal-polynomial test from every finite-dimensional generating controller on a space in `Type u`.”
- `exists_field_observation_wall`. Previously “In every universe there is a transfer test that passes on an unobservable orbit over a field in the next universe.” Now “For every universe `u` there is a field in `Type (u+1)` over which the orbit of `observation_wall` is unobservable yet passes the transfer test from every controller on a space in `Type u`.”
- `observable_iff_finite_annihilators_transfer_max`. Previously “Finite-dimensional controllers test observability in every universe at least as high as the field's, regardless of the universes of the output and exosystem.” Now “Observability is equivalent to transfer of start annihilators from every finite-dimensional generating controller on a space in a universe at least the field's.”
- `observable_iff_annihilators_transfer_max`. Previously “All controllers test transfer of start annihilators in every universe at least as high as the field's.” Now “Observability is equivalent to transfer of start annihilators from every generating controller on a space in a universe at least the field's.”
- `observable_iff_finite_minpoly_annihilates_max`. Previously “Finite-dimensional controller minimal polynomials test observability in every universe at least as high as the field's.” Now “Fix a controller universe at least the field's. The excited span is observable exactly when every finite-dimensional generating controller in that universe has a minimal polynomial that annihilates the exosystem start under the exosystem step.”

### Doubts

The proofs required no extra premise. The necessity claim in `small_iff_transfer_characterizes` concerns the specified orbit. It supplies a counterexample to a general characterization in a non-small universe while leaving individual exosystems free to satisfy the equivalence there.
