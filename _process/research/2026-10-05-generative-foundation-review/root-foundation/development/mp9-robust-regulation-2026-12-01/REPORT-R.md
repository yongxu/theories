*The implementer's report on lane R, as returned (GPT Astra through `cx`), with its links into the working folder replaced by plain text.*

# Row MP9, lane R, round one

**N1–N10 are proved as stated**, including the optional scalar readout and the copies theorem without a supplied readout. The module compiles with warnings as errors. Its 26 source declarations produce 64 audited Lean constants, all within the three permitted axioms. Lean source · Report

## Statements and proofs

All spaces are vector spaces over an arbitrary field `𝕜`, each in its own universe. All maps between them are linear. Below, `p(T)` means `aeval T p` for `p ∈ 𝕜[X]`. Fix a loop `L` and exosystem step `S : W → W`. Write `Course(E,D,π,σ)` for `RegulatedCourse L S E D π σ` and `Reg(E,D)` for `Regulates L S E D`. The two recurring premises are `hr ≔ ∀ D, Reg(0,D)` and `hn ≔ Nonresonant L.A S`. Free parameters in the statements below are universally quantified.

### N1 · Definitions — as stated

- **`Loop`** bundles `A : P → P`, `B : U → P`, `C : P → Y`, `F : V → V`, `G : Y → V`, and `K : V → U`. These six maps are its fields.
- **`RegulatedCourse`** is the proposition that `π ∘ S = A ∘ π + B ∘ K ∘ σ + E`, `σ ∘ S = F ∘ σ + G ∘ (C ∘ π + D)`, and `C ∘ π + D = 0`. Its fields are the three equations, with `E, π : W → P`, `D : W → Y`, and `σ : W → V`.
- **`Regulates`** defines `Reg(E,D) ≔ ∃ π σ, Course(E,D,π,σ)`. The witnesses give the plant and controller states for every exosystem state.
- **`Nonresonant`** defines `Nonresonant T S ≔ ∃ a u : 𝕜[X], a(T) = 0 ∧ (u*a)(S) = 1`, for `T : Q → Q`. The witness `u` gives the polynomial inverse at `S`.

### N2 · Dynamics on a course — as stated

- **`RegulatedCourse.intertwines`**. `Course(E,D,π,σ) → σ ∘ S = F ∘ σ`. Substitute the zero-error equation into the controller update.
- **`intertwines_polynomial`**. For `f : W → Q`, `f ∘ S = T ∘ f → ∀ p x, f (p(S) x) = p(T) (f x)`. Induct on time to intertwine powers, then apply the base module’s polynomial-output theorem.
- **`RegulatedCourse.generates`**. `Course(E,D,π,σ) → ∀ w, Generates F K (σ w) S (K ∘ σ) w`. Evaluate the intertwining identity at `X^t` and apply `K`.
- **`RegulatedCourse.run`**. Given `Course(E,D,π,σ)` and any `w`, set `vₜ = S^t w`, `xₜ = π vₜ`, `cₜ = σ vₜ`, and `eₜ = C xₜ + D vₜ`. For every natural `t`, `vₜ₊₁ = S vₜ`, `xₜ₊₁ = A xₜ + B (K cₜ) + E vₜ`, `cₜ₊₁ = F cₜ + G eₜ`, and `eₜ = 0`. Evaluate the three course equations at `vₜ` and expand the successor power.

### N3 · Linearity — as stated

- **`regulable`** is the submodule of `(W →ₗ P) × (W →ₗ Y)` with carrier `{(E,D) | Reg(E,D)}`. Zero maps witness zero coupling, and adding or scaling both state maps witnesses closure.
- **`regulates_of_span_eq_top`**. For a set `s` of coupling pairs, `(∀ z ∈ s, Reg(z.1,z.2)) → span 𝕜 s = ⊤ → ∀ E D, Reg(E,D)`. The regulable submodule contains the span.

### N4 · Nonresonance — as stated

- **`nonresonant_of_coprime`**. `a(T) = 0 → b(S) = 0 → IsCoprime a b → Nonresonant T S`. Evaluate a Bézout identity at `S`.
- **`nonresonant_of_coprime_minpoly`**. For finite-dimensional `Q,W`, `IsCoprime (minpoly 𝕜 T) (minpoly 𝕜 S) → Nonresonant T S`. Use each step’s minimal polynomial as its annihilator.
- **`Nonresonant.vanishes`**. For a subspace `M ≤ W` and `f : W → Q`, `Nonresonant T S → (∀ x ∈ M, S x ∈ M) → (∀ x ∈ M, f (S x) = T (f x)) → ∀ x ∈ M, f x = 0`. Intertwine `u*a` on the restricted space. It acts as the identity on the source and as zero on the target.

### N5 · The controller kernel — as stated

- **`RegulatedCourse.vanishes_on`**. `Course(0,D,π,σ) → hn → (∀ x ∈ M, S x ∈ M) → M ≤ ker σ → ∀ x ∈ M, π x = 0 ∧ D x = 0`. On `M` the plant equation intertwines `S` with `A`. Nonresonance kills `π` there and the error equation kills `D`.
- **`exists_intertwiner_ker_le`**. `hr → hn → ∀ D, ∃ σ : W → V, σ ∘ S = F ∘ σ ∧ ker σ ≤ ker D`. Take a course for `D` and apply the preceding theorem to its invariant controller kernel.

### N6 · Annihilators — as stated

- **`annihilator_transfer`**. For nontrivial `Y`, `hr → hn → ∀ p, p(F) = 0 → p(S) = 0`. If `p(S)x ≠ 0`, a linear functional taking value one there and a nonzero output give a coupling that detects it. Intertwining puts the same state in the controller kernel, a contradiction.
- **`minpoly_dvd`**. For nontrivial `Y` and finite-dimensional `V`, `hr → hn → minpoly 𝕜 S ∣ minpoly 𝕜 F`. Transfer the controller minimal polynomial and apply minimal-polynomial divisibility.

### N7 · Eigenspace multiplicity — as stated

- **`exists_common_readout`**. `hn → ∃ H : V → Y, ∀ D π σ, Course(0,D,π,σ) → H ∘ σ = D`. On the triangular step `T(x,z) = (A x + B(K z), F z)`, the nonresonance polynomial `q = u*a` fixes each course state and kills `(x,0)`. Thus `H z = -C ((q(T)(0,z)).1)` works for every course.
- **`eigenspace_embedding`**. `hr → hn → w ≠ 0 → S w = μ • w → ∃ J : Y →ₗ eigenspace F μ, Function.Injective J`. Choose `φ w = 1`. For each `y`, a course for `D x = φ x • y` gives an eigenstate `σ w` with `H (σ w) = y`. A linear section of this surjection is the embedding.
- **`finrank_le_eigenspace`**. For finite-dimensional `V`, `hr → hn → w ≠ 0 → S w = μ • w → finrank 𝕜 Y ≤ finrank 𝕜 (eigenspace F μ)`. Apply the dimension inequality for an injective linear map.

### N8 · Independent copies — as stated, including both optional results

Write `M = cyclicSpan S w` and `R = S` restricted to `M`. In both copies theorems, the full conclusion is `∃ J : (Fin r → M) →ₗ V, Function.Injective J ∧ ∀ x, J (fun i => R (x i)) = F (J x)`.

- **`cyclic_copies`**. For `γ : W →ₗ 𝕜` and `y : Fin r → Y`, `hr → hn → ObservableOnOrbit S γ w → LinearIndependent 𝕜 y` implies the copies conclusion. Sum the controller courses for `Dᵢ x = γ x • yᵢ`. Applying the common readout to a kernel vector and its iterates gives zero in each output direction, so observability kills each coordinate.
- **`exists_observable_readout`**. For every `S,w` with finite-dimensional `cyclicSpan S w`, `∃ γ : W →ₗ 𝕜, ObservableOnOrbit S γ w`. Below the degree `d` of the restricted minimal polynomial, evaluation at `w` is injective. A linear left inverse reads coefficient `d−1` on the ambient space. Shifting any nonzero remainder of degree `k < d` by `d−1−k` exposes its leading coefficient.
- **`finite_cyclic_copies`**. For any `w` with finite-dimensional `cyclicSpan S w` and any `y : Fin r → Y`, `hr → hn → LinearIndependent 𝕜 y` implies the same copies conclusion. Supply the observable readout from the preceding theorem.

### N9 · Couplings into the plant — as stated

- **`regulates_all_of_plant`**. For any fixed `D₀`, `Function.Surjective C → (∀ E, Reg(E,D₀)) → ∀ E D, Reg(E,D)`. Subtract courses at `D₀` to regulate every plant coupling at zero direct error. A linear section `s` of `C` gives the course `(-s ∘ D,0)` for a particular plant coupling, and addition supplies the desired `E`.

### N10 · Counterexamples — as stated

- **`resonant_plant_wall`**. On scalar spaces over every field, let `S=A=C=1` and `B=F=G=K=0`. Then `(∀ D, Reg(0,D)) ∧ ¬ Nonresonant A S ∧ X(F)=0 ∧ X(S)≠0 ∧ S 1 = 1 • 1 ∧ ¬ F.HasEigenvalue 1`. Use the course `(-D,0)`. A polynomial killing the identity cannot have a polynomial inverse there, and the zero controller has no eigenvalue one.
- **`unreachable_output_wall`**. On scalar spaces over every field, let `S=1` and `A=B=C=F=G=K=0`. Then `(∀ E, Reg(E,0)) ∧ Nonresonant A S ∧ ¬ Function.Surjective C ∧ ¬ Reg(0,1) ∧ ¬ F.HasEigenvalue 1`. Use the course `(E,0)` and the witnesses `a=X, u=1`. The identity direct error coupling gives error one at state one.

## Final audit

Last output of `./build.sh r --audit`:

```text
== lean RobustInternalModel (02:28:14)
exit 0 (02:28:25)
== axioms
MODULE RobustInternalModel constants 64 axioms [Quot.sound, Classical.choice, propext] beyond-standard []
exit 0
```

The source contains 2 structures, 3 definitions and 21 theorems. The longest source line is 98 characters.

## Doubts and scope

No paper claim needed correction or an additional premise. The common readout changes the proof of multiplicity and copies while preserving their statements. The eigenspace bound is for geometric multiplicity. Regulation means existence of an invariant zero-error course for the specified couplings of a fixed discrete-time loop. Continuous time, attraction from other starts, changes to the plant maps, and controller existence lie outside these statements.

## Round two

**L1–L9 are proved as stated, including the optional real-neighbourhood theorem.** When the closed-loop step is nonresonant with the exosystem, regulation for every coupling is equivalent to the controller carrying the internal model. The explicit companion controller satisfies that condition, and its step decomposes into one scalar companion per output basis element, even for an infinite basis. Lean source · Full report

### Statements and proofs

Except in L9, the field is arbitrary. The spaces may have different universes. All state, coupling, and readout maps below are linear. Write `T = loopStep L`, `I = loopInput L E D`, `vₜ = S^t w`, `p(R) = aeval R p`, and `shift = signalShift 𝕜 Y`. Write `Reg(E,D)` for `Regulates L S E D` and `Carries(F,G,S)` for `CarriesInternalModel F G S`. Free parameters are universally quantified.

#### L1 · The loop as one step — proved as stated

- **`loopStep`** is the endomorphism of `P × V` given by `T(x,c) = (A x + B(K c), F c + G(C x))`. The definition pairs the two linear updates.
- **`loopInput`** is the map `I : W → P × V` given by `I w = (E w, G(D w))`. The definition pairs the plant forcing with the controller’s response to the direct error input.
- **`InvariantCourse`** defines `InvariantCourse L S E D X ↔ X ∘ S = T ∘ X + I` for `X : W → P × V`.
- **`invariantCourse_iff`**. Put `π = fst ∘ X` and `σ = snd ∘ X`. Then `InvariantCourse L S E D X` holds exactly when both `π ∘ S = A ∘ π + B ∘ K ∘ σ + E` and `σ ∘ S = F ∘ σ + G ∘ (C ∘ π + D)` hold. Project the product equation in each direction and reassemble it by product extensionality.

#### L2 · The Sylvester equation — proved as stated

- **`sylvester_telescopes`**. For any steps `R : Q → Q` and `S : W → W`, polynomial `q`, and map `Z : W → Q`, there exists `X : W → Q` with `X ∘ S − R ∘ X = Z ∘ q(S) − q(R) ∘ Z`. Take the upper-right block of `q(B)` for the triangular step `B(x,w) = (R x + Z w, S w)`. The upper-right blocks of `q(B)B = Bq(B)` give the identity.
- **`Nonresonant.existsUnique_sylvester`**. `Nonresonant R S → ∀ N : W → Q, ∃! X : W → Q, X ∘ S = R ∘ X + N`. Apply telescoping to the witness `a` and `Z = N ∘ u(S)`. The difference of two solutions intertwines the steps and vanishes by round one.

#### L3 · Arbitrary runs — proved as stated

- **`IsRun`** defines `IsRun L S E D w ξ ↔ ∀ t : ℕ, ξ(t+1) = T(ξ t) + I(vₜ)` for `ξ : ℕ → P × V`.
- **`runError`** defines the sequence `runError L S D w ξ t = C((ξ t).1) + D(vₜ)`.
- **`exists_run`**. For every `L,S,E,D,w` and `z : P × V`, there exists `ξ` with `ξ 0 = z ∧ IsRun L S E D w ξ`. Natural-number recursion starts at `z` and applies the forced update.
- **`IsRun.sub_course`**. For every run `ξ` and invariant course `X` for the same couplings, `∀ t, ξ t − X(vₜ) = T^t (ξ 0 − X w)`. Subtract the two update equations at each induction step to cancel the forcing.

#### L4 · Regulation characterized by run errors — proved as stated

- **`regulates_iff_run_errors`**. For every `a,u` with `a(T)=0` and `(u*a)(S)=1`, and every `E,D`, `Reg(E,D) ↔ ∀ w ξ, IsRun L S E D w ξ → a(shift)(runError L S D w ξ) = 0`. Forward, the error is the plant readout of the unforced difference in L3. Reverse, test the run on the Sylvester course itself at time zero to get `(C ∘ π + D) ∘ a(S) = 0`. The polynomial inverse at `S` gives zero course error.

#### L5 · The internal-model equivalence — proved as stated

- **`CarriesInternalModel`** defines `Carries(F,G,S) ↔ ∀ (σ : W → V) (N : W → Y), σ ∘ S = F ∘ σ + G ∘ N → N = 0`.
- **`regulates_all_iff_carries`**. `Nonresonant T S → ((∀ E D, Reg(E,D)) ↔ Carries(F,G,S))`. Forward, choose `E = −B ∘ K ∘ σ` and `D = N`. Uniqueness identifies the regulated course with `(0,σ)`, forcing `N = 0`. Reverse, apply the controller property to the error of the Sylvester course.
- **`CarriesInternalModel.regulates_plant`**. Given `Carries(F,G,S)`, for every `A,B,C,K` forming `L = ⟨A,B,C,F,G,K⟩` with `Nonresonant (loopStep L) S`, every `E,D` satisfies `Regulates L S E D`. Apply the reverse implication of the equivalence to this plant and gain.

#### L6 · Sufficient test and companion construction — proved as stated

Here `d = b.natDegree` and `bᵢ = b.coeff i`.

- **`forced_controller_power`**. If `σ ∘ S = F ∘ σ + G ∘ N`, then for every natural `n`, `σ ∘ S^n = F^n ∘ σ + ∑_{i<n} F^i ∘ G ∘ N ∘ S^(n−1−i)`. Induct on `n`, evaluating the previous identity at `S w` and adding the new input term.
- **`monic_aeval_apply`**. For monic `b`, every step `R : Q → Q`, and every `x : Q`, `b(R)x = (∑_{n<d} bₙ • R^n x) + R^d x`. Split the leading term from polynomial evaluation.
- **`carries_of_taps`**. Suppose `b` is monic, `d > 0`, `b(S)=0`, and `θ : V → Y` satisfies `θ ∘ b(F)=0`, `∀ i, i+1<d → θ ∘ F^i ∘ G=0`, and `θ ∘ F^(d−1) ∘ G=id`. Then `Carries(F,G,S)`. Apply the power formula through `θ` and sum with the coefficients of `b`. The last tap contributes exactly `N w` and every earlier input contribution vanishes.
- **`companionStep`** defines `F_b` on `Fin d → Y`: `(F_b c)i = c(i+1)` if `i+1<d`, and `(F_b c)i = −∑_{j : Fin d} bⱼ • c j` otherwise. Each coordinate is a linear map.
- **`companionInput`** defines `G_b : Y → (Fin d → Y)` for `d>0` by placing its argument at `d−1` and zero elsewhere.
- **`companion_sample`**. For any `b` with `d>0`, any `n<d`, and any state `c`, `(F_b^n c) 0 = c n`. Induct through the shift coordinates.
- **`companion_taps`**. For monic `b` with `d>0` and `θ c = c 0`, `θ ∘ b(F_b)=0 ∧ (∀ i, i+1<d → θ ∘ F_b^i ∘ G_b=0) ∧ θ ∘ F_b^(d−1) ∘ G_b=id`. The first `d` samples read the original coordinates. The next sample is the negative lower-coefficient sum, which cancels those terms in `b(F_b)`.
- **`companion_carries`**. For monic `b` with `d>0`, `b(S)=0 → Carries(F_b,G_b,S)`. Supply the companion taps to the sufficient test.
- **`companion_scalar_copies`**. For every polynomial `b` and every basis of `Y` indexed by `ι`, there is a linear equivalence `e : (Fin d → Y) ≃ₗ (ι →₀ (Fin d → 𝕜))` such that `∀ c j, e(F_b c) j = companionStep b 𝕜 (e c j)`. Expand each output in the basis and exchange the degree and basis indices. Each basis coordinate commutes with the shift and the last-row sum.
- **`CarriesInternalModel.pullback`**. For `τ : V → Z`, `M : Z → Z`, and `N₀ : Y → Z`, `Carries(M,N₀,S) → τ ∘ F = M ∘ τ → τ ∘ G = N₀ → Carries(F,G,S)`. Composing a forced course with `τ` gives a target course driven by the same error map.

#### L7 · Resonant-loop counterexample — proved as stated

- **`resonant_loop_wall`**. On scalar spaces over every field, take `S=A=F=G=1` and `B=C=K=0`. Then `Carries(F,G,S) ∧ (∀ D, ¬ Reg(1,D)) ∧ ¬ Nonresonant T S`. The controller equation forces `N=0`. At exosystem state one the plant equation would give `π 1 = π 1 + 1`. L5 then rules out loop nonresonance.

#### L8 · From arbitrary runs to round-one necessity — proved as stated

- **`annihilator_of_run_errors`**. Suppose `Y` is nontrivial, `a(T)=0`, `(u*a)(S)=1`, and `Nonresonant A S`. If `∀ D w ξ, IsRun L S 0 D w ξ → a(shift)(runError L S D w ξ)=0`, then `∀ p, p(F)=0 → p(S)=0`. L4 supplies regulation for each direct error coupling, which is the premise of round one’s `annihilator_transfer`.

#### L9 · Real open neighbourhood — proved as stated

- **`regulates_of_open_matrices`**. Let `W = Fin n → ℝ`, `Y = Fin r → ℝ`, and fix `E₀ : W → P`. If `O ⊆ Matrix (Fin r) (Fin n) ℝ` is open and nonempty and `∀ M ∈ O, Reg(E₀, Matrix.toLin' M)`, then `∀ D : W →ₗ[ℝ] Y, Reg(0,D)`. Subtract the coupling at one `M₀ ∈ O`. The submodule of matrices regulable at zero plant coupling contains the open neighbourhood `O − M₀` of zero and therefore equals the whole matrix space.

### Final audit

```text
== lean RobustInternalModel (02:37:24)
exit 0 (02:37:33)
== axioms
MODULE RobustInternalModel constants 111 axioms [Quot.sound, Classical.choice, propext] beyond-standard []
exit 0
```

Round two adds **27 source declarations**: 8 definitions and 19 theorems. The full module contains **53 source declarations**: 2 structures, 11 definitions, and 40 theorems. The audit counted **111 Lean constants**. The warnings-as-errors build passed, and the longest source line is 99 characters.

### Changes and doubts

No round-one statement changed. The module header now covers both rounds. No paper claim required an extra premise. The error characterization is polynomial annihilation of a discrete-time sequence. The file proves no relation to real stability or error decay, no continuous-time result, no robustness under perturbations of the plant maps, and no existence theorem for a controller making a given loop nonresonant.

## Round three

**F1–F7 are done as stated.** Carrying the internal model transfers controller annihilators without a plant or a nonresonance hypothesis. The scalar integrator meets the plant and loop nonresonance hypotheses simultaneously over every field. The only changed theorem signature is `carries_of_taps`. Lean source · Full report

### Declarations and proofs

All maps below are linear over the arbitrary field `𝕜`. Write `p(T) = aeval T p`, `Carries(F,G,S) = CarriesInternalModel F G S`, and `Reg(E,D) = Regulates L S E D`. Free parameters are universally quantified.

| Target | Declaration and full statement | Proof |
|---|---|---|
| F1 | **`CarriesInternalModel.annihilator_transfer`**. For nontrivial `Y`, `Carries(F,G,S) → ∀ p : 𝕜[X], p(F)=0 → p(S)=0`. | Telescoping with `Z = G ∘ ν` produces a controller course driven by `ν ∘ p(S)`, which must vanish. A rank-one `ν : W → Y` detects any nonzero `p(S)w`. |
| F1 | **`CarriesInternalModel.minpoly_dvd`**. For nontrivial `Y` and finite-dimensional `V`, `Carries(F,G,S) → minpoly 𝕜 S ∣ minpoly 𝕜 F`. | Transfer the controller minimal polynomial and apply minimal-polynomial divisibility. |
| F2 | **`CarriesInternalModel.injective`**. For nontrivial `W`, `Carries(F,G,S) → Function.Injective G`. | Choose `φ w = 1`. If `G y = 0`, the zero controller course accepts `x ↦ φ x • y`. Carrying forces that map to vanish, so evaluation at `w` gives `y = 0`. |
| F2 | **`CarriesInternalModel.not_nonresonant`**. For nontrivial `W,Y`, `Carries(F,G,S) → ¬ Nonresonant F S`. | F1 sends a proposed witness `a(F)=0` to `a(S)=0`, contradicting `(u*a)(S)=1` on nontrivial `W`. |
| F3 | **`regulates_zero_of_fixed`**. For every `E₀ : W → P`, `(∀ D, Reg(E₀,D)) → ∀ D : W → Y, Reg(0,D)`. | Subtract `(E₀,0)` from `(E₀,D)` in `regulable L S`. The open-set theorem still uses its translated open set directly, since its hypothesis only supplies couplings in that set. |
| F4 | **`hasEigenvalue_of_regulates`**. For nontrivial `Y`, `(∀ D, Reg(0,D)) → Nonresonant L.A S → w ≠ 0 → S w = μ • w → L.F.HasEigenvalue μ`. | The eigenspace embedding sends a nonzero output vector to a nonzero controller eigenvector. No finite-dimensionality assumption is needed. |
| F5 | **`RegulatedCourse.isRun`**. Given `RegulatedCourse L S E D π σ` and any `w`, put `ξ t = (π(S^t w), σ(S^t w))`. Then `IsRun L S E D w ξ ∧ ∀ t : ℕ, runError L S D w ξ t = 0`. | Pair the updates from `RegulatedCourse.run` and use its zero-error equation. |
| F6 | **`integrator_loop`**. On scalar spaces let `I=1` and `L=⟨0,I,I,I,I,−I⟩` in field order `A,B,C,F,G,K`. Then `Nonresonant (loopStep L) I ∧ Nonresonant L.A I ∧ Carries(L.F,L.G,I) ∧ ∀ E D, Regulates L I E D`. | The step `(x,c) ↦ (−c,c+x)` is killed by `X²−X+1`, which evaluates to identity at `I`. The zero plant step uses `X`. The identity controller and input carry the model, so the loop equivalence gives all-coupling regulation. |
| F7 | **`carries_of_taps`**. Let `b` be monic, `d=b.natDegree`, and `b(S)=0`. For `θ : V → Y`, assume `θ ∘ b(F)=0`, `∀ i : ℕ, i+1<d → θ ∘ F^i ∘ G=0`, and `0<d → θ ∘ F^(d−1) ∘ G=id`. Then `Carries(F,G,S)`. | At degree zero, monic evaluation gives `b(S)w=w=0` for every `w`, so every error map vanishes. At positive degree the existing tap proof applies. |

F7 removes the argument `(hd : 0 < b.natDegree)` and changes the last-tap argument from an unconditional identity to that identity conditional on `0 < b.natDegree`. The positive-degree companion supplies it directly. The header and the docstrings of `carries_of_taps`, `companion_carries`, and `CarriesInternalModel.regulates_plant` were updated. All other theorem signatures are unchanged.

### Final audit

```text
== lean RobustInternalModel (02:50:27)
exit 0 (02:50:38)
== axioms
MODULE RobustInternalModel constants 120 axioms [Quot.sound, Classical.choice, propext] beyond-standard []
exit 0
```

The module has **61 source declarations**: 2 structures, 11 definitions, and 48 theorems. Eight theorems are new. The warnings-as-errors build passed. The longest source line is 100 characters.

### Draft findings

I checked both statements, all 21 laws against their bound declarations, all hypotheses and scope exclusions, both home entries including their readings, and the scope paragraph. The drafts were left as supplied. In the quotations below, trailing declaration citations and Markdown link targets are omitted. “Necessity” and “Equivalence” refer to the two JSON records.

**Previously excluded results now proved**

> That a controller exists making (0, D) regulated for every D with A nonresonant with S: no theorem here exhibits a loop meeting both premises.

> Over a general field, the passage from regulation of (E₀, D) for every D at one fixed E₀ to regulation of (0, D) for every D: one subtraction in the submodule of regulated pairs, not stated as a theorem; it is stated only over the reals, as the open-set theorem.

> That F has the eigenvalue μ (HasEigenvalue) under the premises of the eigenspace theorem with Y nontrivial: it follows from the injective map into the eigenspace but is not stated, although both walls state its failure.

> That a controller exists, or that K can be chosen, so that the loop step is nonresonant with S; and that the plant maps can vary in a neighbourhood: the corollary for every plant ranges over all plants whose loop is nonresonant, with no topology. No theorem here exhibits a loop meeting the equivalence's premises.

> That carrying the internal model, with Y nontrivial, transfers every controller annihilator to S without any nonresonance premise: argued by the reader from the telescoping identity with T = F and Z = G composed with a functional-valued map, not stated in Lean. Stated, it would join the equivalence to the annihilator conclusion of the record on regulation under every coupling without nonresonance of the plant.

Necessity exclusions **5, 7 and 8** are now proved by `integrator_loop`, `regulates_zero_of_fixed`, and `hasEigenvalue_of_regulates`, respectively. Equivalence exclusion **5** is now proved by `CarriesInternalModel.annihilator_transfer`, with `CarriesInternalModel.minpoly_dvd` in finite controller dimension. Equivalence exclusion **4** is **partially discharged**: the integrator exhibits a plant, controller and gain with nonresonant loop. Synthesis for a prescribed plant and robustness under neighbourhood perturbations of plant maps remain open here. No other complete exclusion became a theorem in this round.

**The space embedded at an eigenvalue**

> Regulation under every coupling forces the exosystem into the controller.

> This is an algebraic form of the necessity half of Francis and Wonham's internal model principle (1975, 1976), with the output multiplicity the single-course result above lacked: one embedded copy of the exosystem's eigenspace, or of an observed cyclic part, per independent output direction.

> Multiplicity is geometric only.

`eigenspace_embedding` embeds **Y** in **eigenspace F μ** given one nonzero exosystem eigenvector at μ. It gives no embedding of the entire eigenspace of S per output direction. `cyclic_copies` embeds one copy of a specified observable cyclic span per independent output direction. A faithful headline is “All-error-coupling regulation with a nonresonant plant forces controller copies of observable cyclic motion.” The eigenspace bound concerns geometric multiplicity. The cyclic embedding additionally preserves the step on the span. Neither statement computes algebraic multiplicities.

**The direction of annihilator transfer in the scalar wall**

> Scalar witnesses over any field show both premises needed: with A = S = 1 every (0, D) is regulated by the plant alone while F = 0 has neither the annihilator nor the eigenvalue of S; with all loop maps zero every (E, 0) is regulated and A is nonresonant, but C is not onto, (0, 1) is not regulated and F has no eigenvalue 1.

> Scalar witnesses: with A = S = 1 the plant alone regulates every (0, D) while the zero controller has neither the annihilator nor the eigenvalue of S; with every loop map zero and C not onto, every (E, 0) is regulated but (0, 1) is not, and the controller has no eigenvalue 1.

> Scalar witnesses over any field show that a resonant plant can regulate every (0, D) while the controller lacks the annihilator and eigenvalue of S, and that without C onto every (E, 0) can be regulated while (0, 1) is not.

`resonant_plant_wall` exhibits a **controller** annihilator that fails on the exosystem: X(F)=0 and X(S)≠0. There is no distinguished “the annihilator,” and the theorem does not assert that common annihilators are absent. The example has A=C=S=1, B=F=G=K=0, and F has no eigenvalue 1. In `unreachable_output_wall`, S=1 and all six loop maps vanish. The examples test distinct implications: dropping plant nonresonance breaks necessity, and dropping surjectivity of C breaks the passage from every plant coupling at fixed D₀.

**Regulation assumptions on individual courses**

> In the necessity theorems the premise is that (0, D) is regulated for every D: the plant coupling is zero and the error coupling ranges over all linear maps.

> No regulation premise is used.

> Then π and D vanish on every S-invariant subspace of the kernel of σ, and every D has some σ with σ∘S = F∘σ and kernel inside the kernel of D; with A nonresonant alone, one linear H reads D = H∘σ off every regulated course for (0, D), for every D.

> If every (0, D) is regulated and A is nonresonant with S, then pi and D vanish on every S-invariant subspace of the kernel of sigma, every D has a sigma with sigma S = F sigma and kernel inside the kernel of D, and with A nonresonant alone one linear map H from V to Y has H sigma = D on every regulated course for (0, D) for every D.

> If C is onto, regulation of (E, D₀) for every E and one D₀ gives regulation of every pair, hence the premise above.

`RegulatedCourse.vanishes_on` assumes a particular regulated course (π,σ) for (0,D) and plant nonresonance. It needs no regulation hypothesis about other couplings. `exists_intertwiner_ker_le` does assume every (0,D) is regulated. In `exists_common_readout`, H exists from plant nonresonance alone, but Hσ=D is conditional on (π,σ) being a regulated course. Finally, `regulates_all_of_plant` supplies the **regulation** premise above. It does not supply plant nonresonance.

**Real matrices and topology**

> Let W = Fin n → ℝ and Y = Fin r → ℝ, with P, U and V real vector spaces carrying no topology, and fix one plant coupling E₀.

> The regulated pairs form a submodule, so regulation on a spanning set is regulation of every pair; over the reals, regulation of (E₀, M) for every matrix M in a nonempty open set, at one fixed E₀, gives regulation of (0, D) for every D.

`regulates_of_open_matrices` requires no topology on P,U,V. It applies equally if they have one. The open set lives in real r×n matrices with W=Fin n → ℝ and Y=Fin r → ℝ, and M enters as Matrix.toLin' M. `regulates_zero_of_fixed` separately handles all D at fixed E₀ over an arbitrary field.

**Linear maps and the supplied readout**

> Nonresonance of T with S makes every map that carries S to T on an S-invariant subspace vanish there.

> Call T nonresonant with S when some a kills T and some u has (u·a)(S) = 1; coprime annihilators, and in finite dimension coprime minimal polynomials, give it, and it makes any map carrying S to T on an S-invariant subspace vanish there.

> A step T is nonresonant with S when some polynomial a kills T and some u makes u a evaluated at S the identity; coprime annihilators give it, in finite dimension coprime minimal polynomials, and it makes every map carrying S to T on an S-invariant subspace vanish there.

> Such a readout exists whenever M is finite-dimensional, so for finite-dimensional M the copies need no readout.

> For r independent vectors of Y and a scalar readout observing the span of the S^t w, the controller holds r independent copies of S on that span; a finite-dimensional span always has such a readout, so then the copies need none.

In `Nonresonant.vanishes`, the map is a **linear map W → Q** intertwining the steps on M. Arbitrary functions are outside its statement. For `exists_observable_readout` and `finite_cyclic_copies`, an observable linear readout exists on the ambient W and need not be supplied as a hypothesis. “No readout supplied” also avoids suggesting that observability has failed.

**What the wall without an onto readout implies**

> Without C onto, regulation of every (E, D₀) does not give regulation of every pair, and with A nonresonant it still leaves F without the exosystem's eigenvalue.

`unreachable_output_wall` shows that a nonresonant plant with a nonsurjective readout **can** leave F without the exosystem eigenvalue, even when every (E,0) is regulated. It gives one example, not a universal conclusion that the eigenvalue is absent.

**Different nonresonance premises**

> Nonresonance of A with S is a premise of the kernel, annihilator, eigenspace, copies and common-readout theorems; it is a polynomial condition (some a kills A and u·a is the identity at S), implied by coprime annihilators.

> Nonresonance of the loop step with S, given by witnesses a and u, is a premise of the Sylvester uniqueness, of the run characterization, of the equivalence and of its corollary; the bridge to annihilator transfer also assumes A nonresonant with S and Y nontrivial.

> Here time is discrete, the field is arbitrary, nothing is said of stability, the plant's maps A, B, C and the controller are fixed and only the couplings E and D of the exosystem vary, and that plant (or loop) and exosystem share no mode is a premise (nonresonance), where in their setting perturbations of the plant remove such a coincidence.

> Their time is continuous and their field the reals, their loop is stable, and what varies is the plant's own maps in a neighbourhood; here time is discrete, nothing is said of stability or decay, the plant's maps are fixed while the couplings of the exosystem vary, and that plant and exosystem share no mode is a premise rather than something perturbation secures.

`Nonresonant.existsUnique_sylvester` assumes Nonresonant T S for arbitrary T. Its loop application specializes T to loopStep L. The regulation-based necessity theorems use Nonresonant A S. The all-coupling equivalence uses Nonresonant (loopStep L) S, and its every-plant corollary permits A,B,C,K to vary subject to that condition for each choice. F1 requires neither nonresonance premise. Over arbitrary fields and in unrestricted dimension, the exact meaning of nonresonance is its polynomial witness. “Share no mode” should not be substituted for a theorem about field-valued eigenvalues. Statements about historical plant perturbations are external comparisons, not conclusions of these declarations.

**Which polynomial kills the error**

> Then (E, D) is regulated exactly when a, evaluated at the shift on ℕ → Y, kills the error sequence of every run from every exosystem start and initial state: the error carries only the loop's own modes.

> Regulation here is the existence of an invariant course with zero error, and the run characterization is annihilation of the error sequence by a polynomial in the shift.

> With Y nontrivial and A also nonresonant with S, killing every run's error for every (0, D) transfers every controller annihilator to S.

> With Y nontrivial, A nonresonant with S and a, u witnessing nonresonance of the loop step, killing every run's error for every (0, D) transfers controller annihilators to S.

`regulates_iff_run_errors` uses the **same witness a** with a(loopStep L)=0 and (u·a)(S)=1. It characterizes regulation by a(shift)e=0 for every run and start. An unspecified polynomial killing each error is insufficient. “Only the loop’s own modes” can be read precisely as the run error being a readout of T^t applied to its initial displacement from the regulated course, as in `IsRun.sub_course`; no spectral decomposition is asserted. `annihilator_of_run_errors` tests this same a for every D at E=0, with nontrivial Y and plant nonresonance. The same qualification applies to the identical scope-exclusion sentence in both records.

**Universal regulation is one side of the equivalence**

> If the loop step is nonresonant with S, every pair (E, D) is regulated exactly when (F, G) carries the internal model; so a controller carrying it regulates every pair for every plant A, B, C and output map K with which its loop step is nonresonant with S.

> If the loop step is nonresonant with S, every pair (E, D) is regulated exactly when (F, G) carries the internal model of S.

> If the loop step is nonresonant with S, every pair (E, D) is regulated exactly when (F, G) carries the model, so such a controller regulates every pair with every plant A, B, C and output map K whose loop step with it is nonresonant with S.

> The controller carries the internal model when sigma S = F sigma + G N forces N = 0; if the loop step is nonresonant with S, every pair is regulated exactly when the controller carries it, so such a controller regulates every pair with every plant and output map whose loop is nonresonant.

Parenthesize `regulates_all_iff_carries` as **(∀ E D, Reg(E,D)) ↔ Carries(F,G,S)** under loop nonresonance. A pointwise biconditional for each chosen pair would be stronger and is false in general. In `CarriesInternalModel.regulates_plant`, K is the controller output map. The draft’s collective reading is correct.

**Degree zero and the tap criterion**

> A monic annihilator b of S of degree d > 0 and a readout θ with θ∘b(F) = 0, zero taps θ∘F^i∘G for i + 1 < d and identity tap θ∘F^(d−1)∘G make (F, G) carry the model.

> Let b be monic of degree d > 0 with b(S) = 0, and θ a linear map from V to Y with θ∘b(F) = 0, θ∘F^i∘G = 0 whenever i + 1 < d, and θ∘F^(d−1)∘G the identity.

> The tap criterion and the companion controller assume a monic exosystem annihilator b of positive degree; the scalar decomposition of the companion holds for any polynomial b and any basis of Y, finite or not.

> With σ∘S^n expanded through the controller equation, a monic annihilator b of S of degree d > 0 and a readout θ with θ∘b(F) = 0, zero early taps and identity last tap make (F, G) carry the model.

> Iterating the controller equation gives sigma S^n = F^n sigma plus the transported inputs; a monic annihilator b of S of positive degree d and a readout theta with theta b(F) = 0, zero taps before d - 1 and identity tap at d - 1 make the controller carry the model.

These remain valid positive-degree specializations of `carries_of_taps`. In its full statement d may be zero, and only the final-tap identity is conditional on d>0. The concrete `companionInput` and `companion_carries` retain positive degree. The step and its scalar decomposition are defined for any polynomial, with d=b.natDegree (zero for the zero polynomial).

**The companion equivalence concerns the step**

> The companion controller of b on Fin d → Y, input at the last entry, meets this test with θ the first entry, so it carries the internal model of every S killed by b; for any basis of Y it is linearly equivalent to one scalar companion of b per basis vector.

> The companion controller of b on Fin d → Y, input at the last entry, passes that test with the first entry as readout, so it carries the model of every S that b kills, and for any basis of Y it is linearly equivalent to one scalar companion of b per basis vector.

> The companion controller of b on Fin d -> Y with input at the last entry passes this test, and for any basis of Y it is linearly equivalent to one scalar companion of b per basis vector.

> This is an algebraic, discrete-time counterpart of the sufficiency and characterization side of the internal model principle: under the loop's nonresonance with the exosystem, regulating every coupling is a property of the controller alone, and a reduplicated companion model, one per output coordinate, has it.

`companion_carries` applies when its chosen monic positive-degree b annihilates S. `companion_scalar_copies` conjugates **F_b** to the step on a finitely supported direct sum of scalar companion spaces, for any b and any output basis. It does not assert conjugacy of the input maps, readouts or entire closed loops. Equivalence law 7 already distinguishes these statements correctly.

**Where the initial state lies**

> A regulated course for (E, D) is a pair of linear maps π from W to P and σ from W to V with π∘S = A∘π + B∘K∘σ + E, σ∘S = F∘σ + G∘(C∘π + D) and C∘π + D = 0: plant state π v and controller state σ v whenever the exosystem is at v, with zero error.

The equations are correct. Qualify the gloss with “on this course.” For each w the run starting at (π w,σ w) follows (π v,σ v) with zero error (`RegulatedCourse.isRun`). Other initial states have the displacement in `IsRun.sub_course`.

**A run’s initial displacement**

> Runs exist from every start and initial state and differ from an invariant course by powers of the unforced step.

`exists_run` provides a run for each pair of starts. For the same couplings and exosystem start, `IsRun.sub_course` says exactly ξ t − X(S^t w) = T^t(ξ 0 − X w). The initial displacement is the argument of the power.

**The remaining scope claims**

> It is not Francis and Wonham's theorem: nonresonance stands where they have a stable loop and perturbations of the plant, the run criterion is annihilation of the error by the loop's polynomial, not its decay, and no theorem here relates the two or shows that a nonresonant loop can be reached by choosing the controller.

> Francis and Wonham's theorem itself, continuous time, stability of the loop and decay of the error and any relation between them and these algebraic statements, perturbation of the plant's own maps in a neighbourhood, the existence of a controller making a loop nonresonant, algebraic multiplicity and invariant factors, the transfer of annihilators from carrying the model alone, and the similarity of a companion with the exosystem on a cyclic span are outside the proof.

Remove transfer from carrying alone from the exclusions (`CarriesInternalModel.annihilator_transfer`). Replace blanket controller nonexistence-of-construction language with “no synthesis theorem for a prescribed plant.” `integrator_loop` gives a concrete successful choice. The run theorem singles out the witness polynomial, not a canonical loop polynomial. The continuous-time, stability/decay, plant-neighbourhood, general invariant-factor, and cyclic-companion similarity exclusions remain. No Lean result identifies nonresonance with stability.

**New coverage for the records.** Necessity laws 1, 2 and 8 can now bind `RegulatedCourse.isRun`, `regulates_zero_of_fixed`, and `hasEigenvalue_of_regulates` respectively. State the eigenvalue conclusion with nontrivial Y. In the equivalence record, add F1, F2 and the integrator. In particular, F2 needs nontrivial W for injectivity of G, and nontrivial W **and** Y for failure of controller nonresonance. Both records’ next-work lists still mention items completed here. The remaining law texts agree with their bindings. Both records also describe Francis and Wonham’s theorem in their first exclusion. That historical comparison was checked only for its description of this lane, not against the original papers.

**Doubts.** No requested mathematical implication failed. Failure of polynomial nonresonance in F2 is the exact formal conclusion. It does not by itself exhibit a common eigenvalue in the ground field. The integrator witnesses compatibility of the two sets of regulation premises; one scalar example does not establish realizability for every prescribed plant or exosystem.
