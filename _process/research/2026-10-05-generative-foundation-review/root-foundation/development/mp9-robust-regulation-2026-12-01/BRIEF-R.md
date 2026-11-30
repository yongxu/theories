# Row MP9, lane R, round one: regulation that survives every change in how the exosystem enters forces the internal model

You are the implementer of a Lean lane (Lean 4 with Mathlib). An independent reader will read your statements afterwards. Work only in `/Users/ren/theories/tmp/mp9-2026-12-01/`, writing the new file `lane-r/RobustInternalModel.lean`. A second round (the closed loop's own dynamics, the converse and a sufficient construction) follows this one in the same file; design the definitions so that it can build on them.

## What we are doing

This repository proves its claims in Lean; a telling says only what is proved, with its premises. `LinearInternalModel.lean` (read it first: `base/LinearInternalModel.lean`, importable as `import LinearInternalModel`, namespace `Becoming.LinearInternalModel`) proves the internal model principle under exact regulation on one course: a linear controller that reproduces an exosystem's signal carries its observed modes. What it does not have is the principle of Francis and Wonham (1975, 1976): a controller whose regulation survives perturbation must contain a copy of the exosystem for each regulated output. The user has asked for it. Their theorem lives in continuous time over the reals, with loop stability and perturbations in a neighbourhood. This lane proves its algebraic core, over any field and in discrete time, with every premise explicit and a wall for each. Do not claim more than the statements say.

## The setting

A field `𝕜`; vector spaces `W` (exosystem), `P` (plant), `U` (input), `Y` (error, the regulated output), `V` (controller), each in its own universe. Linear maps:

- the exosystem's step `S : Module.End 𝕜 W`;
- the plant `A : Module.End 𝕜 P`, `B : U →ₗ[𝕜] P`, `C : P →ₗ[𝕜] Y`;
- the controller `F : Module.End 𝕜 V`, `G : Y →ₗ[𝕜] V`, `K : V →ₗ[𝕜] U`;
- the couplings of the exosystem: `E : W →ₗ[𝕜] P` into the plant, `D : W →ₗ[𝕜] Y` into the error.

The closed loop, in discrete time: `x (t+1) = A (x t) + B (K (c t)) + E (v t)`, `c (t+1) = F (c t) + G (e t)`, `e t = C (x t) + D (v t)`, `v (t+1) = S (v t)`. Bundle `A B C F G K` in a structure (say `Loop`) if that keeps statements readable; the couplings `E`, `D` and the exosystem `S` stay outside it, because they are what varies.

**A regulated course** for `(E, D)` is a pair of linear maps `Π : W →ₗ[𝕜] P`, `Σ : W →ₗ[𝕜] V` with

1. `Π ∘ₗ S = A ∘ₗ Π + B ∘ₗ K ∘ₗ Σ + E`,
2. `Σ ∘ₗ S = F ∘ₗ Σ + G ∘ₗ (C ∘ₗ Π + D)`,
3. `C ∘ₗ Π + D = 0`.

It is an invariant course of the closed loop (plant state `Π v`, controller state `Σ v` whenever the exosystem is at `v`) on which the error is zero. Say `Regulates E D` when one exists. (`Σ` is only a suggested letter; Lean reserves `Σ`, so pick another identifier.)

**Nonresonance** of a step `T : Module.End 𝕜 Q` with the exosystem: `Nonresonant T S := ∃ a u : 𝕜[X], aeval T a = 0 ∧ aeval S (u * a) = 1`. Some polynomial kills `T` and is invertible at `S`, with a polynomial inverse. It follows from coprime annihilators (`aeval T a = 0`, `aeval S b = 0`, `IsCoprime a b`), so in finite dimension from coprime minimal polynomials: "the two share no mode".

## The mathematics (argued on paper; you check it in Lean)

**(a) Linearity.** The pairs `(E, D)` with `Regulates E D` form a submodule of `(W →ₗ[𝕜] P) × (W →ₗ[𝕜] Y)`: the three equations are linear in `(E, D, Π, Σ)` together. So regulation on a set of couplings that spans is regulation for all couplings.

**(b) On a regulated course the controller runs by itself.** From 2 and 3, `Σ ∘ₗ S = F ∘ₗ Σ`. So for every start `w`, the controller from `Σ w` generates the signal `K ∘ₗ Σ` of the exosystem (`Becoming.LinearInternalModel.Generates F K (Σ w) S (K ∘ₗ Σ) w`), and `x t := Π ((S ^ t) w)`, `c t := Σ ((S ^ t) w)` is a run of the closed loop with zero error at every step.

**(c) Nonresonance kills intertwiners.** If `Nonresonant T S`, `M` is an `S`-invariant subspace of `W`, and `Π₁ : W →ₗ[𝕜] Q` satisfies `Π₁ (S x) = T (Π₁ x)` for all `x ∈ M`, then `Π₁ x = 0` for all `x ∈ M`. (On `M`, `Π₁ ∘ q(S) = q(T) ∘ Π₁` for every polynomial `q`, by invariance; with `q = u * a`, `Π₁ x = Π₁ (q(S) x) = u(T) (a(T) (Π₁ x)) = 0`.)

**(d) The core.** Suppose `Regulates 0 D` for every `D` (regulation survives every coupling into the error), and `Nonresonant A S` (plant and exosystem share no mode). Then for every `D` there is `Σ` with `Σ ∘ₗ S = F ∘ₗ Σ` and `ker Σ ≤ ker D`. (Take the course for `D`. `ker Σ` is `S`-invariant by (b). On it `Π (S x) = A (Π x)` by 1, so `Π` vanishes on it by (c), and `D x = -(C (Π x)) = 0` by 3.) More generally, on any `S`-invariant `M ≤ ker Σ`, `Π` vanishes and so does `D`.

**(e) What the controller must contain**, under the two premises of (d):
- *Annihilators.* If `Y` is nontrivial: `aeval F p = 0 → aeval S p = 0` for every `p`. (If `p(S) x ≠ 0`, pick `D` with `D (p(S) x) ≠ 0`; but `Σ (p(S) x) = p(F) (Σ x) = 0`, so `p(S) x ∈ ker Σ ≤ ker D`.) Hence, for finite-dimensional `V`, `minpoly 𝕜 S ∣ minpoly 𝕜 F`.
- *Eigenvalues, with multiplicity.* If `S w = μ • w` with `w ≠ 0`, there is an injective linear map from `Y` into the eigenspace of `F` at `μ`; so with `V` finite-dimensional, `finrank Y ≤ finrank (eigenspace F μ)`. (Pick `φ : W →ₗ[𝕜] 𝕜` with `φ w = 1`. The set `T` of pairs `(y, v) : Y × V` for which some course for `D := φ(·) • y` has `Σ w = v` is a submodule; it projects onto `Y` by the premise; `v` lies in the eigenspace since `F (Σ w) = Σ (S w) = μ • Σ w`; and `(y, 0) ∈ T` gives `y = D w = 0` by (d) on `M = span {w}`. A linear right inverse of the projection to `Y`, followed by the projection to `V`, is the map; or argue with ranks.)
- *Copies.* Let `γ : W →ₗ[𝕜] 𝕜` and `w₀ : W` with `Becoming.LinearInternalModel.ObservableOnOrbit S γ w₀` (the scalar readout `γ` observes the excited span `M₀ := cyclicSpan S w₀`), and let `y : Fin r → Y` be linearly independent. Then there is an injective linear map `J : (Fin r → M₀) →ₗ[𝕜] V` that intertwines `S` restricted to `M₀`, applied in each coordinate, with `F`. So the controller contains `r` independent copies of the exosystem's motion from `w₀`. (For each `i` take a course `(Π_i, Σ_i)` for `D_i := γ(·) • y i`. Put `J x := ∑ i, Σ_i (x i)` and `Π̃ x := ∑ i, Π_i (x i)`. `J` intertwines. `ker J` is invariant under the coordinatewise step; on it `Π̃` intertwines the coordinatewise step with `A`, so `Π̃ = 0` there by the argument of (c) applied coordinatewise (`(u * a)` of the coordinatewise step is still the identity); so `∑ i, γ (x i) • y i = -(C (Π̃ x)) = 0`, hence `γ (x i) = 0` for each `i`, and the same at every `S ^ t` applied coordinatewise, since `ker J` is invariant; observability gives `x i = 0`.)
- *An observable scalar readout exists* when the excited span is finite-dimensional (optional; drop it if it costs more than about an hour): `[FiniteDimensional 𝕜 (cyclicSpan S w₀)] → ∃ γ : W →ₗ[𝕜] 𝕜, ObservableOnOrbit S γ w₀`. (With `d` the dimension, `w₀, S w₀, …, S^(d-1) w₀` is a basis of the span; take the coordinate of `S^(d-1) w₀` and extend it to `W`. For `u = ∑_{i ≤ k} a_i S^i w₀` with `a_k ≠ 0`, `γ (S^(d-1-k) u) = a_k`.) With it, the copies theorem needs no `γ`.

**(f) The same from couplings into the plant.** If `C` is surjective and, for one `D₀`, `Regulates E D₀` for every `E`, then `Regulates E D` for every `E` and `D`; in particular the premise of (d) holds. (By (a), `Regulates E' 0` for every `E'`. With `R` a linear right inverse of `C` and `Π₀ := -(R ∘ₗ D)`, the pair `(Π₀, 0)` is a regulated course for `(Π₀ ∘ₗ S - A ∘ₗ Π₀, D)`. Add.)

**(g) Walls.** Each premise is needed.
- *The plant may hold the model.* Over any field, with all spaces `𝕜`: `S = 1`, `A = 1`, `C = 1`, `B = 0`, `F = 0`, `G = 0`, `K = 0`. Then `Regulates 0 D` for every `D` (`Π = -D`, `Σ = 0`), yet `aeval F X = 0` while `aeval S X ≠ 0`, and `F` has no eigenvalue `1` though `S 1 = 1 • 1`. Here `Nonresonant A S` fails. State these facts as one theorem.
- *An output the plant does not reach.* Over any field, all spaces `𝕜`: `S = 1`, `A = 0`, `B = 0`, `C = 0`, `F = 0`, `G = 0`, `K = 0`, `D₀ = 0`. Then `Regulates E 0` for every `E` and `Nonresonant A S` holds, yet `Regulates 0 D` fails for `D = 1` and `F` has no eigenvalue `1`. So (f) needs `C` onto.

## Targets

Names are suggestions; keep statements faithful to the quantifiers and premises above.

- **N1** the definitions: the loop data, `RegulatedCourse`, `Regulates`, `Nonresonant`.
- **N2** (b): the controller intertwines; `Generates` along the course; the run with zero error.
- **N3** (a): the submodule `regulable`, and `Regulates E D` for all `(E, D)` from a set of regulable couplings whose span is `⊤`.
- **N4** (c), and `Nonresonant` from coprime annihilators; in finite dimension from `IsCoprime (minpoly 𝕜 T) (minpoly 𝕜 S)`.
- **N5** (d): the core, in both forms (kernel inclusion; vanishing on an invariant subspace of `ker Σ`).
- **N6** (e) annihilators and the minimal-polynomial corollary.
- **N7** (e) eigenvalues: the injective map, and the `finrank` inequality.
- **N8** (e) copies; and, optional, the existence of `γ` with the corollary without `γ`.
- **N9** (f).
- **N10** (g): the two walls.

A header docstring that says what the file proves and what it does not: not continuous time, not stability or decay of the error, not perturbation of the plant's own maps `A`, `B`, `C` (they are fixed here; the couplings `E`, `D` vary), not the existence of a controller. Each theorem gets a docstring in plain English saying what it proves and under which premises; no "we".

## Rules

- No `sorry`, no `axiom`, no `native_decide`, no `set_option` that weakens checking, no `private` declarations. Only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Warnings are errors. Import `LinearInternalModel` and whatever specific `Mathlib.…` modules you use (not `import Mathlib`). Lines at most 100 characters.
- Namespace `Becoming.RobustInternalModel`; open `Becoming.LinearInternalModel` for `Generates`, `cyclicSpan`, `ObservableOnOrbit`.
- If a statement above is false or needs a further premise, do not weaken it silently: prove the nearest true statement, and report exactly what changed and why.

## How to build (this machine is shared and heavily loaded)

- Edit only under `/Users/ren/theories/tmp/mp9-2026-12-01/lane-r/`. Scratch files go there too; delete them when done.
- `./build.sh r` compiles `lane-r/RobustInternalModel.lean`; `./build.sh r Scratch.lean` a scratch file; `./build.sh r --audit` at the end prints the module's axioms.
- Another implementer shares the build lock (lane u). If `build.sh` says another build is running, wait a few seconds and call again.
- Never run `lake` in any form, and do not run `lean` except through `build.sh`. Do not touch anything under `experiments/`, `.lake/`, or outside this folder. Do not use git.
- Mathlib sources, read-only: `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/.lake/packages/mathlib/Mathlib/`.

## What to hand back

Write `lane-r/REPORT.md` and give the same as your final answer:
1. Each definition and theorem with its full statement, and one line on its proof.
2. For each of N1–N10: proved as stated / proved in a different form (exactly how) / not proved (where it stopped and why).
3. The output of the last `./build.sh r --audit`, and the count of declarations.
4. Doubts: anything in the paper argument that turned out wrong, any premise you had to add, any place where a docstring might say more than its statement.
