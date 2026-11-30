# Row MP9, lane R, round two: the closed loop itself, the converse, and a controller that suffices

Same folder, same file (`lane-r/RobustInternalModel.lean`), same rules and build commands as round one. Build on your round-one definitions; keep their statements unless something below forces a change, and say so if it does.

Round one proved what regulation for every coupling forces in the controller. This round says what a regulated course means for the loop's own runs, turns the principle into an equivalence, and gives a controller that has the property.

## The mathematics (argued on paper; you check it in Lean)

**(h) The loop as one step.** On `P × V` put `loopStep (x, c) := (A x + B (K c), F c + G (C x))` and, for couplings, `loopInput E D w := (E w, G (D w))`. A linear `X : W →ₗ[𝕜] P × V` is an invariant course when `X ∘ₗ S = loopStep ∘ₗ X + loopInput E D`; with `Π := fst ∘ₗ X`, `Σ := snd ∘ₗ X` this is exactly equations 1 and 2 of a regulated course.

**(i) A Sylvester equation.** If `Nonresonant T S` for a step `T` on any space `Q`, then for every `N : W →ₗ[𝕜] Q` there is exactly one `X : W →ₗ[𝕜] Q` with `X ∘ₗ S = T ∘ₗ X + N`.
- *Uniqueness.* If `Z ∘ₗ S = T ∘ₗ Z` then `Z = Z ∘ₗ (u*a)(S) = (u*a)(T) ∘ₗ Z = 0` (round one's (c) with `M = ⊤`).
- *Existence.* First a telescoping identity, for every polynomial `q` and every `Z : W →ₗ[𝕜] Q`: there is `X` with `X ∘ₗ S - T ∘ₗ X = Z ∘ₗ q(S) - q(T) ∘ₗ Z`. Induction on `q`: constants give `X = 0`; sums add; and if it holds for `q` at every `Z`, then for `X * q` use `Z ∘ₗ S ∘ₗ q(S) - T ∘ₗ q(T) ∘ₗ Z = [(Z ∘ₗ S) ∘ₗ q(S) - q(T) ∘ₗ (Z ∘ₗ S)] + [(q(T) ∘ₗ Z) ∘ₗ S - T ∘ₗ (q(T) ∘ₗ Z)]`, so take the `X` for `q` at `Z ∘ₗ S` plus `q(T) ∘ₗ Z`. Now apply it with `q := a` (so `a(T) = 0`) at `Z := N ∘ₗ u(S)`: `X ∘ₗ S - T ∘ₗ X = N ∘ₗ u(S) ∘ₗ a(S) = N`.

**(j) Runs.** A run from exosystem start `w` is `ξ : ℕ → P × V` with `ξ (t+1) = loopStep (ξ t) + loopInput E D ((S ^ t) w)`; its error is `e t := C (ξ t).1 + D ((S ^ t) w)`. Runs exist from every initial state. If `X` is an invariant course, then `ξ t - X ((S ^ t) w) = (loopStep ^ t) (ξ 0 - X w)` for every run.

**(k) What regulation means for the runs.** Let `a`, `u` witness `Nonresonant loopStep S` (`aeval loopStep a = 0`, `aeval S (u * a) = 1`). Then a regulated course for `(E, D)` exists if and only if the error of every run, from every exosystem start and every initial state, is killed by `a` of the shift on `ℕ → Y`: `aeval (signalShift 𝕜 Y) a e = 0`. In words: the error carries only the loop's own modes and none of the exosystem's.
- *Only if.* With the course `X = (Π, Σ)` and `C ∘ₗ Π + D = 0`: `e t = C ((loopStep ^ t) ζ).1` with `ζ := ξ 0 - X w`, and `a` of the shift on a sequence `t ↦ L ((T ^ t) ζ)` is `t ↦ L ((T ^ t) (a(T) ζ)) = 0`. (`LinearInternalModel` has this pattern: `signalShift_generates_at` with `Generates.polynomial_output`.)
- *If.* Take the unique invariant course `X = (Π, Σ)` from (i), and the run from `ξ 0 = X w`: it stays on the course, so `e t = (C ∘ₗ Π + D) ((S ^ t) w)` and `a` of the shift gives `t ↦ (C ∘ₗ Π + D) ((S ^ t) (a(S) w))`. At `t = 0`, for every `w`: `(C ∘ₗ Π + D) ∘ₗ a(S) = 0`, and composing with `u(S)` gives `C ∘ₗ Π + D = 0`.

**(l) The principle as an equivalence.** Say the controller *carries an internal model* of `S` when no error of the exosystem's shape can drive it along a course of the exosystem unless that error is zero:
`CarriesInternalModel F G S := ∀ (Σ : W →ₗ[𝕜] V) (N : W →ₗ[𝕜] Y), Σ ∘ₗ S = F ∘ₗ Σ + G ∘ₗ N → N = 0`.
If `Nonresonant loopStep S`, then: `Regulates E D` for every `E` and `D` if and only if `CarriesInternalModel F G S`.
- *If.* For any `(E, D)` take the invariant course `(Π, Σ)` from (i); equation 2 reads `Σ ∘ₗ S = F ∘ₗ Σ + G ∘ₗ (C ∘ₗ Π + D)`, so `C ∘ₗ Π + D = 0`. The right-hand side does not mention the plant: a controller that carries the model regulates, for every coupling, with every plant whose loop with it is nonresonant. State that corollary.
- *Only if.* Given `Σ ∘ₗ S = F ∘ₗ Σ + G ∘ₗ N`, put `E := -(B ∘ₗ K ∘ₗ Σ)` and `D := N`. Then `(0, Σ)` satisfies equations 1 and 2 for `(E, D)`. A regulated course `(Π', Σ')` for `(E, D)` exists by assumption and satisfies them too; by uniqueness in (i), `Π' = 0` and `Σ' = Σ`; equation 3 gives `N = 0`.

**(m) A sufficient test, and the companion copy.** For any `Σ`, `N` with `Σ ∘ₗ S = F ∘ₗ Σ + G ∘ₗ N` and any `n`: `Σ ∘ₗ S ^ n = F ^ n ∘ₗ Σ + ∑ i < n, F ^ i ∘ₗ G ∘ₗ N ∘ₗ S ^ (n - 1 - i)`.
- *Tap criterion.* Let `b` be monic of degree `d` with `aeval S b = 0`, and `θ : V →ₗ[𝕜] Y` with `θ ∘ₗ aeval F b = 0`, `θ ∘ₗ F ^ i ∘ₗ G = 0` whenever `i + 1 < d`, and `θ ∘ₗ F ^ (d - 1) ∘ₗ G = id` (with `0 < d`). Then `CarriesInternalModel F G S`. (Apply `θ` to `Σ ∘ₗ b(S) = b(F) ∘ₗ Σ + ∑ n, b_n • ∑ i < n, F ^ i ∘ₗ G ∘ₗ N ∘ₗ S ^ (n - 1 - i)`: the left side is `0`, `θ ∘ₗ b(F) = 0`, and the only surviving term is `n = d`, `i = d - 1`, with coefficient `1`: `N = 0`.)
- *The companion copy.* For monic `b` of degree `d > 0`: `V := Fin d → Y`, `(F c) i := c (i+1)` for `i + 1 < d`, `(F c) (d-1) := -∑ j, b.coeff j • c j`, `G y :=` the vector with `y` in place `d - 1` and `0` elsewhere, `θ :=` the coordinate at `0`. It meets the tap criterion, so whenever `aeval S b = 0` it carries an internal model of `S`. (If the indexing over `Fin d` is too costly, an equivalent model is fine, for instance `Y`-valued polynomials modulo `b`; say what you built.) Its `F` contains one copy of the companion step of `b` for each coordinate of `Y`.
- *Pulling back.* If `τ : V →ₗ[𝕜] Z` with `τ ∘ₗ F = M ∘ₗ τ` and `τ ∘ₗ G = N₀`, and `CarriesInternalModel M N₀ S`, then `CarriesInternalModel F G S`.

**(n) A wall for (l).** Without nonresonance of the loop, carrying the model does not give regulation. Over any field, all spaces `𝕜`: `S = 1`, `A = 1`, `B = 0`, `C = 0`, `F = 1`, `G = 1`, `K = 0`. Then `CarriesInternalModel F G S` (`Σ = Σ + N` forces `N = 0`), yet `Regulates E D` fails for `E = 1` (equation 1 reads `Π = Π + 1`), and `Nonresonant loopStep S` fails.

**(o) Optional, over the reals: a neighbourhood is enough.** With `W = Fin n → ℝ`, `Y = Fin r → ℝ`: if for one `E₀` there is a nonempty open set `O` of matrices `Matrix (Fin r) (Fin n) ℝ` such that `Regulates E₀ (Matrix.toLin' M)` for every `M ∈ O`, then `Regulates 0 D` for every `D`, which is round one's premise. (The regulable couplings form a submodule; the matrices `M` with `(E₀, toLin' M)` regulable form a coset of a submodule of the matrices, and a submodule with nonempty interior is everything: `Submodule.eq_top_of_nonempty_interior'` or a neighbour of it.) Drop it if it costs more than about an hour, and say so.

## Targets

- **L1** (h): `loopStep`, `loopInput`, the invariant course, and its equivalence with equations 1 and 2.
- **L2** (i): the telescoping identity; existence and uniqueness (`∃!`).
- **L3** (j): runs, their existence from any initial state, the run-minus-course formula.
- **L4** (k): the equivalence between a regulated course and the errors of all runs being killed by `a` of the shift.
- **L5** (l): `CarriesInternalModel`; the equivalence under loop nonresonance; the corollary for every plant.
- **L6** (m): the power formula; the tap criterion; the companion copy (or an equivalent model) carries the model; pulling back.
- **L7** (n): the wall.
- **L8** one bridging corollary, so that the pieces are joined by proof and not only by prose: under `Nonresonant loopStep S` with witnesses `a`, `u`, and `Nonresonant A S`, if for every `D` the error of every run with couplings `(0, D)` is killed by `a` of the shift, then the conclusions of round one hold (state it for the annihilator conclusion `aeval F p = 0 → aeval S p = 0`, with `Y` nontrivial, as a call of L4 and round one).
- **L9** optional: (o).

Update the header docstring to cover both rounds, still saying what is not proved: continuous time; decay of the error and stability over the reals (here the algebraic statement (k) stands in their place, and no theorem relates the two); perturbation of the plant's own maps; the existence of a controller that makes the loop nonresonant.

## Hand back

Append "Round two" to `lane-r/REPORT.md` and give it as your final answer: each new or changed declaration with its full statement and one line on its proof; L1–L9 each as proved as stated / proved differently (how) / not proved (where it stopped); the output of the last `./build.sh r --audit` and the declaration count; any round-one statement you changed; doubts.
