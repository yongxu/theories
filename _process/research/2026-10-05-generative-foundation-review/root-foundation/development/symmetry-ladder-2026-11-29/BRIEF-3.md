# Brief for the third part of row SY (29 November 2026)

Read `tmp/symmetry-ladder-2026-11-29/BRIEF.md` first: its sections "What we are doing" and "Rules for every lane" bind you unchanged (write only in your lane folder, Lean only through the queue script one run at a time, about 25 runs, core modules end `unclean: []` and `with_axioms: {}`, no `sorry`, no `axiom`, no warnings, never weaken a statement silently, a failed test honestly reported is a result, final report at most 300 words). Then read `tmp/symmetry-ladder-2026-11-29/THE-LADDER.md` and the joined Lean in `tmp/symmetry-ladder-2026-11-29/joined/` that your lane names.

## Why this part

The second part proved, for a finite chain, that a reading and its square are both conserved in expectation exactly where the reading is constant along every step (`conserved_and_square_iff` in `joined/symmetry-ladder/MarkovConserved.lean`), with a three-state wall. The proof is one sum of squares. Ren asked whether understanding can be pushed further. The proposal he approved: that sum of squares is the centre. It should give (F) the exact relation between symmetry and conservation for open quantum systems, (G) an exact account of how much of the future each step settles, and (H) the group that every finite law contains. Each lane states how its claim could fail; report that outcome first.

Known mathematics here is cited from memory, not looked up: Choi's multiplicative domain; Baez and Fong (2013); Doob's decomposition; the idempotent power in a finite monoid. Say so in docstrings where you name them.

## Lane F (Mathlib side): `lanes/F/KrausConserved.lean`

Complex matrices on a finite type. A family `K : ι → Matrix n n ℂ` (finite `ι`) with `∑ i, (K i)ᴴ * K i = 1`. Dual map `dual A := ∑ i, (K i)ᴴ * A * K i`; the channel `Φ X := ∑ i, K i * X * (K i)ᴴ`. Reuse `QuantumOperatorLayer.QuantumOperatorBase`'s `KrausChannel` if cheap (lane D's `joined/symmetry-ladder/GeneratorExchange.lean` does), plain matrices otherwise. No import of unlanded core.

1. The identity: `∑ i, (A * K i - K i * A)ᴴ * (A * K i - K i * A) = dual (Aᴴ * A) - Aᴴ * dual A - dual Aᴴ * A + Aᴴ * A`.
2. **Target:** `dual A = A ∧ dual (Aᴴ * A) = Aᴴ * A ↔ ∀ i, A * K i = K i * A`. (Note `dual Aᴴ = (dual A)ᴴ`.) For Hermitian `A` this reads: `A` and `A * A` are both fixed exactly where `A` commutes with every Kraus operator.
3. Commuting gives covariance: if `A` is unitary and commutes with every `K i` then `Φ (A * X * Aᴴ) = A * Φ X * Aᴴ`. More generally, covariance follows where each `K i` commutes with `A` up to a phase `c i` of modulus one.
4. **Walls.** (a) Covariance without commuting: amplitude damping from `GeneratorExchange.lean` is covariant under `Z`, and `Z` does not commute with `K₁` (it anticommutes), consistently with `Z` not being fixed. (b) Fixed without the square: an explicit small channel and an `A` with `dual A = A` and `dual (A * A) ≠ A * A`; the three-state chain of `MarkovConserved.lean` written as a channel is a candidate, any explicit one will do.
5. Try: derive `conserved_and_square_iff`'s statement for a stochastic matrix as the commutative case of 2 by proof term. If the square roots of the entries make this costly, stop and report it as not done.

**How it could fail:** if 2 needs an extra premise (a faithful invariant state, unitality, Hermitian `A`), say exactly which and why. Do not assume one silently.

## Lane G (Mathlib side): `lanes/G/OpennessStorage.lean`

Finite `ι`, `P : ι → ι → ℝ` nonnegative with rows summing to one, `(P f) i := ∑ j, P i j * f j`. `f` is conserved on average where `P f = f`. Its square gap at `i` is `gap f i := ∑ j, P i j * (f j - f i)^2`. No import of unlanded core; you may copy lemmas from `MarkovConserved.lean`.

1. For `f` conserved on average: `(P (f^2)) i = (f i)^2 + gap f i`.
2. **Target (the identity).** For `f` conserved on average and any constants `m M`, with `V i := (M - f i) * (f i - m)`: `(P V) i = V i - gap f i`. So the spread still to come falls in expectation by exactly the square gap, at every state of every stochastic `P`.
3. Telescoped: with `Pⁿ` the `n`-fold operator, `∑ t < n, (Pᵗ (gap f)) i = V i - (Pⁿ V) i`, and where `m ≤ f ≤ M` this is at most `V i`.
4. **Target (which lock).** Call `a` absorbing where `P a a = 1`. Suppose from every state some sequence of positive-probability steps reaches an absorbing state. Then a reading conserved on average that vanishes at every absorbing state vanishes everywhere; so two such readings that agree at the absorbing states agree everywhere. (Hint: a maximum of `f` over the finite state space passes to every positive-probability successor.)
5. At an absorbing state the gap is zero; where `f` takes only the values `m` and `M` at absorbing states, `V` is zero there.
6. Witness: the three-state chain of `MarkovConserved.lean` with `f = (0, 1/2, 1)`: `V` at the middle is `1/4`, the gap there is `1/4`, and after one step `P V = 0`.

**How it could fail:** if 2 holds only for absorbing chains or only for two-valued outcomes, it is a witness and not a law: say which. If 4 cannot be done for absorbing states in budget, report how far it went; closed classes of more than one state are not asked.

## Lane H (core, no axioms): `lanes/H/overlay/Becoming/RecurrentCore.lean`

Copy `joined/overlay/Becoming/{ConjugatePairing,WeightedCourses,SymmetryLadder,CoarserSteps}.lean` unmodified into your overlay and import `Becoming.CoarserSteps`. Read `CoarserSteps` (`coarser`, `Erased`, `IdempotentScale`, `erased_iff_idem`, `idempotent_scale_of_list`), `SymmetryLadder`'s `MapFamily`, `Invertible`, `reaches_symm`, and `L/becoming/Becoming/Recurrence.lean` (`Returns`, `Lossless`, `lossless_iff_returns`, `revisits_within`, `unheld_of_new`).

At an idempotent scale `k` of a determined law `T`, call `x` in the core where the `k`-fold step fixes it.

1. The `k`-fold step of any configuration is in the core; `T` carries the core into itself; on the core `k` steps of `T` are the identity.
2. **Target:** `x` is in the core exactly where `x` returns under `T` (some positive number of steps brings it back). Use `Recurrence`'s own notion of returning and prove the equivalence to it; do not define a parallel one unless theirs does not fit, and then say why.
3. On the core nothing is erased: two core configurations that `T` erases are equal. Try to obtain this, or `T`'s injectivity on the core, as a call of `Recurrence`'s `Lossless` laws.
4. **Target (the group found).** On the subtype of core configurations, the restrictions of the powers of `T` form a `SymmetryLadder.MapFamily` that is `Invertible`; so by `reaches_symm` reach among core configurations returns.
5. **Target (the other half).** Where a list holds every configuration, every configuration reaches a returning one within the idempotent scale's steps (from `idempotent_scale_of_list`). Contrapositive, as far as it goes with nothing decided: a law with a configuration none of whose iterates returns has no list holding every configuration.
6. Witness: `Cycle3` has the whole space as core at `k = 3`; `Merge3` has core `{a, c}` at `k = 1`.

**How it could fail:** if `Recurrence.Returns` and the core do not coincide without an extra premise; if 4 needs choice or decidability to build the subtype family; if 5 holds only up to a double negation. Say exactly which.
