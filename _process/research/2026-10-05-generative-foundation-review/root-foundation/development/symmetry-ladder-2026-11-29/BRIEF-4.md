# Brief for the fourth part of row SY (29 November 2026): the three closings

Read `tmp/symmetry-ladder-2026-11-29/BRIEF.md` first: "What we are doing" and "Rules for every lane" bind you unchanged (write only in your lane folder, Lean only through the queue script one run at a time, about 25 runs, core modules end `unclean: []` and `with_axioms: {}`, no `sorry`, no `axiom`, no warnings, never weaken a statement silently, a failed target honestly reported is a result, final report at most 300 words). Then read `THE-LADDER.md` (its section on the third part and its "Still open" list), `joined/RESULT.md` (commands, and the `joined/oleanpath` recipe that lets a Mathlib-side file import the joined files), and the joined Lean your lane names. All paths are under `/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/`. The umbrella `Mathlib.olean` is not built: import specific Mathlib modules as the joined files do.

## Why this part

The third part proved three theorems around the square gap of a reading conserved on average and left three questions open. Ren said: "alright, aim for the end." Each lane closes one question as far as it can be closed, and says plainly where it stops. Outside literature is cited from memory, not looked up (Choi and Kadison–Schwarz; Doob; absorbing chains; odometers and inverse limits): say so in docstrings.

## Lane I (Mathlib side): `lanes/I/SchwarzGap.lean` — the quantum gap and where it is zero

Import the joined `KrausConserved` (and through it the operator layer). Kraus family `K` with `∑ (K i)ᴴ * K i = 1`, `dual A := ∑ (K i)ᴴ * A * K i`.

1. **Target (the gap as one sum).** For every matrix `A`, with `B := dual A`: `∑ i, (A * K i - K i * B)ᴴ * (A * K i - K i * B) = dual (Aᴴ * A) - Bᴴ * B`. So `gap A := dual (Aᴴ * A) - (dual A)ᴴ * dual A` is positive semidefinite. Lane F's `commutator_sum_sq` should follow as the case `dual A = A`: prove it again by calling yours.
2. **Target.** `gap A = 0 ↔ ∀ i, A * K i = K i * dual A`.
3. **Target (the part on which the map is multiplicative).** If `gap A = 0` then `dual (X * A) = dual X * dual A` for every `X`; the matrices of zero gap contain `1` and are closed under product (and say whether under sum and scalar: the intertwining form makes it so).
4. **Target (the join left unproved in the third part).** For a stochastic matrix `P` written as the channel `KrausConserved` already builds, and `A` the diagonal matrix of a reading `f`: `gap A` is the diagonal matrix of `P (f^2) - (P f)^2`. Then, for `f` conserved on average, that is the diagonal of `OpennessStorage`'s `gap f` (import the joined `OpennessStorage` and prove by proof term).
5. Witnesses: for a unitary conjugation every matrix has zero gap; for amplitude damping (from `GeneratorExchange`), which matrices have zero gap (expected: the scalars only; prove what is true).
6. Try, and report how far: the zero-gap sets of the iterated dual maps are nested, and by finite dimension stabilize. Do not force this; one clean partial result (nestedness, or stabilization of the dimension) is enough.

**How it could fail:** if 1 needs more than `∑ (K i)ᴴ * K i = 1`; if 3 is false as stated (say which side multiplies).

## Lane J (Mathlib side): `lanes/J/LocksAndSpread.lean` — which lock, and the spread as the total

Import the joined `OpennessStorage` and `MarkovConserved`. Stochastic `P` on a finite type; `f` conserved on average where `P f = f`.

1. **Target.** If every state reaches, by positive-probability steps, some state of a set `A`, a reading conserved on average that vanishes on `A` vanishes everywhere. (`eq_zero_of_absorbing` assumed the states absorbing; show the absorbing premise was not needed and obtain that theorem as a case.)
2. **Target (closed classes).** Call a set `C` a closed class where every positive-probability step from `C` stays in `C` and every state of `C` reaches every other by such steps. A reading conserved on average is constant on each closed class.
3. **Target (the spread is determined by the gaps, with no limit).** With `m`, `M`, `V` as in `avg_spread`, on a chain where every state reaches a state at which `f` is `m` or `M` and those states are absorbing: if `U` satisfies `P U = U - gap f` everywhere and `U = 0` at those states, then `U = V`.
4. Try, and report how far (limits): (a) with every state reaching an absorbing state, the mass off the absorbing states after `n` steps tends to zero; (b) then `Pⁿ V → 0` and `∑ t < n, Pᵗ (gap f) → V` pointwise, for `f` two-valued at the absorbing states; (c) for each absorbing state `a` the chance of having been absorbed at `a` by step `n` is nondecreasing and bounded, its limit is conserved on average, equals one at `a` and zero at the other absorbing states. With 1 this gives: readings conserved on average correspond exactly to assignments of a value to each absorbing state.

**How it could fail:** 2 if "reaches every other" is needed in a stronger form; 4 may not fit the budget: report exactly which of (a), (b), (c) is proved.

## Lane K (core, no axioms): `lanes/K/overlay/Becoming/ReturnInReadings.lean` — what replaces the returning core in an open system

Copy the five core modules of `joined/overlay/Becoming/` unmodified into your overlay and import `Becoming.RecurrentCore`. Read `RecurrentCore`, `CoarserSteps`, `L/becoming/Becoming/Laws.lean` (`ProjectedLaws.Commuting`, `FibreConsistent`, `reduced_law_exists_iff`), `L/becoming/Becoming/Recurrence.lean` (`revisits_within`, `unlisted_of_new`), and `L/becoming/Becoming/Kernel/Diagonal.lean` (`Unfolds`, `unfolding_unfolds`).

Setting: a determined law `T : S → S` on any type, a reading `q : S → Q`, a reduced law `T' : Q → Q` with `q (T s) = T' (q s)`, and a list holding every element of `Q`.

1. **Target (every listed consistent reading is eventually returning).** There is `k ≥ 1` such that for every `s`, the reading `q` of the `k`-th iterate of `s` returns under `T'`. (From `RecurrentCore.reaches_returning_of_list` at `T'` and the commuting of `q` with iterates.)
2. **Target (every such reading is blind somewhere along a course that never returns).** If no iterate of `s` returns under `T`, the stages of its course are pairwise different configurations, and there are two different stages that `q` reads alike. So no reading into a listed space is one-to-one on such a course, with or without consistent fibres (say which premise is actually needed).
3. **Target (the witness).** The successor on the natural numbers: no configuration returns; for each `m ≥ 1` the remainder modulo `m` is a reading with consistent fibres into a listed space whose reduced law has every configuration in its core; and any two different numbers are told apart by one of these readings. So the readings together tell every two stages apart, each one returns, and none holds the course.
4. Refinement, as far as it goes: where one listed reading factors through another (`q₁ = g ∘ q₂`) with both reduced laws, the returning of the finer is carried to the coarser.
5. Try: join with `Diagonal.Unfolds` by proof term (a course that `Unfolds` never returns), or say why the two notions do not meet.
6. Optional, only if cheap: on the core of a law at an idempotent scale, state the law's powers as a group in lane A's `WeightGroup` structure (`joined/overlay/Becoming/WeightedCourses.lean`), so that "a group" is an object and not a reading. Skip and say so if it needs choice or function extensionality.

**How it could fail:** 1 if commuting with iterates needs more than the one-step equation; 2 if only a double negation is reachable with nothing decided (then state that form and say so); 3 if "told apart by some modulus" needs arithmetic that brings in an axiom (then give the cleanest axiom-free form you can and say what was lost).
