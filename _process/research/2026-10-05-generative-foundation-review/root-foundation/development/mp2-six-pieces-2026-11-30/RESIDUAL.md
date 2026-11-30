# Row MP2: residual items after the readers' confirm passes

Small points, to be handled at assembly before the joint build, or carried as the next step.

## conley (confirm: ready)
- [ ] `separating_iff_decided` docstring: say "decided as data" (the module header carries the distinction; the theorem's own docstring does not).
- Next step, not done: a separating reading forces its relation to be an equivalence, so `(∃ V, separating) ↔ (R is an equivalence ∧ a decision as data)` would drop the reflexive, symmetric and transitive premises.
- Open, stated in the module: whether a `Prop`-level decision of mutual reach suffices for a separating reading.

## imp (confirm: ready once the header sentence was fixed; fixed by hand and rebuilt clean, 47 theorems, no axioms)
- [x] Header "Not proved here": the "such as `Ramp`'s … needs a choice" sentence replaced with what the Lean shows.
- [x] Docstrings added to `searchStep_found` and `searchStep_keeps`; `Follower`'s docstring says it is open-loop.
- Low, left: `orbit_below`'s outer `∀ n` only carries the induction; `listed_model_factors` and `exosystem_square` could point to each other.
- Owed at landing (a fold): `RequisiteVariety.unreturning_needs_unlisted_agent` proved as a call of `listed_world_eventually_periodic`, once `RequisiteVariety` is on main and the new law is placed below it. Until then an `example` checks that the stock statement follows.
- Telling, corrected direction: where the regulator is listed and equality is decided, the world's part is a computed function of the regulator's state (the reader's telling had the direction reversed in one sentence).

## perron (confirm: ready; 45 theorems, three standard axioms only, checked on the final bytes)
- Low, left: header line 40 is long; the fact that `v` itself lies in the generalized eigenspace is used inside a proof and not stated on its own.
- Recognition, not a theorem: the link to the core's two-kind `ShareMixing.pool_gap` (the two modules measure spread differently).
- Next step, not proved: the imprimitive irreducible case; the exact second-eigenvalue modulus; algebraic simplicity through the characteristic polynomial; the bridges to Mathlib's `Matrix.IsPrimitive` and `linftyOpNormedRing` (owed already by row MP's `Perron.lean`).
- At landing: a `lean_lib` entry next to `Representation`, with `ObservationalFidelity` as a dependency, a manifest entry and a checker.

## complexity (confirm: ready after one sentence; fixed by hand, core rebuilt clean at 46 theorems, Mathlib side recompiled clean)
- [x] Finding A: the `word'` bound `4 * size s + 3` was called "the classical form, own size plus a constant". It is linear in the bit length (the classical order of growth); the exact room is `size n + 2 * size s + 1 ≤ n`. Header and `chaitin_limit_word'` docstring corrected.
- [x] Finding B: "a form of Chaitin's incompleteness theorem" is now "the computable-certifier form of Chaitin's limit".
- [x] Finding C: the `K` docstring's "equals classical plain complexity up to an additive constant" is marked a reading, not proved.
- [x] The eight `#print axioms` lines are removed from `KolmogorovCodes.lean` (their output is kept in `codes3.log`).
- Next step, not proved: a pairing whose overhead is the index's bit length plus a logarithmic term, which would bring the limit closer to "own size plus a constant"; prefix-free complexity; the halting probability; the incompleteness reading for a formal theory; `size = Nat.size`.
- At landing: `ShortDescriptions`' "What is not here" paragraph is out of date (row MP's module); `Mathlib.Computability` must be built in the main checkout for the Mathlib-side file; it needs a `lean_lib`, a manifest entry and a checker.

## brouwer (confirm: ready; header sentence fixed by hand and rebuilt)
- [x] Header: "cases of one law" reworded: the circle lane's staircase law is shown derivable from the path law by an `example`; it becomes a case by proof term when the fold lands.
- Owed at landing (a fold): `CircleAggregation.stair_same_row_then_column` proved through `GridFixedPoint.path_potential`, with the path law placed inside or below `CircleAggregation`.
- Low, left: `sign_change_cell`'s docstring cites only `near_labels_needed`, not also `common_zero_needed`; `unflat_cell_once` stands beside the main chain.
- For the integrator: three finite checks use `decide +kernel`, used nowhere else in the stock. It adds no axiom, and the reader recomputed all three enumerations independently; the gate's acceptance is untested.
- Next step, not proved: dimensions above two; fixed points over the reals (not provable without a classical principle); the passage from grids to continuous maps; Kakutani; Nash beyond 2×2.

## tree (confirm: ready after one stale docstring; fixed by hand and rebuilt clean, 78 theorems, no axioms)
- [x] `confs` docstring: now points to `mem_confs`, `full_of_mem` and `distinct_confs`.
- [x] Header: "the floor is the limit" reworded (the two bounds squeeze the share to the floor; no real-number limit is stated); the two reciprocal remarks marked as descriptions of the proof.
- Recognitions, not theorems: the tree as a `WebEnsembles` kept-links web; the subtree-failure product as an equality case of Harris.
- Next step, not proved: lattice thresholds; the giant component; that `2q/(p+q)` is the exact rate (the reader's numbers suggest it is); a sharper lower constant at the threshold than `3/(n+3)` asymptotically.

## conley
- [x] `separating_iff_decided` docstring says "decided as data".

## joint build (all five core modules in one overlay, from the worktree on the TR-30C tip)
- `joint/joint-scratch-build.json`: `unclean: []`, every axiom report empty, 306 theorems: InternalModel 47, ConleyResolution 50, TreeThreshold 78, GridFixedPoint 85, DescriptionComplexity 46. A check module importing all five loads clean.
- Mathlib side, compiled in their lanes: `PerronGap.lean` 45 theorems, `KolmogorovCodes.lean` 28 theorems, standard axioms only.

## At assembly (30 November, after the lanes)

- [x] The path-law fold is done, at row MP's owner's yes: `path_potential` and the path lemmas sit in `CircleAggregation`, and the stock `stair_same_upto` calls it ([fold/](fold/)). The brouwer items above that speak of an `example` or of a fold "owed at landing" are history.
- [x] `GridFixedPoint` imported `Becoming.Hexagrams`, an instance-ring module, which a scratch build does not refuse and the core run does. `nearly_fixed_on_line` now calls the core's `rises_between`; the statement is unchanged; the module was rebuilt clean (73 theorems).
- [x] Four docstring pointers in row MP's modules, and four landed records narrowed, at the same yes.
- [x] The Mathlib-side files are placed with a lib, a manifest entry and a checker each. `Mathlib.Computability` is still not built in the main checkout; [INSTALL.md](INSTALL.md) step 2 says what the batch does about it.
- Kept as it was: `RequisiteVariety.unreturning_needs_unlisted_agent` follows from `listed_world_eventually_periodic` by an `example`, not a fold.
- The independent read of the assembly: see [INSTALL.md](INSTALL.md).
