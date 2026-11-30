# The six pieces row MP left unproved, each in the form in reach (row MP2)

*AI-written, 30 November 2026. [Row MP](../mp-math-logic-gaps-2026-11-30/README.md) ended with a list of six results it had not proved. Ren quoted the list and said "let's dig into them", and then: "Please, let's get those things down. And for what stays unproved, it will be the next step." ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-the-six-left-unproved.md)). This page tells what is now proved for each of the six, and what stays unproved. Each mathematical statement below is a theorem of the named module, with its premises. A sentence that reads a theorem, or credits a result to the literature, is marked as a reading or a citation; the citations were not checked against the texts.*

**The result in one paragraph.** None of the six is in the pinned Mathlib, and none is proved here in its classical generality. Each has a form that the map's own laws reach, and those forms are now proved: five in the axiom-free core (294 theorems in five modules, every axiom report empty), two on the Mathlib side (73 theorems, the three standard axioms). In three of them the form in reach turned out to be an existing law seen from the other side: the internal model is the blanket's own structure (a regulator never reads the world except through what it senses), the fixed point is the circle obstruction's degree argument, and the settling of many kinds is the two-kind forgetting law with one contraction under it.

**How to check.** The modules are in the package folder [`lean/`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/); [payload-scratch-build.json](payload-scratch-build.json) is the joint build of the five new core modules with the stock modules this payload edits and their importers (`unclean` empty, every axiom report empty); [env-audit.log](env-audit.log) is the checker's audit of generated constants on them (only constructor injectivity lemmas on `propext`, as the core allows); [payload-mathlib.txt](payload-mathlib.txt) is the compile of the Mathlib-side files. The core run, the periphery receipts, the render and the gate are the train's ([INSTALL.md](INSTALL.md)).

## What is proved

### 1. The internal model principle: a regulator whose sensed value stays fixed runs by itself

[`Becoming.InternalModel`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/InternalModel.lean), core, 47 theorems. On a blanketed law (`Blanket.Blanketed`: the internal and active parts never read the external part):

- **The frozen map.** Where the sensed value stays at `o` from step one, for whatever reason, the regulator's internal and active parts at step `1 + k` are the `k`-th iterate of one map that reads nothing of the world (`held_runs_frozen`). It holds from step one, not from step zero (`not_frozen_from_zero`).
- **Blindness.** Two such regulators that agree at step one agree for ever, with no premise on their worlds (`held_blind`). A change in the world reaches the regulator no earlier than one step after a sensed value leaves `o`, and it can reach it exactly then (`first_differs_one_after`).
- **The world is read off the regulator.** Where the blanket also detects the world, equal iterates of the frozen regulator carry equal world parts (`world_of_frozen`, one call of row MP's `model_of_held`), so a return of the frozen regulator is a return of the world (`world_returns`). Then a regulator whose parts lie in two lists, holding its sensed value, has only an eventually periodic world, with start and period bounded by the product of the lists' lengths (`listed_world_eventually_periodic`). Row MP's `unreturning_needs_unlisted_agent` follows from it; that is checked by an `example` at the stock statement's type, not by a fold, because the general law stands on definitions above the stock one.
- **The square.** Under detection and holding, the regulator's step, read through the model, is the world's step (`frozen_reading_square`). The reading is carried along the step with neither premise (`frozen_reading_carried`), and for a world that steps by itself by a map `α`, the square reads `e' = α e` (`exosystem_square`, under detection and holding). Where, besides, the regulator's parts are listed and their equality decided, the model is a function built by search, with no choice, and the regulator's law on the states it reaches factors through it into the world's law (`listedModel`, `listed_model_factors`).
- **Wall.** Without holding the sensed value, no unbounded model is needed (`holding_sensed_needed`).

*Reading.* A regulator that holds what it senses receives nothing through its sensors. Where the world changes its law, it has no signal until a sensed value moves. This is a deterministic, possibilistic form of the necessity half of the principle of Francis and Wonham (1976).

### 2. Dominance of the Perron root, and the settling of `n` kinds

[`Representation.PerronGap`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation/PerronGap.lean), Mathlib side, 45 theorems. For a real matrix with a positive eigenvector `v` at `ρ > 0`, dividing by `v` gives a matrix whose rows sum to one. If its entries are all at least `δ`, the spread of any reading shrinks by the factor `1 − nδ` at each step (`spread_step`). That one contraction gives:

- **Settling.** For `δ ≥ 0`, the ratios `(Mᵗ x)ᵢ / (ρᵗ vᵢ)` come within `(1 − nδ)ᵗ` times the starting spread of one common value, which is `(w · x)/(w · v)` for a positive left eigenvector `w` (`settling`, `limit_is_left_ratio`; for a matrix with positive entries in full, `positive_settles`).
- **A gap.** Every complex eigenvalue is `ρ` with its eigenvector a multiple of `v`, or has modulus at most `(1 − nδ)ρ` (`eigen_gap`). Some `δ > 0` exists exactly when every entry of `M` is positive (`exists_gap_iff_pos`). For a nonnegative matrix with a positive power, every eigenvalue other than the rate is strictly smaller in modulus (`primitive_dominance`).
- **Simplicity**, for positive entries: every complex `u` with `(M − ρ)ᵏ u = 0`, for any `k`, is a multiple of `v` (`positive_simple`). That `ρ` is a simple root of the characteristic polynomial is not stated.
- **Walls.** The identity keeps its start and the swap turns for ever (`identity_wall`, `swap_wall`).

*Reading.* A web whose kinds all breed into all kinds forgets its start at the rate `1 − nδ`: the `n`-kind form of the core's two-kind `ShareMixing.uniform_forgetting`. That the two-kind law is a case of this contraction is a recognition, not a stated theorem.

### 3. A critical probability, on the binary tree

[`Becoming.TreeThreshold`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeThreshold.lean), core, 78 theorems. Each link of the full binary tree of depth `n` is kept with natural weight `p` or dropped with weight `q`; every configuration is listed once (`mem_confs`, `distinct_confs`). The share is the weight of the configurations in which a line of kept links joins the root to a leaf, over the whole weight. The failures of the two subtrees multiply (`cut_succ`, through `ConditionalWeights.mass_product`). Then, for every depth:

- `p < q`: the share is at most `(2p/(p+q))ⁿ` (`share_le_first_moment`).
- `q < p`: the share is at least `(p−q)(p+q)/p²`, and is squeezed to that floor (`share_floor`, `floor_limit`).
- `p = q`: the share lies between `3/(n+3)` and `4/(n+4)` (`at_threshold`). Both bounds are of order `1/n`. Kolmogorov's classical estimate for a critical branching process, `4/n` here, is the leading order of the upper bound; it is cited, not proved, and it does not lie between the two bounds.
- For `0 < p + q`, a positive floor holds at every depth exactly when `q < p` (`floor_iff`).

*Reading.* A lineage in which each member has two possible continuers persists with a positive share exactly where its mean number of continuers exceeds one (`persists_iff_mean_above_one`).

### 4. Conley's split at a resolution, with its components told apart

[`Becoming.ConleyResolution`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ConleyResolution.lean), core, 50 theorems. Row MP's `ConleySplit.reach_split` gave a reading that falls exactly on steps that cannot be undone, and said that it separates no components.

- **Separation.** On listed configurations with decided equality and decided steps, the sum of `2ⁱ` over the listed places a configuration reaches never rises along a step, falls exactly where the step cannot be undone, and is equal at two configurations exactly when each reaches the other (`reach_separate`). A separating reading exists exactly where mutual reach has a decision as data (`separating_iff_decided_mutual`).
- **Chains.** For a law, a distance into an ordered scale and a resolution `ε`, a chain steps to anything within `ε` of the law's step. The split with separation holds at every `ε` where the comparison is decided (`chain_separate`); a return at a finer resolution is a return at a coarser one (`chain_returns_mono`); where only equal configurations are within `ε`, the chain readings are the law's own (`exact_law_separate`).
- **Witness.** On the line `a ↦ b ↦ c ↦ c`, `a` returns at `ε = 1` and not at `ε = 0`.

*Reading.* An observer who tells configurations apart only up to `ε` sees a chain that comes back within `ε` exactly as it sees a return. The finite route is that of Kalies, Mischaikow and VanderVorst (2005).

### 5. A nearly fixed point in two dimensions

[`Becoming.GridFixedPoint`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GridFixedPoint.lean), core, 73 theorems. An exact fixed point of every continuous map is not provable without a classical principle, already in one dimension. The constructive content is an approximate one, on a grid:

- A map of the grid square `{0, …, N}²` to itself in which one step along an axis changes each coordinate of the image by at most one has a point that it moves by at most one in each coordinate (`nearly_fixed_point`). One is the least bound for every `N ≥ 1`: such a map with no fixed point exists exactly when `1 ≤ N` (`fixed_free_iff`); at `N = 0` the one point is fixed.
- Under it, a grid form of Poincaré–Miranda: two integer readings with opposite signs on opposite sides and near quadrant labels have a common zero on the left side or a cell that carries all four quadrants (`zero_or_sign_change_cell`), with walls for the nearness premise and for the common-zero case (`near_labels_needed`, `common_zero_needed`).
- **One degree argument, by proof term.** The proof rests on one path-independence law on flat cells, which this payload places in row MP's `CircleAggregation` (`path_potential`: on flat cells, every up-and-right path between two points inside the grid has a sum alike the difference of the potential). Row MP's staircase law, the lemma under the two-party obstruction on the circle, is now a call of it. So the lemma under the obstruction to fair aggregation on a circle and the nearly fixed point on a square rest on one law, by proof term. *Reading, cited from memory and not checked:* classically, Chichilnisky's theorem and Brouwer's are both degree arguments.

### 6. Description complexity, and the limit of a sound certifier

[`Becoming.DescriptionComplexity`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DescriptionComplexity.lean), core, 46 theorems, and [`KolmogorovCodes`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/description-complexity/KolmogorovCodes.lean), Mathlib side, 28 theorems. Row MP cut the Berry and Chaitin limit because its whole content lay in one premise, a universal machine with small overhead. The core now states that premise and proves what follows from it; the Mathlib side meets the premise.

- **In the core,** for a numbered family of fuelled programs with a member that runs every member under a pairing with overhead `o`: what member `e` describes within `k` bits, the universal member describes within `k + o e` (`invariance`); where more fuel never changes an answer, at most `2ᵏ` values are described within `k` bits (`few_described`); and a member `s` that on input `n` outputs only values with no description within `n` bits outputs nothing from `2·o(s) + 1` on (`chaitin_limit`, by Berry's argument). Soundness is needed, and the input must be charged by its size (two walls).
- **On the Mathlib side,** for Mathlib's partial recursive codes: every pairing that is primitive recursive and one to one has a universal member (`exists_universal_of`), in particular the self-delimiting pairing `word'`, whose overhead is `2·size(e) + 1`. The least description length `K` is defined classically; it is invariant up to the overhead (`K_invariant`), and a sound certifier of "`K` above `n`" is silent from `4·size(s) + 3` on (`chaitin_K_word'`).
- The bound is linear in the certifier's bit length. That is the classical order of growth, not the classical shape "own size plus a constant".

*Reading.* A sound checker of "this has no short description" certifies only up to a bound fixed by its own size.

## What stays unproved: the next step

Not claimed on the board. Each lane's report under [`lanes/`](lanes/) has the detail.

- **Internal model.** The sufficiency half; robustness under perturbation of the law; linear systems (Francis and Wonham's own statement); a model as a function for a regulator that is not listed; Conant and Ashby's optimality.
- **Perron.** The irreducible but imprimitive case (the cyclic peripheral spectrum); the exact modulus of the second eigenvalue; simplicity as a root of the characteristic polynomial; the bridges to Mathlib's `Matrix.IsPrimitive` and matrix norm that row MP's `Perron` already owes.
- **Thresholds.** A threshold on a lattice (Kesten's 1/2 on the square lattice); the giant component of a random graph; the exact rate below the threshold; the tree as one of `WebEnsembles`' kept-link webs by proof.
- **Conley.** The passage `ε → 0`; Conley's theorem on a compact metric space; attractor–repeller pairs and the Morse decomposition; whether a `Prop`-level decision of mutual reach suffices for a separating reading.
- **Fixed points.** Dimensions above two; the passage from grids to continuous maps; fixed points over the reals, which need a classical principle; Kakutani's theorem; Nash equilibria beyond two-by-two games; Sperner's lemma on a triangle.
- **Description complexity.** A pairing whose overhead brings the limit to "own size plus a constant"; prefix-free complexity and the halting probability; the incompleteness reading for a formal theory; a universal member built inside the axiom-free core.

## How it was made

Six lanes, one per piece, each against a frozen target ([BRIEF.md](BRIEF.md)): an implementer, an independent statement reader, a push pass on the reader's findings, and a second read. The readers found overclaims in every lane, and each was pushed to its end or cut: a re-packing replaced by a constructed model (lane imp); "of every index" proved where only index two had been (perron); a header that called a definition Conley's theorem (conley); a bound called "the classical form" that is only the classical order of growth (complexity); a sentence placing Kolmogorov's `4/n` between two bounds it exceeds (tree). Then one joint build, a records pass with its own check, the fold into `CircleAggregation` at its owner's yes, and an independent read of the fold, the four docstring pointers and the registration. One fault the scratch builds could not see was found at registration: `GridFixedPoint` imported an instance-ring module for one lemma; it now calls the core's `rises_between`. What is left open in each lane is in [RESIDUAL.md](RESIDUAL.md).
