# Symmetry, scale and storage beside the kernel

*AI-written draft for Ren's read, 29 November 2026. Board row SY. Nothing here is landed. About 17 minutes of reading. One reader on another model read this page against the Lean and made 12 findings (2 wrong, the rest overstatements, unmarked readings and missing weaknesses), all applied; the reader has not read the corrected form. The section on the third part was added later; a second reader on another model read it against the Lean and made 12 findings (3 wrong, the rest overstatements, an unmarked reading and missing weaknesses), all applied; that reader has not read the corrected form either.*

## The short answer

You asked whether the theory misses pieces from group theory, quantum physics and frontier physics, and whether they fit together. It did miss them. The round's Lean adds them beside the kernel without contradiction, and several are tied to it by proof term: the kernel's `Closed`, its dissipative component and the landed Donsker–Varadhan duality each meet the new laws in a theorem. That one pairing between what may move and what is read gives them all is a reading, not shown. The new laws shortened no existing proof in the one test run, so they belong beside the kernel, not inside it. A third part asked what the square of a conserved reading tells, and its three proposed theorems held: for a trace-preserving Kraus channel, a reading is fixed with its square exactly where it commutes with every Kraus operator; for a chain, a reading conserved on average spends its spread by exactly its square gap; and at an idempotent scale (a `k` whose `k`-fold step, taken twice, lands where it lands once), what that step fixes is what returns. They are now in the joined tree.

## What was found

**1. What survives every coarser time step.** Take a determined law `T` and read it every `k` steps. For every `k ≥ 1`, the coarser law erases exactly the pairs of configurations that `T` erases, where "erases" means some number of steps brings them to one configuration (`erased_coarser_iff`). At an idempotent scale, a `k` at which taking the `k`-fold step twice lands where it lands once, a difference survives exactly where some reading conserved at that scale tells it apart (`survives_iff_told_apart`). Such a scale exists wherever a finite list holds every configuration (`idempotent_scale_of_list`). The wall: at the law's own scale this fails. The three-cycle erases no two distinct configurations, yet conserves only constant readings (`cycle3_wall`). Scale here is time only; coarse-graining the configurations is not covered. In [`CoarserSteps.lean`](joined/overlay/Becoming/CoarserSteps.lean.txt).

**2. Conserved on average against conserved along every step.** For a finite Markov chain, a reading and its square both keep their expected value after one step exactly where the reading is constant along every step the chain can take (`conserved_and_square_iff`). The wall is a three-state chain that rests at both ends and leaves the middle for either end with probability one half: the reading `(0, 1/2, 1)` keeps its expected value but changes along a possible step (`harmonic_not_constant_along_steps`). So the square is needed. Reading: this is a discrete-time analogue of what Baez and Fong (2013) call a Noether theorem for Markov processes (cited from memory, not looked up). In [`MarkovConserved.lean`](joined/symmetry-ladder/MarkovConserved.lean.txt).

**3. A quantum channel with a symmetry and nothing conserved.** Amplitude damping on a qubit, with damping `9/25`, is built as a channel of the repository's operator layer. Conjugation by the reflection `Z = diag(1, -1)` commutes with the channel on every matrix; the dual map does not fix `Z`; and the dual map fixes exactly the multiples of the identity (`ampDamp_symmetry_without_conserved`, `ampDamp_adjoint_fixed_iff`). So a symmetry here yields no conserved observable beyond the scalars. This is one witness. In [`GeneratorExchange.lean`](joined/symmetry-ladder/GeneratorExchange.lean.txt).

**4. Potentials and loops, with Specker and CHSH as odd cycles.** Give each step a weight in a group. A potential is a value at each point with the value after a step equal to the value before times the step's weight. A potential fixes the product of every course by its ends, so every closed course has product one (`Potential.course`, `Potential.cycle`). Conversely, where every step has a reverse step with the inverse weight, and a course is chosen from a base to every point, the chosen products are a potential exactly where every course from the base back to it has product one (`potential_iff_loops_trivial`). Over the two-element group, Specker's three boxes and the CHSH game are exactly the potentials of small processes, each context one step, and their no-global statements follow from a closed course of odd product (`Specker3.noGlobal`, `CHSH4.noGlobal`). One line of the Mermin–Peres square is not the potential set of any two-valued weighted process on its cells (`MerminPeres.row_not_edges`). In [`WeightedCourses.lean`](joined/overlay/Becoming/WeightedCourses.lean.txt).

**5. A storage exists exactly where extraction is bounded.** Steps carry a real net supply; a storage is a nonnegative value that, across each step, rises by at most the step's supply. A storage exists exactly where, from each configuration, what courses can extract is bounded above (`storage_exists_iff`). The least storage is then the supremum of that extraction, which Willems calls the available storage (cited from memory, not looked up) (`isLeast_availableStorage`). The wall: on the natural numbers, stepping up by one with supply `-1` has no closed course but the empty one, and no storage (`Ramp.cycle_nonneg`, `Ramp.no_storage`). So "no cycle gains" does not give a storage on this infinite space; the finite case is not stated. In [`StorageExists.lean`](joined/symmetry-ladder/StorageExists.lean.txt).

**6. Relative entropy and the log-moment function as conjugates.** One definition of conjugate is stated over any scale with an order and an addition (`ConjOf`, `ConjOf'`). At truth values, what a family of moves keeps and what a family of readings cannot see (`Kept`, `Unseen`) are exactly the two conjugates (`kept_conj`, `unseen_conj`, `conj_iff_kept`, `conj'_iff_unseen`). Over the reals, on a finite support with a full-support prior and `θ > 0`, the log-moment function `Λ_θ` is the conjugate of relative entropy divided by `θ` (`logMoment_conj`), and relative entropy divided by `θ` is the conjugate of `Λ_θ` on the other side, at every distribution, zeros included (`klCost_conj'`). By uniqueness, every conjugate of either is the other (`conj_eq_logMoment`, `conj'_eq_klCost`). `logMoment_conj` is the landed `donsker_varadhan_isLUB` in conjugate form; the new content on the real side is `klCost_conj'`. In [`ConjugatePairing.lean`](joined/overlay/Becoming/ConjugatePairing.lean.txt) and [`ConjugateDV.lean`](joined/symmetry-ladder/ConjugateDV.lean.txt).

## The ladder

The ladder is an arrangement, not a theorem. These are several families of results, set on one ladder as a reading: a move `t` keeps a reading `o`, which gives what a family of moves keeps (`Kept`) and what a family of readings cannot see (`Unseen`), adjoint by `unseen_iff_kept`; each rung adds a premise. In the Lean, only rung 0, rung 1 (through the kernel's `Closed`) and the `GeneratorPairing` part of rung 3 are stated through the pairing. The rungs do not build on one another.

**Links proved by proof term.**

- `Kept` and `Unseen` are the two conjugates at truth values, and `kept_unseen_kept` is proved by `triconj_le_both`.
- An invariant is a two-level storage: a decided region is closed exactly where its 0/1 cost is a storage with nothing given or taken (`closed_iff_storage_cost`).
- The natural-number storage laws and the kernel's dissipative component are calls of the general storage (`Storage.course`, `dissipative_is_storage` and six more).
- The Mathlib-side real storage is the general one at the landed real scale (`isStorage_iff`, `course_by_weighted`, `cycle_nonneg_by_weighted`).
- Reflections form a `GeneratorPairing` (`reflectionPairing`).
- Relative entropy and the log-moment function are conjugates under `ConjOf` (`logMoment_conj`, `klCost_conj'`).
- Specker's and CHSH's no-global statements follow from the potential law, and an odd labelled cycle has no potential by `Gluing`'s `met_iff_even` (`CycleEdges.even_of_potential`).

The rest stand side by side: the storage, potential, coarsening, Markov, trace and amplitude-damping results are stated on their own.

"Witness" below means one example, not a general law.

| Rung | Premise added | Proved | Wall |
|---|---|---|---|
| 0 | values in a scale with an order and an addition | `Kept` and `Unseen` are the conjugates at truth values; closing three times is closing once (`kept_unseen_kept`). Over the reals, relative entropy and `Λ_θ` are conjugates (`logMoment_conj`, `klCost_conj'`) | Not a theorem: no law says a conjugate exists; each instance supplies it |
| 1 | none (any relation) | An invariant law entails a target exactly where it lies in the target's greatest closed region (`entails_iff_within_kernel`) | A point one step from a failure is outside it (`outside_kernel_of_step`) |
| 2 | the closure returns; a family of maps | Invariants closed under negation (`closed_not_of_closure_symm`). A commuting family with a reading complete on its orbits gives consistent fibres (`fibreConsistent_of_symmetry`) | Witnesses: `OneWay.breaks`; consistent fibres with no symmetry (`Merge3.lumped_without_symmetry`) |
| 3 | moves and readings of one kind, keeping mutual | Unseen three times is unseen once (`unseen_thrice`); reflections as a `GeneratorPairing` (`reflectionPairing`). Set beside it, without that premise: a commuting unitary keeps every expectation (`trace_conj_eq_of_commute`); a finite chain's reading and its square conserved on average exactly where constant along steps (`conserved_and_square_iff`) | Witnesses: `Merge3.conserved_without_symmetry`, `Cycle3.symmetry_without_conserved`, amplitude damping (`ampDamp_symmetry_without_conserved`), the three-state chain (`harmonic_not_constant_along_steps`) |
| 4 | steps carry weights, in an ordered scale or a group | Storage bounds every course (`Storage.course`); conserving both ways fixes the net by the ends (`Conserving.same_net`); a group potential exactly where loops at the base are trivial (`potential_iff_loops_trivial`); over the reals, a storage exactly where extraction is bounded (`storage_exists_iff`) | One gaining cycle refutes every storage (`no_storage_of_gaining_cycle`); odd cycles (Specker, CHSH); `Ramp.no_storage`; `MerminPeres.row_not_edges` |
| 5 | a map between processes, or coarser time steps | A storage pulls back along a map that carries steps to steps (`Storage.pullback`). Every coarser step erases the same pairs (`erased_coarser_iff`); at an idempotent scale what survives is what a conserved reading tells apart (`survives_iff_told_apart`) | `cycle3_wall`; `cycle3_strict` (conserved readings can grow strictly at a coarser step) |

Each wall is a proved witness, except at rung 0, where the limit is that no existence law is stated.

### Rung 0. The pairing and its conjugates

`ConjugatePairing` asks of a scale only reflexivity, transitivity and that addition respects the order. A cost `g` is a conjugate of `f` where `f` and `g` fit the pairing and `g` is least among those that do. From that alone: the conjugate is antitone, unique up to the order both ways (`conj_unique`), the conjugate of the conjugate is below the start (`biconj_le`), and three conjugations are one (`triconj`, `triconj_le_both`). `kept_unseen_kept` is now proved by `triconj_le_both`; its direct proof is gone. On the real side, `logMoment_conj` uses the landed `dvObjective_le_riskSensitiveValue` and `dvObjective_tiltedLaw`. Where a distribution has zeros, the bound is not reached by one loss; `klCost_conj'` approaches it by probe losses (`probeLoss`, `logMoment_probeLoss_le`).

*Reading.* This draft's `Kept`/`Unseen` (defined in `Becoming.SymmetryLadder`, not in `Kernel/*`) and Core Kernel II's Donsker–Varadhan pair are one notion in two instances. The general law supplies uniqueness of the conjugate in both instances, and `triconj` in the propositional one. That is a real join, and a thin one.

### Rung 1. Any relation

`entails_iff_within_kernel` says, for a predicate closed under `R`, that it entails a target exactly where it lies inside the target's greatest closed region. Its proof calls the kernel's `postFixed_guardBoxOp_iff`, and `not_entails_of_kernel` re-derives the one-line `Closed.not_entails` from it. What is new is the sentence, not a mechanism.

### Rung 2. A closure that returns

The converse of `closed_not_of_closure_symm` is proved for the closure and up to a double negation (`closure_symm_unrefuted`). With inverses, reach in a family of maps returns (`MapFamily.reaches_symm`); in one family without, it does not (`Merging.not_symm`). Inverses are sufficient, not shown necessary. The consistent fibres of `fibreConsistent_of_symmetry` need a reading equal on two configurations exactly where one reaches the other; with a section supplied they give a reduced law (`reduced_law_of_symmetry`). No group is built as an object.

### Rung 3. Moves and readings of one kind

`GeneratorPairing` names the premise: each reading generates a move, and keeping is mutual. `GeneratorPairing.noether` restates that premise as an exchange and has no content beyond it. As in the first draft's `commutingMaps`, the exchange is a theorem in `reflectionPairing`: for self-adjoint unitary matrices, `A * B * A = B` exactly where `B * A * B = A` (`reflections_keep_mutually`). For involutions `A * B * A = B` is the same as `A * B = B * A`, so this instance is commutation again.

Beside it, not stated through the pairing: a matrix with `Uᴴ * U = 1` commuting with an observable `A` leaves `trace (ρ * A)` unchanged for every `ρ` (`trace_conj_eq_of_commute`), and for a unitary, commuting with `A` is the same as `Uᴴ * A * U = A` (`heisenberg_fixed_iff_commute`). The content of this rung is amplitude damping (finding 3) and the finite-chain theorem with its wall (finding 2).

*Reading.* A symmetry gives a conserved quantity only under a premise that pairs readings with moves. Open and dissipative systems, the theory's subject, need not meet it, and amplitude damping is a witness that they can fail it.

### Rung 4. Steps with weights

The storage laws hold over any `OrderedScale`, with associativity and commutativity of addition, right cancellation and antisymmetry stated as premises where a proof needs them. The natural-number forms in `SymmetryLadder` are one-line calls of these at `natOrderedScale`. `RealStorage.lean` shows the Mathlib-side storage is the core one at the landed real scale with nothing given, plus nonnegativity, and proves its course bound and nonnegative cycles by calling the core theorems. With weights in a group (`WeightGroup`, its laws as fields, no Mathlib), the potential laws of finding 4 hold, and `CycleEdges.even_of_potential` gives the other direction for labelled cycles.

*Reading.* The cycle bound is the common form behind perpetual motion, arbitrage and a preference cycle; a group potential with trivial loops is the discrete shape of a field with no holonomy. No theorem says a physical system meets these premises.

### Rung 5. A map, and coarser time steps

`Storage.pullback`: a storage on a coarser process is a storage on the finer one, for the coarser weights read through the map. It is one composition. `CoarserSteps` adds what a determined law loses and keeps as it is read at coarser time steps (finding 1); the two parts use no common premise. Conserved readings only grow with `k` (`conserved_coarser`), and strictly in one witness (`cycle3_strict`). The symmetric two-state chain is one worked example of a flow on a parameter: reading every second step squares its second eigenvalue (`coarsen_P`), its fixed points are `0` and `1` (`coarsen_fixed_iff`), and the two starting states differ by `|λ|^(2^n)` after `n` coarsenings (`tv_coarsen_iter`), which tends to zero exactly where `|λ| < 1` (`tv_tendsto_zero_iff`). It is not the general law. In [`TwoStateFlow.lean`](joined/symmetry-ladder/TwoStateFlow.lean.txt).

## The five tests

**Stage 1. Kernel laws that shorten existing proofs: failed as set.** In the one test run, the orbit law proves two statements of `Commuting.lean` again (`pairs_lumped_by_symmetry`, `pairs_goAlike_by_symmetry`), under exactly their premises, at about three times the length (about 40 lines with helpers against about 13), and did not reach two others (`Commutes.keeps_fixed`, and `Relabel.Equivariant.tied` in `Selection.lean`). `entails_iff_within_kernel` was not put to this test. So the rung-2 orbit law and `entails_iff_within_kernel` are tellings. They belong in a record or a leaf module, not in `Kernel/*`.

**Stage 2. Weights in any ordered scale and in a group: passed.** The storage laws hold over `OrderedScale` under stated laws, with the natural-number forms as calls. A group potential exists exactly where loops at the base are trivial, given a reverse step of inverse weight for every step and a chosen course to every point. Specker and CHSH are derived as cycles of odd product. One line of the Mermin–Peres square is not the potential set of any two-valued weighted process on its cells. On the Mathlib side a storage exists exactly where extraction is bounded, with its wall, and the real storage is linked to the core one by proof term. As placed, this is a module beside the kernel (`Becoming.WeightedCourses`), not in `Kernel/*`.

**Stage 3. The exchange with content: narrowed.** For self-adjoint unitaries keeping is commuting, so the proved exchange is commutation restated, and `commutingMaps` already had a proved exchange. The content of stage 3 is the channel with a reflection symmetry that conserves only scalars, and the finite-chain theorem with its three-state wall. Both are in discrete time; continuous time was not attempted.

**Stage 4. Which differences survive every coarser time step: passed for determined laws.** The pairs a law erases are the same at every coarser step; at an idempotent scale a pair survives exactly where a reading conserved at that scale tells it apart; such a scale exists where a list holds every configuration. Laws with choice or probability, and coarse-graining of configurations, are not covered. The two-state chain is one worked example of the flow on a parameter, not the general law.

**Stage 5. One pairing over the reals: passed in a narrower form than promised.** The test was that `dv_gap_eq_kl` follows from a general lemma about `Kept` and `Unseen`. It does not: the exact identity is where the premises come from. What holds is finding 6: under one definition of conjugate, `Kept`/`Unseen` and the Donsker–Varadhan pair are both conjugate pairs, and the general law doing work in both is uniqueness of the conjugate. So the general pairing earns a small module, `ConjugatePairing`, not a claim that the two cores share one root in any stronger sense.

## The third part: what the square of a conserved reading tells

You asked whether the understanding could be pushed further. Three theorems were proposed, each with a way to fail, and all three held. On the chain side one sum of squares now carries both the second part's theorem and lane G: the expected squared change of a reading over one step, which is what the square of a reading conserved on average gains. In the joined tree lane G uses `MarkovConserved`'s own `avg` and `Stochastic`, its square gap is by definition the sum in `MarkovConserved`'s `spread_eq_zero` (`gap_zero_by_markov`), and the second part's statement is proved again through it: for a reading conserved on average, its square is conserved exactly where the gap is zero at every state (`square_fixed_iff_gap_zero`, from `avg_sq_of_conserved`); with nonnegative entries the gap is zero exactly where the reading is constant along steps (`gap_zero_iff_const_along`); together they give `conserved_and_square_iff`'s statement (`conserved_and_square_iff_by_gap`). The original keeps its direct proof. *Reading.* The same sum seems to be behind F as well; no theorem yet shows that F's commutator sum at the classical channel is G's gap.

**F. For a trace-preserving Kraus channel, commuting with every Kraus operator is what a reading fixed with its square means.** For a trace-preserving Kraus channel and every matrix `A`, with no invariant state assumed, the dual map fixes both `A` and `AᴴA` exactly where `A` commutes with every Kraus operator (`fixed_and_square_iff_commute`). Commuting, or commuting up to phases of modulus one, gives covariance (`covariant_of_commute`, `covariant_of_phase`). Walls: amplitude damping is covariant under `Z`, and `Z` does not commute with one of its Kraus operators (`ampDamp_covariant_not_commuting`); a three-state channel fixes `diag(0, 1/2, 1)` and not its square (`wall_fixed_not_square`). So commuting gives both covariance and conservation on average, neither of those gives commuting, and covariance does not give conservation (amplitude damping). Whether conservation on average gives covariance is not stated. The second part's finite-chain statement is proved again, as the commutative case, by a proof term that calls the quantum law (`conserved_and_square_iff_by_kraus`); the original keeps its direct proof. This is close to Choi's multiplicative domain (cited from memory, not looked up). Not proved: anything in continuous time. In [`KrausConserved.lean`](joined/symmetry-ladder/KrausConserved.lean.txt).

**G. A reading conserved on average spends its spread by exactly its square gap.** For every matrix whose rows sum to one, every reading `f` conserved on average and any constants `m`, `M`, the spread `V = (M - f)(f - m)` falls in expectation over one step by exactly the square gap `∑ⱼ P i j (f j - f i)²` (`avg_spread`). The gaps over `n` steps add up to what the spread has fallen (`telescope`), and with nonnegative entries and `m ≤ f ≤ M` to at most `V` (`telescope_le`). For a finite transition matrix (nonnegative entries, rows summing to one) in which every state reaches an absorbing state by positive-probability steps, a reading conserved on average is fixed by its values at the absorbing states (`eq_zero_of_absorbing`, `eq_of_agree_absorbing`). Wall: the two-state swap has no absorbing state, so the constant `1` is conserved, vanishes at every absorbing state and is not zero (`swap_wall`). Not proved: that `V` equals the total of all future gaps, which needs a limit; closed classes of more than one state. In [`OpennessStorage.lean`](joined/symmetry-ladder/OpennessStorage.lean.txt).

**H. At an idempotent scale, what that step fixes is what returns, and there the law can be undone.** At an idempotent scale `k` of a determined law `T` (a `k ≥ 1` whose `k`-fold step, taken twice, lands where it lands once), the core is what `k` steps fix. A configuration is in the core exactly where it returns in `Recurrence`'s own sense (`inCore_iff_returns`); so the core does not depend on which idempotent scale is chosen, which follows and is not stated as its own theorem. On the core nothing merges, by calls of `Recurrence`'s laws (`core_erased_eq`, which needs only `k ≥ 1` with the core read at `k`). The powers of `T` on the core are an invertible `MapFamily`, so reach among core configurations returns (`coreFamily_invertible`, `core_reach_returns`). Where a list holds every configuration, every configuration reaches a returning one (`reaches_returning_of_list`); a configuration none of whose iterates returns has an orbit no list holds (`orbit_unlisted_of_never_returns`). No choice or double negation is used. Wall: under the merge, `b` is outside the core and does not return (`merge3_b_not_returns`). Not proved: any group object; "a cyclic group" is a reading. In [`RecurrentCore.lean`](joined/overlay/Becoming/RecurrentCore.lean.txt).

*Reading.* In a closed finite system, what the step at an idempotent scale keeps is what returns, and what returns is where the law erases nothing (no two returning configurations are erased together), and there the law is invertible: that is where symmetric laws of the kind physics states can hold. Persistence that never returns needs a space no list holds, and there the theory's own subject, becoming without return, begins. For a chain, the readings conserved on average are fixed at the absorbing states, so they say which lock a run ends in, and the square gap is the rate at which that openness is spent.

**Still open.**

- A quantum counterpart of the core: the part of a channel on which it acts invertibly.
- The limit that would make the spread the total of future gaps.
- Closed classes of more than one state.
- A group object.
- What replaces the returning core in an open system.
- That F's commutator sum at the classical channel is G's gap.
- Whether conservation on average gives covariance: no channel is given that fixes `A` and is not covariant under `X ↦ A X Aᴴ`, and no law that it is.
- That a run is absorbed (with probability one) is not stated; the lock reading rests on it.

## Where the three subjects sit

*All of this section is a reading.*

- **Group theory** enters at rung 2, as families of maps with inverses and their orbits, and at rung 4, as weights in a group with loops and potentials. The kernel had no groups because its relations were never assumed to return. Nothing in the kernel had to change.
- **Quantum physics** enters at rung 3, where moves and readings are of one kind, and at rung 4, where Specker's and CHSH's contextuality appears as loops of odd product. The operator layer's double commutant, conditional expectations and Petz recovery were not touched this round.
- **Frontier physics** divides. Coarser time steps enter at rung 5, with the survival law for determined laws and one worked flow. Time's arrow is the distance between rung 1 and rung 2. Continuum fields, relativity beyond causal sets, and criticality need infinite limits that the finitary core does not state, and stay outside.

## What is weak

- **The ladder is an arrangement.** Only the links listed under "The ladder" are proved; the rungs do not build on one another.
- **Stage 1 failed.** In the one test run the orbit law shortened nothing, so its place in the kernel is withdrawn.
- **The general pairing does shallow work.** Uniqueness of the conjugate in both instances, and `triconj` in the propositional one, are the whole of its contribution.
- **Half of the real conjugate pair is landed work restated.** `logMoment_conj` is `donsker_varadhan_isLUB` in conjugate form; only `klCost_conj'` and the two uniqueness corollaries are new.
- **The reflection pairing is commutation again.** `GeneratorPairing.noether` is still its own premise, and `commutingMaps` already had a proved exchange.
- **The symmetry in `Cycle3` is the law itself**, which every law has. Amplitude damping is the only witness with a symmetry other than the dynamics.
- **Witnesses are single.** Amplitude damping is checked at one damping value. The two-state flow is one chain.
- **Scale is time only.** Coarser steps are `k` steps of one determined law read as one; coarse-graining the configurations is not covered. A finite list of configurations supplies an idempotent scale (`idempotent_scale_of_list`); it is sufficient, not necessary, and no other source of one is given.
- **The Ramp wall is thin.** The ramp has no closed course but the empty one, so "no cycle gains" holds trivially there; whether it gives a storage on a finite space is not stated.
- **The Markov theorem is one-step and discrete.** It has no commutation form, so its tie to Baez and Fong is a reading.
- **The existence of a storage is proved on the Mathlib side only.** Only the course bound and the cycle bound are linked to the core; nonnegativity stays a separate condition.
- **The Mermin–Peres result is about one line.** `row_not_edges` says nothing about the whole square, and no theorem says which of the potential law and `Gluing`'s parity law contains the other.
- **The mapping to physics is a reading.** No theorem says a physical system meets a rung's premise.
- **The third part's corrected telling is unread.** One reader read it against the Lean before these corrections; none has read it since.
- **The third part stops short in three places.** Lane F has no quantum counterpart of the core. Lane G stops before the limit and covers absorbing states only, not closed classes of more than one state. Lane H states `MapFamily` and `Invertible` only, so the group is a reading; it assumes an idempotent scale, which a finite list of configurations supplies (`idempotent_scale_of_list`); no other source of one is given.
- **`avg_spread` is algebra.** It is the one-step identity `P f² = f² + gap` (`avg_sq_of_conserved`) with the constants `m`, `M` added; the constants do no work, and `V` is nonnegative only under `m ≤ f ≤ M`, which only `telescope_le` assumes.
- **`coreFamily_invertible` is periodicity restated.** It is the core's `k`-periodicity written as a `MapFamily`, and `core_reach_returns` follows from the same period. The content of lane H is `inCore_iff_returns`, with the existence of an idempotent scale on listed spaces.
- **The sum of squares is one definition, not yet one lemma.** Lane G first restated `MarkovConserved`'s `avg`, `Stochastic` and three-state chain; in the joined tree it imports them, and the second part's statement is proved again through G's gap. But `MarkovConserved` was not edited, so the expansion of the sum is still proved twice (inside `spread_eq_zero` and as G's `gap_eq`), and the F side is not joined to it.

## What waits

Nothing is landed. The sources are to go to a payload branch, unregistered. Registration, the core run and the records wait until the kernel work of board rows RA and KJ is in, and are told to the coordinator first. By the stage 1 result, `fibreConsistent_of_symmetry` and `entails_iff_within_kernel` are to stay in a record or leaf module and not move into `Kernel/*`. `SymmetryLadder.Course` is now a definition equal to `WeightedCourses.Course` rather than its own inductive, by choice; nothing in the joined tree used the old constructors. The copied core oleans used for the Mathlib-side runs are tied to one build directory and must be refreshed if the core changes. The third part's three files are now in the `joined/` tree (the lane folders are untouched); its corrected telling waits for a reader before it goes to the payload branch. `KrausConserved` imports `GeneratorExchange` and `MarkovConserved`, `OpennessStorage` now imports `MarkovConserved`, and `RecurrentCore` sits beside the four core modules in `joined/overlay`.

## How it was checked

Core, four modules:

```bash
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined/overlay Becoming.ConjugatePairing Becoming.WeightedCourses Becoming.SymmetryLadder Becoming.CoarserSteps
```

It reports `unclean: []`, no warning or error, and `with_axioms: {}` for every module: `ConjugatePairing` 11 theorems (16 declarations), `WeightedCourses` 44 (62), `SymmetryLadder` 43 (64), `CoarserSteps` 22 (26). All 39 theorem statements of the first draft are unchanged; eight of them are now calls of `WeightedCourses`.

Mathlib side, seven files:

```bash
/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined/run-mathlib.sh GeneratorExchange StorageExists ReflectionPairing RealStorage ConjugateDV MarkovConserved TwoStateFlow
```

Each exited 0 with an empty log: `ConjugateDV` 7 theorems, `GeneratorExchange` 14, `MarkovConserved` 4, `StorageExists` 12, `TwoStateFlow` 14, `ReflectionPairing` 1 and one definition, `RealStorage` 7. The axiom report (`joined/axioms/AxiomReport.log`) shows only `propext`, `Classical.choice` and `Quot.sound` for the linking theorems, and no axioms for `kept_unseen_kept` and `Conserving.same_net`. It covers the new links and those two, not every Mathlib-side theorem. Nine Lean runs in all. No core run, render or gate was run.

Third part, in the joined tree. Core, five modules:

```bash
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined/overlay Becoming.ConjugatePairing Becoming.WeightedCourses Becoming.SymmetryLadder Becoming.CoarserSteps Becoming.RecurrentCore
```

It reports `unclean: []` and `with_axioms: {}` for all five, with the four counts above and `RecurrentCore` 22 theorems (26 declarations) (`joined/core-build-2.log`). The build reported every module reused (`ran: []`); each of the five files is identical to one built before, `RecurrentCore` in lane H's overlay.

Mathlib side, two files, then the axioms of `KrausConserved`:

```bash
/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined/run-mathlib.sh KrausConserved OpennessStorage
```

Both exited 0 with no warning or error. `KrausConserved` 22 theorems; `OpennessStorage` 23 theorems (lane G's 20, less its copy of `gambler_stochastic`, plus the four of the join). `OpennessStorage` prints only `propext`, `Classical.choice` and `Quot.sound` for its eight main theorems and the three join theorems; `joined/axioms/KrausAxioms.lean`, run the same way with `joined/oleanpath` first in `LEAN_PATH`, prints the same three for `KrausConserved`'s eight main theorems. Four Lean runs in all. One reader on another model read the third part against the Lean and made 12 findings (3 wrong, the rest overstatements, an unmarked reading and missing weaknesses), all applied; the reader has not read the corrected form.

## What the first reader corrected

One reader on another model read the first form of this page. Its corrections stand and are not to be undone: the converse on rung 2 is about the closure and up to a double negation; the reduced law's premises are all stated; inverses are sufficient for reach to return, not shown necessary; the exchange in `GeneratorPairing` is a premise, not a law; the claim about pushing a storage forward is withdrawn; readings are marked as readings.
