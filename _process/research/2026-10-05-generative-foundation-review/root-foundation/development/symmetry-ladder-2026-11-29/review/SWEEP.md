# Lane S (sweeper): existing equivalents, and claimed calls checked by script

Row SY, fifth part, 29 November 2026. Read only: no Lean, build or test was run; no repository
file was changed. `L` = `experiments/integrated-correction/general-framework/generative-basis/lean`.
`J` = branch `claude/joint-kj-ra-20261129` (read with `git show`/`git grep`, not checked out).

## What was read (the limit of every "not found" below)

- **Live modules.** The 1,462 tracked `.lean` files under `L`, excluding `history/`, `runs/`,
  `legacy-replays/` (list from `git ls-files`). On them: `grep` of declaration lines (`def`,
  `structure`, `abbrev`, `inductive`, `theorem`, `lemma`) for the name stems of each notion and
  for a few definitional shapes (for example `∀ s, read (f s) = read s`, `∃ n, orbit … = orbit …`,
  maps carrying `P.step` to `Q.step`). Opened and read in the parts named: `Kernel/Modal.lean`
  (declaration list), `Kernel/DissipativeOpen.lean` (sections 1–2), `Kernel/Enriched.lean`
  (chain stabilization), `Kernel/FiniteCounting.lean` (declaration list, modular lemmas),
  `CoreHelpers.lean` (modular lemmas), `Recurrence.lean` (declaration list; `merged_stays` to
  `Lossless.returns`), `Attraction.lean` (header, declaration list, `enters_returning`, `Meet`,
  `basin_one_cycle`, `returning_absorbing`), `Commuting.lean` (declaration list,
  `pairs_lumped`), `Laws.lean` (`Commuting`, `FibreConsistent`), `Readout.lean` (header and
  laws), `Frame.lean` (closure section), `FlowCenters.lean` (header), `Gluing.lean` (declaration
  list; `ParitySystem`, `noGlobal_iff`, `glues_iff`; `Square`, `Cycle`), `Stock.lean`
  (`Balanced`, `trace_balance`, `FallsBy`, `trace_falls`), `Prelude.lean` (`le_over_stretch`),
  `Drift.lean` (header, harmonic potential), `GenerativeCore.lean` (`trace_map`, `projection_exact_iff`),
  `deeper/OperationRoles.lean` (whole first half), `operational-space/WillemsDissipative.lean`
  (section 1), `finite-prob-krylov/FiniteProbKrylov.lean` (`stepOp` to `FiberLumpable`),
  `observational-fidelity/ObservationalFidelity.lean` (declaration list),
  `quantum-operator-layer/*` (declaration lists; `QuantumCommutativeBridge.kernelToKraus`),
  `constructive-synthesis/VilleSupermartingale.lean` (`IsNonnegSupermartingale`),
  `operational-space/Models/ClassicalL2.lean` and `open-ontology/OperatorTower.lean`
  (declaration lists). `Selection`, `Sampling`, `Tower`, `Flow`: definition lists only.
- **Joint branch.** The 53 `.lean` files that differ from its merge base with `main`; `git grep`
  of their declarations for the notion stems; read: `Kernel/DissipativeOpen.lean` (sections 1–2),
  `Kernel/Modal.lean` (the added part), `Stock.lean` (`trace_balance`),
  `StochasticDissipativity.lean` (header, section 1–2), `WillemsDissipative.lean` and
  `DPIAsDissipation.lean` (declaration lists), `LoopReturn.lean` (`cycle`). Files of `J` equal to
  `main` were covered by the live sweep.
- **Not swept, noted where it bears:** the pinned Mathlib under `L/.lake/packages/mathlib`
  (outside the brief; looked up only for polars and centralizers, because they settle a
  Mathlib-side question).

A "not found" means: not found in the above, by those name stems and shapes. A definition under
another name and shape could have been missed.

## Job 1. Existing equivalents

### Summary table

Verdicts: **same** (the same definition or theorem, up to names); **general** (the existing one
is more general, ours a case); **case** (ours is more general, the existing one a case of ours);
**near** (same idea, different carrier or premise; a recognition, not a merge); **none** (not
found in what was read).

| Notion (ours) | Verdict | Existing (path, name) | Direction |
|---|---|---|---|
| `Kept`, `Unseen` (`SymmetryLadder`) | none in `L`, `J`; **same** in Mathlib | Mathlib `Order/Concept.lean`: `upperPolar`, `lowerPolar`, `gc_upperPolar_lowerPolar`, `upperPolar_lowerPolar_upperPolar`, `upperPolar_anti` | core cannot import it; Mathlib-side tellings should cite it (`kept_unseen_kept` is `upperPolar_lowerPolar_upperPolar`) |
| `Fits`, `ConjOf`, `ConjOf'` (`ConjugatePairing`) | none | — (`DonskerVaradhan.donsker_varadhan_isLUB` is an instance, already used) | — |
| `Scale` (`ConjugatePairing`) | near | `Kernel.DissipativeOpen.OrderedScale` (has `zero` and unit laws besides) | derive: every `OrderedScale` gives a `Scale` by forgetting; a one-line map would let `RealStorage`/`ConjugateDV` share one real scale |
| `Storage`, `Course` (`WeightedCourses`) | case / near | `Kernel.DissipativeOpen.DiscreteDissipative.dissipative` (field); on `J`: `DiscreteDissipative.trace_paired_le` with `OrderedScale.sum` over a `Trace`; `Stock.FallsBy`/`trace_falls` (main); `Prelude.le_over_stretch`, `nat_stretch_balance`; `WillemsDissipative.RelDissipative.run_dissipation_telescope` (real, runs) | ours is the general relational form (weights depend on state and action). `J`'s `trace_paired_le` is the same law over a `Trace` with weights by action only; it is a case of `Storage.course` and should be derived from it or the two merged (see note 3) |
| `AddLaws` (`WeightedCourses`) | same (as a property) | `J`: `Kernel.DissipativeOpen.Interchange` | merge: for an `OrderedScale` the two are equivalent (note 3); take `Interchange` once `J` lands |
| `Conserving` | same / case | `Stock.Balanced` (main) is `SymmetryLadder.Conserving` with weights by action only; `Stock.trace_balance` is `Conserving.course`; on `J`, `natEqScale` makes an exact balance a `Storage` over the scale with equality as order | derive `Stock.trace_balance` from `Conserving.course`, or (on `J`) `Conserving M` from `Storage` at the equality scale |
| `WeightGroup` | none | (no group structure in the core; Mathlib `Group` on the Mathlib side) | — |
| `Potential` (two-valued) | general exists | `Gluing.ParitySystem` (`support`, `noGlobal_iff`, `glues_iff`); `Gluing.Cycle.system` is its two-claim case | a parity potential of a process is a global assignment of the parity system with one two-claim constraint per step; ours (group-valued) is general in the group, `ParitySystem` general in constraint size (note 4) |
| `MapFamily`, `Reaches`, `Invertible` | none | `Frame.Reach` (process paths), `Commuting.Symmetric.reach` are different (paths, not maps) | — |
| `CommutesWith` | case of existing per map | `Commuting.Commutes` (it is `∀ g ∈ G, Law.Commutes T g`) | none needed |
| `Conserved` (`SymmetryLadder`) | **same** | `deeper/OperationRoles.lean`: `Invariant f read := ∀ s, read (f s) = read s` | `OperationRoles` is in no `lean_lib` root and is not imported (its header points to `Readout` as the spine form); so recognition only; do not import it |
| `Erased` (`CoarserSteps`) | near | `Attraction.Meet next x y := ∃ n m, orbit next x n = orbit next y m` (equivalence, `Meet.trans`) | ours is the synchronous case (`n = m`). Erased implies Meet; the converse fails (two points of one cycle meet and are not erased). Not mergeable; cite as neighbour |
| `coarser` | none as a definition | `Law.orbit` (ours is `fun x => orbit T x k`) | — |
| `IdempotentScale`, idempotent section | **same** at a map | `OperationRoles.Idempotent`, `invariant_iff_fibre_constant`, `merged_iff_all_invariant_readings`, `attained_iff_fixed` | `survives_iff_told_apart`, `erased_iff_idem`, `idem_conserved_self` are these at `f := coarser T k` plus `erased_coarser_iff`; recognition (not in a library root) |
| the core (`InCore`, `Core`) | same / near | `OperationRoles.Fixed f` (`= Core T k` at `f := coarser T k`); `Attraction.returning_absorbing` (= `inCore_step` read through `inCore_iff_returns`); `FlowCenters.Returning rel := {c // ReturnsAlong rel c}` | `inCore_iff_returns` is the join; `inCore_step` could be `returning_absorbing` by that join |
| `reaches_returning_of_list`, `unlisted_of_never_returns` | general exists (for the second) | `Attraction.enters_returning` (per configuration), `enters_returning_within` (with bound), `Recurrence.Lossless.unlisted` | `unlisted_of_never_returns` is one line from `enters_returning` (note 5); the uniform `k` of `reaches_returning_of_list` is new |
| `Reduces` (`ReturnInReadings`) | same | `Laws.Commuting` (already used, `reduces_iff_commuting`); `Readout.foldl_semiconj` premise | — |
| `Stochastic`, `avg` (`MarkovConserved`) | same / near | `FiniteProbKrylov.stepOp M v s = ∑ s', M s s' * v s'` (same formula as `avg`); `ObservationalFidelity.FinKernel` (row-stochastic kernel) | `avg` = `stepOp`; both Mathlib-side; merge if the files land together |
| `classicalChannel`, `classicalKraus` (`KrausConserved`) | **same** | `QuantumCommutativeBridge.kernelToKraus` (Kraus `√K(u)(v) · E_{v,u}`, index `U × V`) | derive ours from `kernelToKraus` at the `FinKernel` of `P`, or state the bridge; at present two constructions of one channel |
| `gap` (classical, `OpennessStorage`) | none as a definition | `Drift`/`Typicality.spread` (counting form of a sampling variance, specific chain) | near only |
| `spread` | none | — | — |
| `Absorbing` (`P a a = 1`) | name clash, different notion | `Attraction.Absorbing next R` (a region never left) | rename one before landing beside `Attraction` |
| `Reach` (`OpennessStorage`) | near | `Frame.Reach P s t := ∃ as, Trace P s as t` at the process with steps `0 < P i j` | could be stated as that; not needed |
| absorption limits, `conserved_eq_sum` | near | `Drift.potential_harmonic`, `fixation` (a birth–death chain, counting weights) | recognition: Drift's potential is the absorption function of one chain |
| `tendsto_of_super` (`P g ≤ g`) | near | `VilleSupermartingale.IsNonnegSupermartingale` (on the observation tree); `J`: `ExpectedDissipative` | `avg_spread` (`P V = V - gap`) is `J`'s `ExpectedDissipative` with draw `0` and supply `gap`, as an equality (note 6) |
| `zeroGap` (`SchwarzGap`) | none | `SubalgebraBoundary` (commutants and conditional expectations of block algebras; `condExpChannel_idempotent`, `condExpChannel_adjoint_eq_self`) | a test, not a merge: for `condExpChannel` the zero-gap algebra should be the block algebra; not stated anywhere |
| the dual map, `adjointLin` | same (map), none (linear map) | `KrausChannel.adjoint` (used); `FiniteProbKrylov.stepLinearMap` is the classical pattern | — |
| zero-gap iterates stabilize | near | `Kernel.Enriched.antitone_chain_stabilizes`, `FiniteProbKrylov.krylovSub_stabilizes_*` | ours uses `Nat.find` and gives no bound (note 7) |
| `FibreConsistent` uses, `TwoStateFlow` coarsening | near | `FiniteProbKrylov.FiberLumpable`, `ObservationalFidelity.fiberLumpable_iff_exists_zero_rowDefect`, `OpenOntology.ScaleCondensation.contextEq_core_is_coarsest_lumpable_class` | bear on known items 11–12 (below) |
| `Commutant`, `triple_commutant` | none in `L`; **same** in Mathlib | Mathlib `Set.centralizer_centralizer_centralizer` (`Algebra/Group/Center.lean`, for any `[Mul M]`, no associativity) | same generality as ours; cite on the Mathlib side |
| `GeneratorPairing` | none | — | — |
| `Storage.pullback` | near | `GenerativeCore.trace_map` and the `hpreserve` premise (maps carrying steps to steps) | the premise is the same shape; nothing to merge |

### Notes

1. **`Conserved` and the idempotent section already exist, off the build.**
   `deeper/OperationRoles.lean` has `def Invariant (f : S → S) (read : S → V) : Prop := ∀ s, read (f s) = read s`
   (our `Conserved` letter for letter), `def Idempotent (f : S → S) : Prop := ∀ s, f (f s) = f s`,
   `def Fixed (f : S → S) := {s : S // f s = s}`, and
   `theorem merged_iff_all_invariant_readings (f) (stable : Idempotent f) (s t) : MergedBy f s t ↔ ∀ read : S → S, Invariant f read → read s = read t`.
   At `f := coarser T k` this is `survives_iff_told_apart` once `erased_iff_idem` is applied, and
   `Fixed (coarser T k)` is `Core T k`. `OperationRoles` is not a root of any `lean_lib` in
   `L/lakefile.toml` and no live file imports it; its header says the spine laws in
   `Becoming.Readout` are more general. So: a recognition to state on the page (the idempotent
   part of `CoarserSteps` repeats a periphery module), not an import.
2. **Mathlib already has rung 0 and the triple commutant.** `Order/Concept.lean`:
   `upperPolar r s = {b | ∀ a ∈ s, r a b}` is `Kept`, `lowerPolar` is `Unseen`,
   `gc_upperPolar_lowerPolar` is `unseen_iff_kept` as a Galois connection, and
   `upperPolar_lowerPolar_upperPolar` is `kept_unseen_kept`. `Set.centralizer_centralizer_centralizer`
   holds for any `[Mul M]`. The core files cannot import Mathlib; the Mathlib-side files and the
   page can say these are those.
3. **Storage over a scale: `J` proves the same course law.** `J`'s
   `DiscreteDissipative.trace_paired_le (D) (hI : Interchange M) (s d : U → V) (hStep) (hs) (hd) : Trace P x us x' → M.le (M.add (D.storage x') (M.sum us s)) (M.add (D.storage x) (M.sum us d))`
   is `WeightedCourses.Storage.course` with weights that depend only on the action and a
   `Trace` with list sums in place of `Course`. Ours allows weights `give take : S → A → V`, so
   theirs is the case `give x a := s a`, `take x a := d a` (with the bounds `hs`, `hd` folded in
   by `M.le_trans`). `Interchange M` (`∀ a b c d, (a+b)+(c+d) = (a+c)+(b+d)`) and our
   `AddLaws M` are equivalent on an `OrderedScale`: `AddLaws.add_add_add_comm` gives
   `Interchange`; `J` derives associativity (`add_assoc_of_interchange`) and, from
   `Interchange 0 a b 0` with the unit laws, `a + b = b + a`. `J`'s `Stock.trace_balance` is
   already a call of `trace_paired_le` at `natEqScale`; on main it is a direct induction and is
   `SymmetryLadder.Conserving.course` at `give := draw`, `take := replenish`. Recommendation:
   when both land, one of `trace_paired_le` and `Storage.course` should be the case of the
   other (ours is the more general form), and `AddLaws` should be `Interchange`.
4. **Two-valued potentials are the two-claim case of `Gluing.ParitySystem`.**
   `Potential parityGroup P w φ` says `φ y = φ x ⊕ w x a` on each step: a parity constraint that
   counts the two claims `x`, `y`. `Gluing.Cycle.system` is exactly such a system, and
   `CycleEdges.meets_of_potential` already maps potentials into it. `ParitySystem.noGlobal_iff`
   (no global assignment exactly where some selection of constraints contradicts) is the general
   law that `Potential.cycle` (a closed course of odd product refutes every potential) is the
   two-claim case of. Not stated as one theorem anywhere.
5. **`unlisted_of_never_returns` is one line from `Attraction.enters_returning`:**
   `fun ⟨l, all⟩ => match Law.enters_returning all x with | ⟨n, r⟩ => never n r`. The existing
   per-configuration law suffices; the uniform scale `k` (`reaches_returning_of_list`,
   `idempotent_scale_of_list`) is what is new.
6. **`avg_spread` is the expected paired law at equality.** On `J`,
   `ExpectedDissipative K V draw supply` asks `E[V next | h] + supply h ≤ V h + draw h`. Our
   `avg_spread : P V = V - gap` is that, as an equation, with `draw = 0` and `supply = gap`, on a
   Markov state space instead of the observation tree. A bridge would put the spread under the
   kernel's dissipativity; not stated.
7. **Stabilization without a bound.** `iterZeroGap_stabilizes` takes the least rank by
   `Nat.find`; it gives no bound on `N`. `Kernel.Enriched.antitone_chain_stabilizes` gives a
   step `k ≤ f 0` with `f (k+1) = f k` for a descending `Nat` chain; with `f k := finrank (Z k)`
   that is `k ≤ n²`, but one equal step does not by itself propagate for `Z (k+1) = Z k ⊓ comap (Φ^k) zeroGap`,
   so the bound needs a propagation lemma that is not in either file.

### Bearing on the list "Already known to stop short"

- **Item 1 (Mermin–Peres).** As worded ("the whole square is not shown to be outside the
  potential form") the end form fails: the square has no global assignment
  (`Gluing.Square.lines_contradict` with `contradicts_noGlobal`), and the empty set *is* the
  potential set of a process, for example an odd cycle of `CycleEdges`. So the end form must be
  per context: every line counts three cells, and a parity constraint on an odd number of
  claims is not closed under flipping every value, while all potentials are
  (`Potential.translate`). A statement at its end: *the global assignments of a
  `Gluing.ParitySystem` all of whose constraints count an even number of claims are closed under
  flipping every value; each line of the square counts three, and no system of two-claim
  constraints on the cells has, for every line, that line's possibilities as its potentials.*
  The first clause is in reach from `Gluing.oddOver_add`-style lemmas.
- **Item 4 (`coreFamily_invertible`) and item 10 (`%`).** The claimed obstacle for item 10 is
  the core library's `%` lemmas. `Becoming/CoreHelpers.lean`, a root of the `BecomingKernel`
  library, has `mod_add_self (y) (hy : 0 < y) (x) : (x + y) % y = x % y`,
  `mod_eq_self_of_lt`, `div_mod_decomp`, `div_mul_add_rem`, and `Kernel/FiniteCounting.lean`
  uses them in theorems its header reports as `0` axioms, `0` `propext` (the header's claim; not
  rechecked here). So `(rd m n).val = n % (m + 1)` looks in reach from `rd_division` by
  induction on `d` with `mod_add_self` and `mod_eq_self_of_lt`; and the residue form of the
  cyclic group on the core, the part of item 4 blocked "by `propext` through `%`", may be
  unblocked the same way. Function extensionality for maps remains the obstacle for a group of
  maps.
- **Item 7 (closed classes).** No existing correspondence found. `Attraction.basin_one_cycle`
  (every basin of a determined law on a listed space holds one cycle) is the deterministic
  neighbour.
- **Item 8 (storage from no gaining cycle).** No existing converse found in `L` or `J`.
  `J`'s `natEqScale` and `trace_paired_le` do not give one.
- **Items 11 and 12 (fibres, coarsening for chains).** Lumpability already exists on the Mathlib
  side: `FiniteProbKrylov.FiberLumpable f K` (rows summed over each fibre agree on a fibre),
  `ObservationalFidelity.fiberLumpable_iff_exists_zero_rowDefect`, and
  `OpenOntology.ScaleCondensation.contextEq_core_is_coarsest_lumpable_class` (a coarsest lumpable
  class). The end form of item 12 for chains is a statement about these; the end form of item 11
  (inverses necessary for reach to return) is not addressed by anything read.
- **Item 5 (invertible action on the stable set).** `Attraction.returning_absorbing` and
  `Recurrence.Returns.undo` are the deterministic halves ("what returns is absorbing"; "undoing
  is going on"); nothing on the quantum side found.

## Job 2. Claimed calls, checked by script

Script: `review/scratch/check_calls.py` (run `python3 -I check_calls.py`; read only). It indexes
every declaration in the 17 joined files with its full name (namespaces tracked), takes the
proof text of the caller (from the first `:=`, or the first `|` line for a proof by equations,
to the next declaration, doc comment or `end`), and looks for the callee: its dotted name or a
suffix of at least two components as a token (a longer qualified name counts), else the bare
last component (an opened namespace), else dot notation. Where none occurs it reports one level
of indirection: a joined helper named in the proof whose own proof names the callee. The pairs
were extracted by hand from `THE-LADDER.md` and `joined/RESULT.md` (phrases "a case of", "a call
of", "calls", "by calling", "proved by", "from", "is … in … form"); the claim's line is in the
last column. Output also in `review/scratch/calls-table.md`.

| caller (file:line) | claimed callee | in proof text | matched as / note | claim made at |
|---|---|---|---|---|
| `Becoming.SymmetryLadder.kept_unseen_kept (SymmetryLadder.lean:147)` | `triconj_le_both` | yes | triconj_le_both | LADDER 29, 54; RESULT 20 |
| `Becoming.ConjugatePairing.triconj_le_both (ConjugatePairing.lean:113)` | `triconj` | yes | triconj | RESULT 20 |
| `Becoming.ConjugatePairing.triconj_le_both (ConjugatePairing.lean:113)` | `conj_unique` | yes | conj_unique | RESULT 20 |
| `Becoming.SymmetryLadder.Storage.course (SymmetryLadder.lean:490)` | `WeightedCourses.Storage.course` | yes | full name | LADDER 31, 76, 176; RESULT 22, 31 |
| `Becoming.SymmetryLadder.Storage.cycle (SymmetryLadder.lean:496)` | `WeightedCourses.Storage.cycle` | yes | full name | same |
| `Becoming.SymmetryLadder.no_storage_of_gaining_cycle (SymmetryLadder.lean:501)` | `WeightedCourses.no_storage_of_gaining_cycle` | yes | full name | same |
| `Becoming.SymmetryLadder.conserving_of_two_way (SymmetryLadder.lean:513)` | `WeightedCourses.conserving_of_two_way` | yes | full name | same |
| `Becoming.SymmetryLadder.Conserving.course (SymmetryLadder.lean:519)` | `WeightedCourses.Conserving.course` | yes | full name | same |
| `Becoming.SymmetryLadder.Conserving.same_net (SymmetryLadder.lean:525)` | `WeightedCourses.Conserving.same_net` | yes | full name | same |
| `Becoming.SymmetryLadder.dissipative_is_storage (SymmetryLadder.lean:566)` | `WeightedCourses.dissipative_is_storage` | yes | full name | same |
| `Becoming.SymmetryLadder.Storage.pullback (SymmetryLadder.lean:576)` | `WeightedCourses.Storage.pullback` | yes | full name | same |
| `SymmetryLadderRealStorage.course_by_weighted (RealStorage.lean:70)` | `WeightedCourses.Storage.course` | yes | full name | LADDER 76; RESULT 56 |
| `SymmetryLadderRealStorage.cycle_nonneg_by_weighted (RealStorage.lean:76)` | `WeightedCourses.Storage.cycle` | yes | full name | LADDER 76; RESULT 56 |
| `Becoming.WeightedCourses.Specker3.noGlobal (WeightedCourses.lean:401)` | `Potential.cycle` | yes, dot notation | `((potential_iff v).mpr all).cycle around`, on a `Potential`: checked by hand | LADDER 35 |
| `Becoming.WeightedCourses.CHSH4.noGlobal (WeightedCourses.lean:438)` | `Potential.cycle` | yes, dot notation | same form, checked by hand | LADDER 35 |
| `Becoming.WeightedCourses.CycleEdges.even_of_potential (WeightedCourses.lean:476)` | `Gluing.Cycle.met_iff_even` | yes, bare name | `open Gluing.Cycle` at line 445; `(met_iff_even n pol close).mp` | LADDER 35 |
| `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:69)` | `dvObjective_le_riskSensitiveValue` | **no** | one level down: `fits_kl_logMoment` calls it | LADDER 54 |
| `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:69)` | `dvObjective_tiltedLaw` | yes | — | LADDER 54 |
| `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:69)` | `donsker_varadhan_isLUB` | **no** | not used anywhere in `ConjugateDV.lean`; the page says "is … in conjugate form", a reading, not a call | LADDER 21, 144 |
| `Becoming.ConjugateDV.conj_eq_logMoment (ConjugateDV.lean:150)` | `conj_unique` | yes | — | LADDER 21 |
| `Becoming.ConjugateDV.conj'_eq_klCost (ConjugateDV.lean:157)` | `conj'_unique` | yes | — | LADDER 21 |
| `Becoming.SymmetryLadder.entails_iff_within_kernel (SymmetryLadder.lean:175)` | `postFixed_guardBoxOp_iff` | yes | — | LADDER 60 |
| `Becoming.SymmetryLadder.not_entails_of_kernel (SymmetryLadder.lean:190)` | `entails_iff_within_kernel` | yes | — | LADDER 60 |
| `SymmetryLadderG.gap_zero_by_markov (OpennessStorage.lean:265)` | `spread_eq_zero` | yes | — | LADDER 98; RESULT 94 |
| `SymmetryLadderG.square_fixed_iff_gap_zero (OpennessStorage.lean:272)` | `avg_sq_of_conserved` | yes | — | LADDER 98; RESULT 94 |
| `SymmetryLadderG.conserved_and_square_iff_by_gap (OpennessStorage.lean:308)` | `square_fixed_iff_gap_zero` | yes | — | LADDER 98; RESULT 94 |
| `SymmetryLadderG.conserved_and_square_iff_by_gap (OpennessStorage.lean:308)` | `gap_zero_iff_const_along` | yes | — | same |
| `SymmetryLadderF.conserved_and_square_iff_by_kraus (KrausConserved.lean:379)` | `fixed_and_square_iff_commute` | **no** | one level down: `fixed_and_sq_iff_commute_of_hermitian` (line 134) calls it; the docstring at 375 names the helper correctly | LADDER 100 |
| `Becoming.RecurrentCore.core_erased_eq (RecurrentCore.lean:130)` | `Law.Lossless.cancel` | yes | — | LADDER 104 |
| `Becoming.RecurrentCore.coreLaw_lossless (RecurrentCore.lean:125)` | `Law.lossless_of_returns` | yes | — | LADDER 104 |
| `SymmetryLadderI.classical_gap_of_conserved (SchwarzGap.lean:299)` | `avg_sq_of_conserved` | yes | — | LADDER 118 |
| `SymmetryLadderI.commutator_sum_sq_by_intertwine (SchwarzGap.lean:132)` | `intertwine_sum_sq` | yes | — | LADDER 118 |
| `Becoming.ReturnInReadings.family_blind_on_open_course (ReturnInReadings.lean:263)` | `blind_on_open_course` | yes | — | LADDER 122; RESULT 129 |
| `Becoming.ReturnInReadings.never_returns_of_unfolds (ReturnInReadings.lean:490)` | `Unfolds.never_returns` | **no** | one level down: `stages_new_of_unfolds` (line 471) calls `U.never_returns`; the caller calls that and `never_returns_of_new` | LADDER 122 |
| `Becoming.ReturnInReadings.blind_on_open_course (ReturnInReadings.lean:159)` | `revisits_within` | yes | — | LADDER 162 |
| `Becoming.ReturnInReadings.eventually_returning (ReturnInReadings.lean:115)` | `reads_orbit` | yes | — | LADDER 162 |
| `Becoming.ReturnInReadings.eventually_returning (ReturnInReadings.lean:115)` | `idempotent_scale_of_list` | yes | the page's "third part's core theorem" read as this one | LADDER 162 |
| `SymmetryLadderReflection.reflectionPairing (ReflectionPairing.lean:30)` | `reflections_keep_mutually` | yes | `SymmetryLadderD.reflections_keep_mutually` | RESULT 51 |
| `SymmetryLadderJ.eq_zero_of_absorbing_as_case (LocksAndSpread.lean:127)` | `eq_zero_of_reach_set` | yes | — | RESULT 123 |

**39 claimed pairs: 35 yes (3 of them by dot notation or an opened namespace, checked by hand),
4 no.** Of the four, three are true one helper down (`logMoment_conj`,
`conserved_and_square_iff_by_kraus`, `never_returns_of_unfolds`): the page's "calls" should say
"through `fits_kl_logMoment`" (or the like) if it is to be read as a proof-term claim. The
fourth (`donsker_varadhan_isLUB`) is not used by `ConjugateDV` at all: "`logMoment_conj` is
`donsker_varadhan_isLUB` in conjugate form" (page lines 21 and 144) is a reading of sameness,
not a call; no theorem links the two.

Not checked by this script: claims made only in Lean docstrings (for example `counter_blind` "a
call of `blind_on_open_course`"), and claims of the form "proved again from (a)" where (a) names
a group of theorems, beyond the one theorem chosen above (`Potential.cycle`).
