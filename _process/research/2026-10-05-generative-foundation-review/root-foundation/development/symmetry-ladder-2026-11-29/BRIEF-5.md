# Brief for the fifth part of row SY (29 November 2026): getting it right

## What we are doing

The project (~/theories, see `AGENTS.md`) proves in Lean 4 a compositional mathematics of open adaptive systems. Over four parts today, row SY added 17 Lean files beside the kernel: six core modules with no axioms in `tmp/symmetry-ladder-2026-11-29/joined/overlay/Becoming/` and eleven Mathlib-side files in `joined/symmetry-ladder/`. They are told on `THE-LADDER.md` and counted in `joined/RESULT.md`. Until now only the tellings were checked against the Lean. This part attacks the statements themselves and looks the outside mathematics up, before anything is selected, retold or landed. All paths below are under `/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/`; `L` is `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean`.

Ren's instruction for this part, verbatim: "a wrong statement can be two things, it can also mean that the prove is not at the end - so if you see this situations, instead of just "correct the name", push to the end, or at least, record them for later improvements".

So every finding is sorted three ways, and the third is the one reviewers forget:

- **Wording:** the docstring or name says something the statement does not.
- **Empty:** the statement is vacuous, trivially true, a restatement of its own premise, or a second proof of something already in the repository.
- **Stops short:** the statement is true and not at its end. Signs: a premise that looks removable; one direction of what should be an equivalence; a witness where a general statement is meant; a special case (natural numbers, two values, one row, a pair, absorbing states) of a general form; a conclusion weaker than the proof seems to give; a wall missing (nothing shows the premise is needed). For each, **write the end form out as a precise statement**, say whether it looks in reach now (and the idea of the proof) or what the obstacle is.

## Rules

- Read only. Do not run Lean, builds or tests; do not edit any Lean or the page. Write only the one output file your lane names. No git command that changes anything.
- Be concrete: quote the Lean signature, not the docstring. A claim that a premise is unnecessary needs the argument or a counterexample sketch; a claim that a statement is trivial needs the two-line reason.
- Do not review style. Do not propose new directions of research; the end form of an existing statement is in scope, a new topic is not.
- Final report to the caller: plain text, at most 200 words, with counts by category and the three most important items. The file carries the detail.

## Already known to stop short (confirm, sharpen or strike; add what you find)

1. `MerminPeres.row_not_edges` covers one row; the whole square is not shown to be outside the potential form.
2. `closure_symm_unrefuted` gives the converse only up to a double negation.
3. `GeneratorPairing.noether` restates its premise; the only instances are commuting maps and reflections, where keeping is commuting.
4. `coreFamily_invertible` is periodicity restated; no group object (function extensionality).
5. `zeroGap_iterates_stabilize`: that the dual map acts invertibly on the stable set is not proved; amplitude damping is not shown to meet the faithfulness premise.
6. `gaps_sum_tendsto_spread` needs the reading two-valued at the absorbing states; the general form (the variance of the final value) is not stated. No rate. No path measure.
7. `conserved_eq_sum` is for absorbing states; closed classes of more than one state have constancy (`const_on_closed_class`) and no correspondence.
8. The core has no converse to the cycle bound (a storage from "no cycle gains"); the Mathlib-side `storage_exists_iff` uses bounded extraction, and its wall is on an infinite space only.
9. The conjugate shared by `Kept`/`Unseen` and the Donsker–Varadhan pair has only uniqueness as a common law.
10. `successor_witness` states remainders in division form (`%` brings `propext`).
11. `fibreConsistent_of_symmetry` assumes a reading complete on the orbits; inverses are shown sufficient for reach to return and not necessary.
12. `TwoStateFlow` is one example; no general statement of which differences survive coarsening for chains.

## Lanes

- **R1** → `review/R1.md`: `ConjugatePairing`, `WeightedCourses`, `SymmetryLadder` (core).
- **R2** → `review/R2.md`: `CoarserSteps`, `RecurrentCore`, `ReturnInReadings` (core).
- **R3** → `review/R3.md`: `GeneratorExchange`, `ReflectionPairing`, `KrausConserved`, `SchwarzGap`, `ConjugateDV` (Mathlib side).
- **R4** → `review/R4.md`: `MarkovConserved`, `OpennessStorage`, `LocksAndSpread`, `StorageExists`, `RealStorage`, `TwoStateFlow` (Mathlib side).

  Each reader's file: a table of every theorem with one of *sound*, *wording*, *empty*, *stops short*; then a section per non-sound item with the signature, the reason, and for *stops short* the end form and whether it is in reach. Also check, for each theorem with premises, whether the file has a wall showing the premise is needed, and list the premises with no wall.

- **S (sweeper)** → `review/SWEEP.md`. Two jobs.
  1. Existing equivalents. For each notion the 17 files define (`Kept`, `Unseen`, `Fits`, `ConjOf`, `Storage`, `Course`, `Conserving`, `Potential`, `WeightGroup`, `MapFamily`, `Reaches`, `CommutesWith`, `Conserved`, `Erased`, `coarser`, `IdempotentScale`, the core, `gap`, `spread`, `Absorbing`, `Reach`, the zero-gap set, the dual map), search the live modules under `L` (tracked `.lean` files, excluding `history/`, `runs/`, `legacy-replays/`) and the joint branch `claude/joint-kj-ra-20261129` (read with `git show <branch>:<path>` or `git grep <pattern> <branch>`, do not check it out) for a definition or theorem that already says it. Candidates to open: `Becoming/Recurrence.lean` (`Merges`, `Returns`, `Lossless`), `GenerativeCore.lean` (`Trace`), `Kernel/DissipativeOpen.lean` and KJ's `Network`, `Becoming/Flow*.lean`, `Becoming/Commuting.lean`, `Becoming/Selection.lean`, `Kernel/FiniteCounting.lean`, `Becoming/Readout.lean`, `Becoming/Sampling.lean`, `Becoming/Tower.lean`, `constructive-synthesis/` (Ville; and on the joint branch `StochasticDissipativity`, `DPIAsDissipation`, `RelativeEntropyDPI`), `operational-space/` (`WillemsDissipative`, `DonskerVaradhan`, `Models/ClassicalL2`), `quantum-operator-layer/` (`SubalgebraBoundary` conditional expectations and commutants, `PetzRecovery`), `open-ontology/OperatorTower.lean`, `finite-prob-krylov/`, `observational-fidelity/`. For each notion: no equivalent found in what was read (say what was read); or the equivalent, with path and name, and whether ours should be derived from it, it from ours, or the two merged.
  2. Calls checked by script. `THE-LADDER.md` and `joined/RESULT.md` say of some theorems that they are "a case of", "a call of" or "proved by calling" another. Write a small script (in your scratch area, not in the repository) that, for each such claimed pair, checks the callee's name occurs in the caller's proof text in the joined Lean, and list every claimed pair with yes or no.

- **Lit (literature)** → `review/LITERATURE.md`. Uses web search and reading; no Lean. For each outside result the page or docstrings name "from memory", find the source and record: authors, title, year, where published, a link, and the statement as the source gives it, in a sentence or two (no long quotation). Then mark each of our results that it bears on as: *known* (ours is the same theorem), *known in another form* (say the difference: discrete against continuous time, finite against general, the premise we add or drop), or *the join is ours* (the pieces are known, their connection in this form was not found; say what was searched). The list to look up: Choi's multiplicative domain and the Kadison–Schwarz inequality for completely positive maps; Baez and Fong on Noether's theorem for Markov processes; Albert and Jiang on symmetries and conserved quantities of Lindblad equations; Rahaman on the stable or iterated multiplicative domain; Willems on dissipative systems and the available storage; Doob's decomposition and the variance of a martingale; absorbing Markov chains and harmonic functions (Kemeny and Snell); the idempotent power in a finite semigroup; odometers, profinite completion and residual finiteness; the Legendre–Fenchel transform as an adjunction or Galois connection (Willerton; Lawvere) and formal concept analysis (Birkhoff polarities); Abramsky and co-authors on contextuality and cohomology for the parity obstructions; lumpability of Markov chains (Kemeny and Snell) for consistent fibres. For each item in the list "Already known to stop short" above, say whether the literature has the end form and where, because that tells us how to push it. Put nothing about this project, its author or its files into any search query.
