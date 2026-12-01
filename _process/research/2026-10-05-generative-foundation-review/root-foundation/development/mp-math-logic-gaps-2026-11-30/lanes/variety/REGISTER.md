# Register of lane `variety` (row MP, 30 November 2026)

## What the lane proves

Ashby's requisite variety in counting form: where no response gives one outcome at two listed
disturbances, the disturbances are at most the outcomes reached times the readings (or responses).
It is a case of the kernel's `no_injective_into_shorter_list`, it is attained at every pair of sizes,
and one table without the column premise breaks it. Under the same premise, a held outcome makes the
response one-to-one (the `CommonResponse` covering law read at regulation). On a blanketed law, where no column of the sensory step's table at the held value repeats, a
regulator holding what it senses needs as many active values as the worlds it meets (holding assumed
only at the listed steps), and where the blanket detects the world its internal and active parts at
held steps determine the world's part, a relation carried by the step (`model_of_held`,
`model_steps`). Hence, where the blanket detects the world and the course holds from then on, a
regulator in lists `is`, `as` cannot last `is.length * as.length + 1` steps of a world that does not
return, and no lists hold it against a world that never returns (`stock_unheld`).

## Module and build

- `Becoming.RequisiteVariety` (core, `Init`-only): `overlay/Becoming/RequisiteVariety.lean`,
  663 lines, 37 theorems, 48 declarations, sha256 `1688378122ed6a92…c662eeee`.
- Scratch build (`run8.out`, copied to `build-RequisiteVariety.json`): `unclean: []`,
  `with_axioms: {}`. Lister rerun on these bytes (`lister/lister.out`): every proof-term use is as
  before. The previous bytes are kept in `round2/`, the first implementer's in `round1/`.
- This round: 2 Lean runs (1 build, 1 lister); 11 for the lane in all. Full suite, core run and gate
  deliberately not run.

## This round (second reader's N1 to N6)

- N1: `held_leaves_list_within`'s docstring now says holding is used at every later step through
  `Detects`, so a finite record refutes holding *from then on*. Pushed to its end on the other side:
  `held_needs_actives` now assumes holding only at `t + 1` and `t + 2` for `t` in `ts` (it was
  `HeldAt b o x`), so under the column premise every premise about the course is finite.
  `detects_needed` passes `⟨held t, held (t + 1)⟩`.
- N2 to N6: the header now carries the column premise in bullet 2. "Function π" became "functional
  relation, read as a function on held configurations, none constructed". The phrase "every law of
  section 3" now names `held_needs_readings`, `held_responds_apart` and `held_reads_apart`. The covering-law route is
  called "a join by proof term that the conclusion does not need". The header says the laws use no
  decision and the witness tables use decidable equality.
- No theorem renamed. Nothing found false.

## Owed

**Payload status (30 November, after the folds):** item 3 is done on the payload branch: `ReadingLoop`'s Conant–Ashby sentence points to `RequisiteVariety.model_of_held`. Row RF is still to be told (INSTALL.md).

1. **Second read of this round.** Owner: the integrator's reader. Read the strengthened
   `held_needs_actives` premise and the six docstring edits before landing.
2. **Kernel product law (F6).** Owner: the integrator, with row KP, because it edits Core Kernel I.
   Add to `Kernel/FiniteCounting.lean` the theorem
   `no_injective_into_shorter_product (part : α → β) (rest : α → γ) (tells : ∀ d d', d ∈ ds → d' ∈ ds →
   part d = part d' → rest d = rest d' → d = d') (distinct : Distinct ds) (inP : ∀ d ∈ ds, part d ∈ ps)
   (inE : ∀ d ∈ ds, rest d ∈ es) : ¬ ps.length * es.length < ds.length`.
   `pairsOf`, `mem_pairsOf` and `length_pairsOf` must first move from `Likeness.lean` into `Prelude`
   or the kernel. Then re-prove `outcomes_times_readings` as its case at
   `part := fun d => outcome d (respond (read d))` and `rest := read`, re-prove `Law.distinct_within`
   (LeastLoss) from it, and add a row on `KERNEL.md`. Until then, nothing may say that Ashby's count
   and Landauer's `narrowing_spreads` are joined by proof term.
3. **`ReadingLoop.lean` lines 101–103.** Owner: the integrator at landing; tell row RF. Replace
   "and no optimality or model necessity is proved here" with "no optimality is proved here; a
   deterministic model necessity, for a regulator holding what it senses where the blanket detects
   the world, is `RequisiteVariety.model_of_held` with `model_steps`".
4. **Crosswalk.** Owner: the integrator. Edit the source `results/atlas/entries/correspondences.json`
   and re-render with `tools/research/atlas.py`. Never edit the generated `.md`.
   - `cx-syscyb-ashby-requisite-variety`: replace "No live statement has that count" with "the count
     is `outcomes_times_readings` (list form, under the column premise; attained by `attained`); the
     entropy form and variety engineering are not proved".
   - `cx-syscyb-good-regulator`: replace "with nothing proved of a regulator's having to model what it
     regulates" with "a deterministic, possibilistic model necessity is `model_of_held` /
     `model_steps`, under `Detects` and holding; optimality and simplicity are not proved".
5. **`experiments/formations-that-read/REST-TR4-TR5.md` lines 325 and 328.** Owner: row RF. After
   "RF3 proves neither…", add: "a deterministic form, in which the world's step takes the active part,
   is `Becoming.RequisiteVariety.model_of_held` / `model_steps`, which is not RF3".
6. **Row SY.** Tell SY, which owns the change. `held_leaves_list_within` and
   `unreturning_needs_unlisted_agent` are, by recognition only, `ReturnInReadings.blind_from_every_step`
   and `not_injective_on_open_course` read at the regulator's `(internal, active)` parts. After SY
   lands, a proof-term join is possible: derive `agent_new`'s use from `not_injective_on_open_course`.
   Re-prove `unreturning_needs_unlisted_agent` through `not_injective_on_open_course` at the reading
   `t ↦ (internal, active)` at step `t`, through `agent_new`. Until then the module's Readings keep
   "by recognition".
7. **Forms not written.**
   - A list-of-steps or cross-course count under `Detects`. It needs `Distinct (Undecided.upto n)`,
     which is now only `SituationTraces.distinct_upto` and `PacedStock.upto_distinct`. Owner: the
     integrator. Move one copy into `Prelude` or `Kernel/FiniteCounting`, then the lane's owner can
     write the form.
   - A local `ColumnsApartOn` form of `held_responds_apart`. Its route through
     `common_response_iff_apart` is global.
   - Not proved, and no telling may claim them: Conant–Ashby optimality and simplicity, the critic's
     possibilistic minimal-common-response form (a calibration that needs a decidable reading),
     Ashby's entropy form, and the internal model principle with an autonomous exosystem.
8. **Telling for the board and records.** Owner: whoever writes the record. Use "Where no column
   repeats an outcome, a held outcome makes the response one-to-one". Use "where the blanket detects
   the world, a finite window refutes holding at every step after the course's start", not "refutes holding there".
