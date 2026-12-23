# T1-09 Open Ontology Gate-0 External Supply Audit Protocol

- **Experiment ID**: `T1-09-OPEN-ONTOLOGY-SUPPLY-V1`
- **Standing**: `external-world` (Gate-0 read-only supply audit of documented real-world external systems)
- **Strict `docs/LOOP.md` `L11` Stop-Line**: ZERO synthetic discrete toy `Q14` circuits, ZERO pre-fed menu/oracle benchmarks, ZERO fabricated metrics, and ZERO claim to close the positive half of `Q14`.

## 1. Purpose

Evaluate whether any currently published, real-world, non-author external dataset or benchmark satisfies **all four** non-playhouse admissibility gates formalized in `formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean` (`AdmissibleGenesisWitness`) required before a candidate may serve as evidence for the positive half of `Q14` (autonomous distinction genesis without a pre-supplied menu, oracle, or probe set).

This is strictly a **Gate-0 supply audit**: it inspects documented system properties and public repository/publication specifications only. It does **not** run synthetic experiments, fit models, or fabricate performance metrics.

## 2. The Four Non-Playhouse Admissibility Gates

Every candidate is scored conservatively on each gate as `PASS`, `FAIL`, or `UNVERIFIABLE_YET`:

1. **`G1_no_pre_fed_menu`** — No pre-supplied finite ontology, discrete feature list, fixed terrain parameterization, or human-authored reward/prompt schema enumerating the target distinction before formation.
2. **`G2_verifiable_pre_distinction_history`** — Public, timestamped/versioned longitudinal records existing *prior* to the distinction's emergence, enabling independent verification of prior equivalence/collision under an old readout `QOld`.
3. **`G3_non_author_generator`** — The system generating the candidate distinction is causally and institutionally independent of both this repository's authors and the evaluator scoring the audit.
4. **`G4_separation_from_fixed_feature_selection`** — A packaged, reproducible, non-retrofitted separation witness demonstrating that classifiers restricted to the pre-distinction readout `QOld` or pre-existing feature schema fail to separate a divergence that the newly formed distinction resolves.

## 3. Deterministic Verdict Rule

- **`PASS` gate requirement**: A candidate passes Gate-0 admissibility **if and only if** all four gates (`G1`–`G4`) equal `PASS`.
- If `0` candidates pass all four gates cleanly: emit **`SUPPLY_LIMITED`** (`standing="external-world"`), naming the exact missing empirical observable required to reopen `Q14` positively.
- If `>= 1` candidate passes all four gates cleanly: emit **`CANDIDATE_FOUND_GATE0_ONLY`** (registers the Gate-0 candidate spec only; **never** claims positive `Q14` closure before a separately preregistered replay executes).

## 4. Integrity Rules

- Pure Python 3.11+ standard library only; safe under `python3 -B -O`.
- Zero floating-point literals or arithmetic anywhere (exact `int` and `fractions.Fraction` strings only).
- Zero bare `assert` statements.
- `FREEZE-SPEC.json` `locked_sha256` locks **only** experiment-local files (`PROTOCOL.md`, `audit_matrix.json`, `run_supply_audit.py`).
- Every reference URL, DOI, arXiv ID, and GitHub repository corresponds to a verified public source. No numeric metrics are invented.
