# T1-09 Open Ontology Gate-0 External Supply Audit Protocol (v2)

- **Experiment ID**: `T1-09-OPEN-ONTOLOGY-SUPPLY-V2`
- **Standing**: `external-world` (read-only metadata supply audit of documented real-world external systems)
- **Extends**: `empirical/external/t1-09-open-ontology-supply-v1/` (`CAND-01..CAND-10`) with 10 NEW non-overlapping systems (`CAND-11..CAND-20`)
- **Execution Boundary**: ZERO bulk dataset downloads, ZERO paid APIs, ZERO OSF public posting, ZERO synthetic toy `Q14` circuits, ZERO fabricated metrics, and ZERO claim to close the positive half of `Q14`.

## 1. Purpose

Extend the v1 Gate-0 supply audit along two strictly separated tracks:

- **Track A (`CAND-11..CAND-16`) — Open-Ended ALife & Biological `Q14` Substrates:** Test whether any additional published non-author substrate satisfies **all four** non-playhouse admissibility gates (`G1`–`G4`) matching `formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean` (`AdmissibleGenesisWitness`).
- **Track B (`CAND-17..CAND-20`) — Real-World Calibration & Public-Sign Substrates:** Assess readiness (`C1`–`C4`) of independent real-world metrology, atmospheric, reproducible-build, and vulnerability-provenance archives for *separate* calibration/drift/public-sign monitoring studies. Passing Track B **never** supplies a positive `Q14` genesis witness.

This is strictly a **metadata-only Gate-0 audit**. Every DOI, arXiv ID, GitHub URL, data-portal URL, license, and access tier recorded in `audit_matrix.json` was checked read-only via `search_web` in this session without downloading datasets or invoking paid APIs.

## 2. Gate Definitions

All gate scores use the closed vocabulary `{PASS, FAIL, UNKNOWN}` (where `UNKNOWN` corresponds conservatively to v1's `UNVERIFIABLE_YET` when documentation neither confirms nor refutes the gate):

### Track A: `Q14` Open-Ontology Admissibility Gates (`G1`–`G4`)

1. **`G1_no_pre_fed_menu`** — No pre-supplied finite ontology, discrete feature list, author-enumerated reward/logic table, high-level human-authored tool primitives, or pretrained LLM concept menu specifying the target distinction before formation.
2. **`G2_verifiable_pre_distinction_history`** — Public, timestamped/versioned longitudinal records archived *prior* to the distinction's emergence, enabling independent verification of prior collision under an old readout `QOld` without heavy simulation rebuilds.
3. **`G3_non_author_generator`** — The system generating the candidate distinction is causally and institutionally independent of both this repository's authors and the evaluator scoring the audit.
4. **`G4_separation_from_fixed_feature_selection`** — A packaged, executable, non-retrofitted separation witness pairing a preregistered pre-innovation `QOld` with a fixed-feature baseline collapse test (no post-hoc feature leakage, and no heavy compute rebuild required solely to inspect the witness).

### Track B: Calibration & Public-Sign Readiness Gates (`C1`–`C4`)

1. **`C1_non_author_real_data`** — Real-world physical, institutional, or public-infrastructure data generated independently of this repository's authors.
2. **`C2_asymmetric_drift_export_structure`** — Natural asymmetric drift, retrospective scale/bulletin revision, or export/attestation boundary exposing lag or discrepancy between local records and authoritative reference states.
3. **`C3_verifiable_counterfactual_reference_auditability`** — Public, timestamped historical bulletins, schemas, manifests, or multi-scale APIs permitting independent counterfactual or reference auditability.
4. **`C4_zero_cost_local_reproducibility`** — `$0` monetary cost, non-gated access, clear open/reusable licensing for the primary audited artifacts (no third-party permission blocker or mixed restrictive license blocking bounded redistribution/audit), and lightweight local reproducibility without GPU clusters or heavy full-ecosystem rebuilds.

## 3. Deterministic Verdict Rules

- **Track A per-candidate pass**: `PASS` iff all four gates `G1`–`G4` equal `PASS`.
- **Track B per-candidate readiness**: `READY` iff all four gates `C1`–`C4` equal `PASS`.
- **Track A overall verdict**:
  - `0/6` passing all four gates → `SUPPLY_LIMITED` (`q14_positive_half_closed = false`).
  - `>= 1/6` passing all four gates → `CANDIDATE_FOUND_GATE0_ONLY` (never closes `Q14` positively without a separately preregistered replay).
- **Combined `status.json` `overall_verdict`** (`empirical-verdict-manifest/v1`):
  - When Track A is `SUPPLY_LIMITED` (`0/6`), `overall_verdict` is `"INCONCLUSIVE"` (standing `"external-world"`, `quarantined: false`), documenting both the Track A supply gap and any Track B readiness counts without inflating Track B into a `Q14` claim.

## 4. Integrity Rules

- Pure Python 3.11+ standard library only; safe under `python3 -B -O`.
- Zero floating-point literals, parsing, or arithmetic anywhere (exact `int` and `fractions.Fraction` `"p/q"` strings only).
- Zero bare `assert` statements.
- `run_supply_audit.py --check` deterministically recomputes `results/supply_audit_summary.json`, validates zero overlap with `t1-09-open-ontology-supply-v1` (`CAND-01..CAND-10`), rejects duplicate IDs and float values, and verifies `FREEZE-SPEC.json` locks.
- `FREEZE-SPEC.json` `locked_sha256` locks **only** the three pre-run experiment-local inputs (`PROTOCOL.md`, `audit_matrix.json`, `run_supply_audit.py`) and is committed **before** result artifacts (`results/supply_audit_summary.json`, `RESULTS.md`, `status.json`) to satisfy `cutover_verify.py` `new_study_freeze_order` (matching v1 without forward-referencing result hashes). `results/supply_audit_summary.json` is SHA-256 locked by `status.json` (`results_sha256`) and deterministically verified by `run_supply_audit.py --check`.
