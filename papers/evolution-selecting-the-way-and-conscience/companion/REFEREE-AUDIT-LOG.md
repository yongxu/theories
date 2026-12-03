# Paper 11 / ES1 — Referee audit log

The Round 1 decision was **REVISE**. This log records the revisions prepared for Round 2. A Round 2 referee verdict is pending. Coordination belongs to Row `ES1` on the durable [workboard](../../../_process/BECOMING-WORKBOARD.md). Project authorship is recorded in [COMMONS.md](../../../COMMONS.md).

## Pre-commit author-side check, 4 December 2026

The initial author-side check, before the review snapshot was committed as `9bfe183e0f`, described the concurrent upstream `evolutionary-way/` directory as “untracked.” That description dates to the pre-commit working tree. Round 1 reviewed the committed package and manuscript. The pre-review log and byte hashes are preserved at that commit.

## Round 1 — REVISE (`9bfe183e0f`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-011846-41452` contains the referee decision in `last.md`. The referee reproduced the axiom sets but identified gaps in the upstream checks and in the manuscript’s interpretation and protocols.

The following responses describe the supplied [Round 2 Lean receipt](../../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/evolutionary-way-verification.json) and the [revised manuscript](../paper-zh.md). The receipt reports toolchain `leanprover/lean4:v4.30.0-rc2`, `status=passed`, and true values for `python_optimize`, `frozen_paths_checked_untouched`, and `tampers_checked`. The paper-side verification reads the receipt and hashes the two live sources. The upstream kernel and tamper runs are evidenced by that receipt.

### Critical findings

1. **Core dependency contract.** `EvolutionaryWayCore.lean` directly imports `Becoming.*` modules and `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`. The former `GenerativeViability.Core` import was removed. The upstream checker restricts transitive import roots to the seven-root allowlist `{Becoming, ConstructiveSynthesis, GenerativeCore, Init, InquirySufficiency, RelationalRenewal, Std}`. The closure contains zero imports from `Mathlib`, `QuantumOperatorLayer`, `UniversalKernel`, or `GenerativeViability`. The receipt records 1,265 transitive imports. The paper, README and receipt now state the same import policy.
2. **Completeness of the audited inventories.** The upstream checker requires exact observed and pinned sets for structure projections, equation helpers, auxiliary proofs and privileged constructor helpers. It verifies the actual structure fields and enforces axiom equality per theorem. Its negative tests remove individual expected entries and challenge the axiom set. All 34 authored Core theorems (28 public + 6 private helpers) and both verified `SubstrateMorphism` field projections (`comm`, `viable_iff`) each have exactly `[]`. Each of the 11 Dynamics theorems has exactly `{Classical.choice, Quot.sound, propext}`. Dynamics also has three pinned `.eq_1` helpers with those three axioms and three pinned `._proof_*` auxiliary proofs with `[propext]`. Core has zero entries in both of those inventories.
3. **Frozen paths.** The upstream boundary check covers all of `lean/becoming/` in the formal package tree and `_process/FOUNDATION-FREEZE-v1.json`. It checks the branch diff and working tree against the two ES1 directory prefixes, including both paths of renames. The upstream tamper suite exercises frozen, allowed and outside paths. Paper-side edits for this response are confined to the paper directory.

### Moderate findings

1. **Prescribed observations (E6.1).** Both existential traces now export the reader’s `upStream` at every time. Their full states agree through `T`; the good trace satisfies the controlled-system premise and the bad trace violates its downstream conjunction at each `T+1+k`. Sections 4 and 8 and the [citation ledger](../citations.json) distinguish those time ranges. The manuscript uses 受控系统前提（plant premise）.
2. **Stranger countermodel (E3.3).** Sections 3.3 and 7 identify `(egoPool, keystonePool)` as fixed core coordinates under both policies. Core viability alone cannot distinguish protection from extraction. Full-state readers can observe the loss in `strangerPool`. The normative inference is the non-entailment of protection by core viability.
3. **Theorem names and premises.** Sections 2–4 and 8 now track the revised ecological documentation. They give the bounds on short growth, long depletion, independent initializations and recovery, distinguish threshold safety from strictly positive reserve in E2.3, and disclose additive growth from safe zero population. E3.1 assigns activity to the clearer and support to its closure. E3.2 requires a comparison of paths and a witnessed lost admission. E4.1 uses the selected ecological process with its initial safety, sustainable drain and positive growth premises. E4.3 is `substrate_universal_conscience_simulation`, a faithful step-and-viability simulation morphism that may be many-to-one. Sections 4 and 8 also give the common collapse premises, the individual failure controls and the recovery window.
4. **Structural helper pins.** The upstream checker pins all eight Core `.mk.injEq` names, verifies their constructor parentage and checks their kernel types by structural `Expr` with structural `Name` encoding. Equality is modulo alpha-equivalence and `.mdata` payloads. Metadata wrappers are retained. Each helper has exactly `[propext]`. The six separately pinned Dynamics helpers use the same type encoding.
5. **E1 and E2 identification.** E1 specifies the four-arm horizon × traceability interaction on post-withdrawal, reversed action mappings. Repeating a formerly safe key can now cause harm. E2 fixes the adult virtual-resource substrate and entry thresholds before enrollment, independently crosses footprint and delay, and randomizes accurate versus shuffled causal maps within each cell. Section 6 gives the fixed-delay footprint and fixed-footprint delay contrasts.
6. **E3 and E4 adjudication.** E3 has a separate observational protocol with four named target orders, species-level PGLS, leave-one-order-out folds and three prespecified ΔRMSE zones. E4 estimates package safety against an uncapped baseline, includes a baseline with the same mechanical cap as the joint arm, and tests voluntary choices with the cap removed. The restoration comparison holds the cap and budget fixed and measures joint restoration against each of three single restorations and against no restoration. Section 6 distinguishes failure of joint recovery from the case where one channel suffices.

### Minor findings

1. **Quantifiers.** The §8 E1.10 row gives a cycle witness for each real bound, `∀ M : ℝ, ∃ n : ℕ`. E6.4 gives an interior breach witness, `∃ t : ℝ, 0 < t ∧ t < 2 ∧ 5 - 2 * t < 2`.
2. **Ranges and modeling premises.** The main text and §8 mark the empty short comparison at `H_short = 0`, the empty natural-time interval at `k ≤ 1`, the redundant positive multiplier condition `0 < c`, the isolation roles of `hWeight` and `hRad`, and the modeled nonnegative-time domain `0 ≤ t` in E5.7.
3. **Counts and provenance.** `total_source_authored_declarations = 128` counts 45 theorems, 81 source definitions and types, and two structure-field projections. `total_env_non_helper_constants = 202` also includes 74 generated constants, among them `_sizeOf_*` declarations and matchers. The pre-commit note above dates the original working-tree description. The paper packet links Row `ES1` through the durable workboard.
4. **Whitespace.** The two trailing spaces on manuscript line 3 were removed. The manuscript digest below includes the correction.

**Read-only referee tests.** Round 1 reported ten permission errors from fixtures writing into the manuscript directory. All four fixture sites now use `tempfile.TemporaryDirectory()` in OS temporary storage. The broken-link test uses its temporary directory as its repository root so it reaches the missing-file check. [Verifier](../verify_citations.py) · [Regression tests](../test_verify_citations.py)

## Bibliographic verification

Author, title, year, venue and page/DOI records were checked on publisher/article pages, original papers or author-hosted copies and bibliographic edition records on 2026-12-04. The manuscript is a targeted synthesis, not a systematic review. Links and exact entries are retained in manuscript §9.

Specific corrections retained in the paper: Bshary–Grutter 2006 image scoring is distinct from their 2005 punishment/partner-switching study; the Simard carbon-transfer account is paired with Karst–Jones–Hoeksema 2023 and its linked correction; the rat-release evidence is paired with Vasconcelos 2012 and Silberberg 2014 (online 2013); the 1995 Freeman/Spektrum first edition of The Major Transitions in Evolution is distinguished from the 1997 OUP edition; Wilson's observational evidence does not establish a universal male-infanticide rule or normative permission. The 20 references include empirical counter-evidence and the biodiversity stability debate.

## Round 2 paper-side checks

The [README](../README.md) gives the commands for the two strict citation modes, the optimized unittest suite, the independent Python AST check and `git diff --check`. The tests and both verifier modes use the Python standard library. The manuscript digest also identifies the local prospective protocol before data collection.

All five requested checks exited 0 on 4 December 2026. Both citation modes emitted the same line.

```json
{"bare_asserts": 0, "citations_verified": 36, "markdown_files_checked": 3, "mathlib_std3_anchors": 11, "python_optimize": true, "receipt_sha256": "68d3e1b039c176aac0c09e9ce5882aa236cdcc61698c1edb7f65f76e953f1616", "relative_links_checked": 71, "source_sha256": {"EvolutionaryWayCore": "e45b880e9e664de96249c6596267a913c8063acb8387a0a75485c4447ce6aeb4", "EvolutionaryWayDynamics": "397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34"}, "status": "passed", "verified_anchors": 36, "zero_axiom_anchors": 25}
```

The optimized unittest run produced the following output.

```text
test_audit_line_and_extra_column_rejected (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_audit_line_and_extra_column_rejected) ... ok
test_broken_relative_link (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_broken_relative_link) ... ok
test_duplicate_audit_id (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_duplicate_audit_id) ... ok
test_duplicate_manifest_id (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_duplicate_manifest_id) ... ok
test_equation_header (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_equation_header) ... ok
test_live_receipt_byte_tamper (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_live_receipt_byte_tamper) ... ok
test_live_strict_and_gate (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_live_strict_and_gate) ... ok
test_mismatched_manifest_receipt (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_mismatched_manifest_receipt) ... ok
test_nested_comments_strings_offsets (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_nested_comments_strings_offsets) ... ok
test_nested_let_header (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_nested_let_header) ... ok
test_nonexistent_source (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_nonexistent_source) ... ok
test_signature_line_axiom_and_name_tampers (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_signature_line_axiom_and_name_tampers) ... ok

----------------------------------------------------------------------
Ran 12 tests in 0.249s

OK
```

The independent AST walk printed `bare_asserts=0; files=2`. `git diff --check` emitted zero bytes. A supplemental run of the same 12 tests with a Python audit hook rejecting repository file writes and temporary-directory creation inside the repository also passed.

## Round 2 SHA-256 snapshot

| File | SHA-256 |
|---|---|
| `README.md` | `53ea02d85f545ac1cc5490b3c0ba5c985b34a42697a211604acabcdda3a2e20a` |
| `citations.json` | `2841e7e179eaef79fce502b7696822aa7ec8ce67667ec0d5dde43e2b38121262` |
| `paper-zh.md` | `2d84d2d25064fda4fd8afc07b8fe29d7d82549bb1ba600eb9e98aff59224ea26` |
| `test_verify_citations.py` | `443aed6131b14f716589040073c59d75662cb53b9a530c6d06374160ccaae349` |
| `verify_citations.py` | `24da0b7ef86c9c30941b3d30e6eca3f54aafc9fd8989ac6c4d9d41c169631281` |
| `evolutionary-way-verification.json` | `68d3e1b039c176aac0c09e9ce5882aa236cdcc61698c1edb7f65f76e953f1616` |
| `EvolutionaryWayCore.lean` | `e45b880e9e664de96249c6596267a913c8063acb8387a0a75485c4447ce6aeb4` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

The delivery records the byte hash of this completed audit log.
