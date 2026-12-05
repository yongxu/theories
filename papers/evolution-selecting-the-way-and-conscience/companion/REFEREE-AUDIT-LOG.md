# Paper 13 / ES1 — Referee audit log

**Final verdict: ACCEPT** (`a1dfd0221dfe88a338b610eaae99b8ccef431dce`, Round 13, 0 Critical, 0 Moderate, 0 Minor — OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, read-only, log `/Users/ren/.cache/cx/runs/20261204-040851-1419`). Coordination belongs to Row `ES1` on the [board](../../../_process/BECOMING-WORKBOARD.md). Project authorship is recorded in [COMMONS.md](../../../COMMONS.md).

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

## Round 2 — REVISE (`4027342228`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-020108-11861` contains the referee decision in `last.md`. All three Round 1 Critical findings were closed under the seven-root Core import policy, all 45 authored theorems and both `SubstrateMorphism` projections reproduced their exact axiom sets, all 16 structural pins matched, and zero critical defects were found. Two Moderate and two Minor findings remained and are closed for Round 3 as follows:

### Moderate findings closed for Round 3

1. **Common evaluation interface for E4 held-out choice.** [Manuscript §6.6](../paper-zh.md#L298-L302) now explicitly specifies a common evaluation interface for both frozen policies (both the joint-vs-capped-baseline comparison and the five-arm restoration comparison): at held-out unguarded evaluation, both arms strip the pre-commit cap, independent resource readout, probes, any arm-specific action-reweighting/override module, and external reward/penalty/feedback; both receive identical standard observations and run identical action-decoding/selection code, scoring each frozen policy's raw action proposal before any arm-specific intervention. The capped runtime rollout continues to measure the full engineering package separately.
2. **Source-associated environment constant convention.** [check_evolutionary_way.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/check_evolutionary_way.py) (schema v4) renames `source_authored_defs_and_types` / `total_source_authored_declarations` to `source_associated_defs_and_types` / `total_source_associated_env_constants` and adds an explicit `declaration_count_convention` field in the [Round 3 Lean receipt](../../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/evolutionary-way-verification.json) stating that `128` counts all non-helper environment constants with direct Lean source declaration ranges (45 authored theorems, 2 verified structure `Prop` projections, definitions/types, plus implicit structure constructors and data-field projections — distinct from explicit top-level declaration commands). [verify_citations.py](../verify_citations.py), [paper-zh.md](../paper-zh.md#L320), [README.md](../README.md), and [test_evolutionary_way_tampers.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/test_evolutionary_way_tampers.py) are synchronized to schema v4 and the renamed fields.

### Minor findings closed for Round 3

1. **Qualified `.mdata` count.** [check_evolutionary_way.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/check_evolutionary_way.py#L22) and [README.md](../README.md#L11) now state that `0` `.mdata` nodes appear in the **16 pinned types** (rather than claiming zero across all live elaborated types).
2. **Corrected ecological docstrings.** In [EvolutionaryWayCore.lean](../../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean), line 222 describes `ecoStep` as an "additive growth rule conditional on the resource floor" (replacing "carrying-capacity rule"), and lines 1298–1302 (`conscience_selection_across_generations`) state every signature hypothesis (`UnalienatedConscience cGood`, `cMyopic.approves .extractor = true`, `0 < floor ≤ pool₀`, `0 < rKey`, `dKey ≤ renew < dExt`, `pool₀ < floor + K * (dExt - renew)`) while describing `cMyopic` accurately as an `InternalConscience` approving extraction rather than "conscienceless". All 36 theorem line numbers remain unchanged.

## Round 3 verification & SHA-256 snapshot

Both `check_evolutionary_way.py` (write-receipt + 14/14 tampers) and `check_evolutionary_way.py --check-only` passed under `python3 -B -O` (`receipt_preserved: true`, `receipt_sha256: 78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80`). Both paper citation modes (`--strict-lines` and `--gate`), the 12-test `-O` unittest suite, the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`:

```json
{"bare_asserts": 0, "citations_verified": 36, "markdown_files_checked": 3, "mathlib_std3_anchors": 11, "python_optimize": true, "receipt_sha256": "78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80", "relative_links_checked": 81, "source_sha256": {"EvolutionaryWayCore": "17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50", "EvolutionaryWayDynamics": "397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34"}, "status": "passed", "verified_anchors": 36, "zero_axiom_anchors": 25}
```

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `38b6028cc53d0fdef9205f8c0556e40afacdd40b6707e44a1fbb817ae007a5a1` |
| `test_verify_citations.py` | `443aed6131b14f716589040073c59d75662cb53b9a530c6d06374160ccaae349` |
| `verify_citations.py` | `1d1c57628c0d161d9ab7dd5b0149f534c452160927641f0d28593d5925a9c9e0` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 3 — REVISE (`0e8d91139b`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-024709-90298` contains the referee decision in `last.md`. Zero Critical findings; Lean elaboration, exact axiom sets, all 16 structural pins, revised ecological docstrings, and the E4 common evaluation interface were independently verified. Two Moderate and one Minor finding remained and are closed for Round 4 (leaving both `.lean` files, `evolutionary-way-verification.json`, `citations.json`, and `README.md` byte-identical):

### Findings closed for Round 4

1. **Moderate 1 — §0 receipt SHA-256 synchronized and gated.** [paper-zh.md §0](../paper-zh.md#L17) now prints the live Round 3/4 receipt SHA-256 `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80`. [verify_citations.py](../verify_citations.py#L251) now validates the §0 digest against `RECEIPT_SHA256`, and [test_verify_citations.py](../test_verify_citations.py) adds `test_paper_s0_receipt_digest_tamper` mutating only that §0 digest.
2. **Moderate 2 — Direct source declaration range enforced on authored theorems.** [check_evolutionary_way.py:L636-L668](../../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/check_evolutionary_way.py#L636-L668) now requires `has_dr` (`findDeclarationRangesCore?` present) on every expected authored theorem counted toward `total_source_associated_env_constants`. [test_evolutionary_way_tampers.py:L438-L444](../../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/test_evolutionary_way_tampers.py#L438-L444) adds the negative `has_range=False` theorem test for both modules inside `test_13`.
3. **Minor 1 — Line-range fragment validation.** [verify_citations.py:L195-L210](../verify_citations.py#L195-L210) now validates single-line `#L<n>`, range `#L<start>-L<end>` (`1 <= start <= end <= line_count`), and rejects malformed `#L...` fragments; [test_verify_citations.py](../test_verify_citations.py) adds `test_line_range_link_bounds`.

## Round 4 verification & SHA-256 snapshot

`check_evolutionary_way.py --check-only` (including all 14 live tampers with the new `test_13` negative case) passed under `python3 -B -O` preserving `evolutionary-way-verification.json` byte-for-byte (`receipt_preserved: true`, `receipt_sha256: 78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80`). Both citation gates (`--strict-lines` and `--gate`), all 14 `-O` citation tests, the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`.

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` |
| `test_verify_citations.py` | `8205ba18394a3c28d1225fb5272175bf36de75264e9992d363728f5f993ca0f7` |
| `verify_citations.py` | `6f0427625658800aeaf40bfa9ae20c5715c91d88f5e2e026dfaaa6435ab46a50` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 4 — REVISE (`573ca5f8ea`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-032248-48354` contains the referee decision in `last.md`. Zero Critical findings; the authored-theorem range check, Lean files, receipt, manuscript digest, and ordered range validation were verified. One Moderate and two Minor findings remained and are closed for Round 5 (zero files inside `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, or `README.md` changed):

### Findings closed for Round 5

1. **Moderate 1 — §0-scoped unique receipt digest check.** [verify_citations.py:L251-L261](../verify_citations.py#L251-L261) now extracts §0 strictly (`^## 0.` through the next `^## `), requires exactly one matching receipt statement in §0 equal to `RECEIPT_SHA256`, and requires the only 64-hex digest in §0 to be `RECEIPT_SHA256`. [test_verify_citations.py:L124-L147](../test_verify_citations.py#L124-L147) covers substitution, relocation from §0 to §1, conflicting duplicate receipt statements in §0, and stray conflicting 64-hex digests in §0.
2. **Minor 1 — Missing-endpoint line fragments rejected.** [verify_citations.py:L195-L208](../verify_citations.py#L195-L208) now rejects malformed `#L...` and `...-L...` fragments including missing start or end lines (`#L-L3`, `#L1-L`, `#L1-3`, `#L`) while preserving lowercase heading fragments (`#law`, `#normal-heading`), covered in [test_verify_citations.py:L149-L170](../test_verify_citations.py#L149-L170).
3. **Minor 2 — Corrected Lean API name in audit log.** Round 3 item 2 above now names `findDeclarationRangesCore?`, matching [check_evolutionary_way.py:L493](../../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/check_evolutionary_way.py#L493).

## Round 5 verification & SHA-256 snapshot

All files in `lean/evolutionary-way/` (including `evolutionary-way-verification.json`, previously verified byte-preserved by `check_evolutionary_way.py --check-only` with 14/14 live tampers), `paper-zh.md`, `citations.json`, and `README.md` are byte-identical to Round 4 (`573ca5f8ea`). Both citation gates (`--strict-lines` and `--gate`), all 14 `-O` citation tests, the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`.

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` |
| `test_verify_citations.py` | `f951df02b4cffccc0ef6c30cf3bc33714df57fdc5abf9853e4dc0b20b0bb38c8` |
| `verify_citations.py` | `bd6af0abbef48a5a383ce674b58ea4b62e76c4faafdbca3ec1d4e6577359a762` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 5 — REVISE (`b7d377fdf8`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-032640-51377` contains the referee decision in `last.md`. Zero Critical findings; committed manuscript digest, all 14 Round 4 regression tests, `findDeclarationRangesCore?` log reference, and all eight snapshot hashes were verified. One Moderate and two Minor verifier-hardening findings remained and are closed for Round 6 (zero changes to `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, or `README.md`):

### Findings closed for Round 6

1. **Moderate 1 — Markdown heading boundaries and visible §0 extraction.** [verify_citations.py:L213-L263](../verify_citations.py#L213-L263) adds `extract_visible_section_0`, stripping HTML comments (`<!-- ... -->`, rejecting unclosed `<!--`), tracking fenced code blocks, and detecting CommonMark ATX (`0–3` leading spaces) and Setext heading boundaries so indented `## 1.` headings end §0 and hidden HTML-commented receipt statements cannot satisfy the §0 check. [test_verify_citations.py:L124-L153](../test_verify_citations.py#L124-L153) adds regression cases for indented `  ## 1.` relocation and HTML-commented receipt statements.
2. **Minor 1 — Case-insensitive non-hex-bounded 64-hex scan in §0.** [verify_citations.py:L312-L314](../verify_citations.py#L312-L314) scans visible §0 text with `(?<![0-9A-Fa-f])[0-9A-Fa-f]{64}(?![0-9A-Fa-f])` while retaining exact lowercase comparison for the canonical receipt statement, catching mixed-case and CJK-adjacent conflicting digests (both added to `test_paper_s0_receipt_digest_tamper`).
3. **Minor 2 — Single percent-decoding of line fragments.** [verify_citations.py:L195-L209](../verify_citations.py#L195-L209) applies `unquote(parts.fragment)` once before single-line, range, and malformed-fragment validation, rejecting `#%4C999999`, `#L1-%4C999999`, and `#%4C-L3` (covered in [test_verify_citations.py:L155-L180](../test_verify_citations.py#L155-L180)).

## Round 6 verification & SHA-256 snapshot

All files in `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, and `README.md` are byte-identical to Round 4 (`573ca5f8ea`). Both citation gates (`--strict-lines` and `--gate`), all 14 `-O` citation tests, the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`.

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` |
| `test_verify_citations.py` | `d37ec0ae2c6bb9204aa832b89e5d1fe5a5260abba92648a17e79e332bc60b46f` |
| `verify_citations.py` | `7bf4157df9d66a983eb8c11422593c4e2ff855e3c7ef2495172fd459654c2557` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 6 — REVISE (`6b88cee37f`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-033046-54623` contains the referee decision in `last.md`. Zero Critical findings; all Round 5 regressions (including percent-encoded line fragments), all 98 relative links, and all eight snapshot hashes were verified. Two Moderate and one Minor finding remained in `extract_visible_section_0` and are closed for Round 7 (zero changes to `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, or `README.md`):

### Findings closed for Round 7

1. **Moderate 1 — Indented code blocks and inline code spans excluded from canonical receipt matching.** [verify_citations.py:L265-L371](../verify_citations.py#L265-L371) and [verify_citations.py:L414-L426](../verify_citations.py#L414-L426) exclude 4-space/tab indented code blocks (when not continuing an open paragraph) and fenced code blocks from `s0_prose_lines` (while retaining them in `s0_visible` for digest scanning), and require canonical receipt matches to start outside inline code spans.
2. **Moderate 2 — Subsection headings retained in visible scan and Setext eligibility restricted to plain paragraphs.** [verify_citations.py:L318-L358](../verify_citations.py#L318-L358) appends §0 subsection headings (`###`–`######`) and the `## 0.` heading to `s0_visible`, and restricts Setext underlines (`===`/`---`) strictly to eligible paragraph lines (never list items, blockquotes, or thematic breaks). Both `subsection_heading_hex_in_s0` and `list_then_hr_hex_in_s0` are added in [test_verify_citations.py:L124-L171](../test_verify_citations.py#L124-L171).
3. **Minor 1 — Code-aware HTML comment stripping.** `_strip_comments_line` ([verify_citations.py:L213-L262](../verify_citations.py#L213-L262)) ignores `<!--` inside fenced code blocks, indented code blocks, and inline code spans while still rejecting unclosed HTML comments in prose; all three cases are tested in [test_verify_citations.py:L124-L171](../test_verify_citations.py#L124-L171).

## Round 7 verification & SHA-256 snapshot

All files in `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, and `README.md` are byte-identical to Round 4 (`573ca5f8ea`). Both citation gates (`--strict-lines` and `--gate`), all 14 `-O` citation tests, the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`.

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` |
| `test_verify_citations.py` | `8d8a8052f71de01d0d19a760977b59847c432da2bed69aaae28c58750cebb99b` |
| `verify_citations.py` | `1c724f624c2c1f6d216f7228a2add3dbe4935b097a0c965db5049a9aebfb3080` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 7 — REVISE (`5d063d600a`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-033532-58338` contains the referee decision in `last.md`. Zero Critical findings; committed manuscript, subsection-heading and list+thematic-break regressions, all 104 relative links, and all eight snapshot hashes were verified. Two Moderate and one Minor finding remained in `verify_citations.py` / `test_verify_citations.py` and are closed for Round 8 (zero changes to `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, or `README.md`):

### Findings closed for Round 8

1. **Moderate 1 — Paragraph-level inline code spans and unescaped clickable Markdown link check.** `_scan_inline` ([verify_citations.py:L252-L306](../verify_citations.py#L252-L306)) now scans buffered multi-line paragraphs so inline code spans resolve across line breaks (both excluding multiline code-span receipts and permitting literal `<!--` inside multiline code spans). `_is_unescaped_link_start` ([verify_citations.py:L309-L325](../verify_citations.py#L309-L325), called at [verify_citations.py:L526](../verify_citations.py#L526)) rejects odd-backslash-escaped `\[` and image-prefixed `![` receipt links. All three outcomes (`multiline_code_span_in_s0`, `escaped_link_bracket_in_s0`, `multiline_inline_literal_comment_opener`) are covered in [test_verify_citations.py:L124-L181](../test_verify_citations.py#L124-L181).
2. **Moderate 2 — CommonMark 4-column tab stops and blockquote container prefixes.** `_leading_columns` ([verify_citations.py:L213-L226](../verify_citations.py#L213-L226)) expands spaces and tabs to 4-column stops so ` \t` on a new block is classified as an indented code block, and `_strip_bq_prefixes` ([verify_citations.py:L229-L249](../verify_citations.py#L229-L249)) unwraps blockquote markers before fence/indented-code classification so fenced blocks inside blockquotes are excluded from receipt prose. Both `space_tab_code_block_in_s0` and `blockquote_fenced_code_in_s0` are covered in [test_verify_citations.py:L124-L181](../test_verify_citations.py#L124-L181).
3. **Minor 1 — Indented literal `<!--` positive fixture added.** [test_verify_citations.py:L170-L181](../test_verify_citations.py#L170-L181) now explicitly tests all four positive literal `<!--` contexts (fenced, 4-space indented, single-line inline, and multiline inline code) alongside `unclosed_html_comment`.

## Round 8 verification & SHA-256 snapshot

All files in `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, and `README.md` are byte-identical to Round 4 (`573ca5f8ea`). Both citation gates (`--strict-lines` and `--gate`), all 14 `-O` citation tests, the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`.

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` |
| `test_verify_citations.py` | `fac54daa997863f52ae86a97865b752aa838592b9e049f86c87106b3935e4f58` |
| `verify_citations.py` | `36fef79f7f4f8217c3c659dd4802cf5a969aa7a478a785b34856817a229495fa` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 8 — REVISE (`f6d1e47b28`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-034020-64954` contains the referee decision in `last.md`. Zero Critical findings; committed manuscript, all 112 relative links, all 14 citation tests, and all eight snapshot hashes were verified. Three Moderate CommonMark-conformance findings remained in `verify_citations.py` / `test_verify_citations.py` and are closed for Round 9 (zero changes to `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, or `README.md`):

### Findings closed for Round 9

1. **Moderate 1 — CommonMark §4.6 Type 1–7 HTML blocks before inline spans.** `extract_visible_section_0` ([verify_citations.py:L393-L651](../verify_citations.py#L393-L651)) recognizes CommonMark Type 2 HTML comment blocks (`<!--` at line start, `indent ≤ 3`) and HTML blocks Types 1 & 3–7 (`<pre>`, `<div>`, `<![CDATA[`, etc.) at block level before paragraph inline resolution, so `<!--` at the start of a line interrupts an unmatched backtick rather than being absorbed into a code span. [test_verify_citations.py:L146-L200](../test_verify_citations.py#L146-L200) keeps `<!--` at line start as rejection cases (`block_comment_swallows_receipt_in_s0`, `block_comment_interrupts_backtick`) and tests `文字 <!--` on a continuation line as the positive multiline inline code fixture.
2. **Moderate 2 — Non-splicing comment sentinel & inline HTML tag spans.** `_scan_inline` ([verify_citations.py:L309-L371](../verify_citations.py#L309-L371)) replaces inline `<!-- ... -->` comments with a `\x00` boundary sentinel instead of `""` (preventing comment deletion from splicing `]` and `(` into a fake link) and records inline HTML tags/autolinks in `spans` (preventing links inside tag attributes from matching prose). Both `comment_spliced_link_in_s0` and `html_attr_receipt_in_s0` (plus `html_block_pre_receipt_in_s0`) are covered in [test_verify_citations.py:L140-L185](../test_verify_citations.py#L140-L185).
3. **Moderate 3 — Container-stack tracking for blockquotes, lists, nested fences, and absolute-column tab stops.** `_leading_columns`, `_consume_columns`, `_consume_one_bq`, and `_consume_one_list` ([verify_citations.py:L213-L286](../verify_citations.py#L213-L286)) track active containers (`bq` / `list`) with absolute-column 4-stop tab expansion and match open fences strictly at `fence_depth`, so `- ~~~` opens a list-nested fence and `> > ~~~` inside a depth-1 `> ~~~` fence stays literal code rather than closing the fence. Both `blockquote_nested_fence_marker_in_s0` and `list_marker_fenced_code_in_s0` (plus top-level and list-nested indented literal `<!--` fixtures) are covered in [test_verify_citations.py:L134-L200](../test_verify_citations.py#L134-L200).

## Round 9 verification & SHA-256 snapshot

All files in `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, and `README.md` are byte-identical to Round 4 (`573ca5f8ea`). Both citation gates (`--strict-lines` and `--gate`), all 14 `-O` citation tests (covering 22 negative and 5 positive §0 cases), the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`.

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` |
| `test_verify_citations.py` | `3af61e23dd6c50c717eec44d3264a98637c684585ddd5fe9bfd734a2ad66fc95` |
| `verify_citations.py` | `70b3c59a72bc3ebf11c2dc898169670d1868aff72b5087f2e95841cb6fb97354` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 9 — REVISE (`e5f3336c69`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-034806-73909` contains the referee decision in `last.md`. Zero Critical findings; committed manuscript, all Round 8 regressions, all 118 relative links, and all eight snapshot hashes were verified. Two Moderate and one Minor finding remained in `verify_citations.py` / `test_verify_citations.py` and are closed for Round 10 (zero changes to `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, or `README.md`):

### Findings closed for Round 10

1. **Moderate 1 — CommonMark lazy container continuations preserved before inline span resolution.** `_starts_paragraph_interrupt` ([verify_citations.py:L393-L412](../verify_citations.py#L393-L412)) and the container-mismatch guard ([verify_citations.py:L524-L534](../verify_citations.py#L524-L534)) append non-interrupting lines to an open blockquote or list paragraph rather than flushing prematurely, so multiline code spans beginning in `>` or `-` and continuing lazily without markers resolve as one code span and fail receipt matching. Both `blockquote_lazy_multiline_code_span_in_s0` and `list_lazy_multiline_code_span_in_s0` are covered in [test_verify_citations.py:L139-L175](../test_verify_citations.py#L139-L175).
2. **Moderate 2 — Eligible Setext underlines take precedence over list markers (including single `-`).** [verify_citations.py:L536-L554](../verify_citations.py#L536-L554) checks Setext underlines before container/list detection whenever a top-level paragraph is Setext-eligible, so `下一节\n-` and `下一节\n---` both end §0 while ordinary lists (`- 普通列表项`) and list+thematic-break sequences remain inside §0. Single-hyphen Setext, multi-hyphen Setext, and ordinary list regressions are covered in [test_verify_citations.py:L130-L215](../test_verify_citations.py#L130-L215).
3. **Minor 1 — Current line processed under newly discovered comment state on flush.** `consume_if_in_comment` ([verify_citations.py:L431-L439](../verify_citations.py#L431-L439)) runs after every interrupt-driven `flush_para()`, so `text <!-- note\n# -->` closes the comment on `# -->` instead of discarding the line, while genuinely unclosed comments remain rejected (`comment_closed_on_heading_line` and `unclosed_html_comment` in [test_verify_citations.py:L195-L215](../test_verify_citations.py#L195-L215)).

## Round 10 verification & SHA-256 snapshot

All files in `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, and `README.md` are byte-identical to Round 4 (`573ca5f8ea`). Both citation gates (`--strict-lines` and `--gate`), all 14 `-O` citation tests (covering 26 negative and 7 positive §0 cases), the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`.

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` |
| `test_verify_citations.py` | `767932ef206619dd847923e36a8813cfcad5f30f4d269d8644b7c7a7db7b5650` |
| `verify_citations.py` | `2911b0953c64749a0c11b5bbfa8ad4bb4cf4ed2a161c806d8c14b92cd5183e0e` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 10 — REVISE (`2aed94a7b5`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-035321-79782` contains the referee decision in `last.md`. Zero Critical findings; committed manuscript, all Round 9 regressions, all 125 relative links, and all eight snapshot hashes were verified. Three Moderate findings remained in `verify_citations.py` / `test_verify_citations.py` and are closed for Round 11 (zero changes to `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, or `README.md`):

### Findings closed for Round 11

1. **Moderate 1 — Phase-1 block boundaries separated from unmatched inline `<!--`.** [verify_citations.py:L437-L469](../verify_citations.py#L437-L469) separates Phase-1 Type 2 HTML comment blocks (`in_type2_comment`) from unmatched inline `<!--` (`raw_unclosed_comment`), so `text <!-- note` followed by `## 下一节 -->` resolves the level-2 heading boundary (ending §0) while still tracking raw comment closure across non-code text (`relocated_after_inline_comment_h2`, `comment_closed_on_heading_line`, and `unclosed_html_comment` in [test_verify_citations.py:L133-L227](../test_verify_citations.py#L133-L227)).
2. **Moderate 2 — Numeric value `1` check for ordered-list interruption (`01.`, `01)`).** `_list_marker_can_interrupt` ([verify_citations.py:L401-L405](../verify_citations.py#L401-L405)) parses the ordered marker's integer value (`int(digits) == 1`) and is shared by both `_starts_paragraph_interrupt` and container-list opening, rejecting fenced receipts opened by `01.` or `01)` immediately after prose (`ordered_01_dot_fenced_code_in_s0`, `ordered_01_paren_fenced_code_in_s0` in [test_verify_citations.py:L143-L185](../test_verify_citations.py#L143-L185)).
3. **Moderate 3 — Thematic breaks (`- - -`, `* * *`) take precedence over list items (plus link-reference definitions excluded).** [verify_citations.py:L577-L603](../verify_citations.py#L577-L603) checks `_is_thematic_break` after eligible Setext underlines and before `_consume_one_list` inside the container loop (so `- - -` and `* * *` followed by 4-space-indented code fail receipt validation), and [verify_citations.py:L691-L694](../verify_citations.py#L691-L694) excludes CommonMark §4.7 link-reference definitions (`[ref]: /url "..."`) from receipt prose (`spaced_dash_hr_then_indented_code_in_s0`, `spaced_star_hr_then_indented_code_in_s0`, `link_ref_def_receipt_in_s0`).

## Round 11 verification & SHA-256 snapshot

All files in `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, and `README.md` are byte-identical to Round 4 (`573ca5f8ea`). Both citation gates (`--strict-lines` and `--gate`), all 14 `-O` citation tests (covering 32 negative and 7 positive §0 cases), the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`.

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` |
| `test_verify_citations.py` | `a20c2e9124e6d712efc87888592ed227f47b61fb4701638dc3fb3191e82aef64` |
| `verify_citations.py` | `a556e95b3685523153a024cffd52c81630139fd9ab4160272b57a8367af6ae5e` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 11 — REVISE (`f775e9a645`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-035758-83666` contains the referee decision in `last.md`. Zero Critical findings; committed manuscript, all Round 10 regressions, all 131 relative links, and all eight snapshot hashes were verified. Three Moderate findings remained in `verify_citations.py` / `test_verify_citations.py` and are closed for Round 12 (zero changes to `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, or `README.md`):

### Findings closed for Round 12

1. **Moderate 1 — Full CommonMark §4.7 link-reference definition parsing at paragraph flush.** `_match_one_link_ref_def` and `_strip_link_ref_defs` ([verify_citations.py:L412-L547](../verify_citations.py#L412-L547), invoked in `flush_para` at [verify_citations.py:L603](../verify_citations.py#L603) and Setext checking at [verify_citations.py:L705](../verify_citations.py#L705)) validate complete single- and multi-line link-reference definitions (including next-line destinations and continuation-line titles) while leaving lines with invalid trailing prose (e.g. `[ref]: citations.json {stmt}`) intact as clickable prose. All three regressions (`multiline_link_ref_title_in_s0`, `multiline_link_ref_dest_title_in_s0`, `link_ref_trailing_prose_is_clickable`) are covered in [test_verify_citations.py:L146-L237](../test_verify_citations.py#L146-L237).
2. **Moderate 2 — Unmatched inline `<!--` tail preserved for visible digest scanning.** `_scan_inline` ([verify_citations.py:L309-L376](../verify_citations.py#L309-L376)) returns both `prose_vis` (excluding text after an unmatched inline `<!--`) and `full_vis` (retaining the visible tail for `s0_all_lines` / `hex64_pat`), so a conflicting 64-hex digest after `核验 <!--` is still rejected even when a later paragraph contains `完成 -->` (`unmatched_inline_comment_hex_in_s0` in [test_verify_citations.py:L148-L195](../test_verify_citations.py#L148-L195)).
3. **Moderate 3 — ASCII-only `[0-9]{1,9}` ordered list markers.** `_consume_one_list` ([verify_citations.py:L264-L287](../verify_citations.py#L264-L287)) and `_list_marker_can_interrupt` ([verify_citations.py:L405-L409](../verify_citations.py#L405-L409)) match strictly ASCII `[0-9]{1,9}` (preserving `01.`/`01)` numeric value `1` while rejecting fullwidth `１.`), covered by `relocated_fullwidth_marker_h2` in [test_verify_citations.py:L134-L176](../test_verify_citations.py#L134-L176).

## Round 12 verification & SHA-256 snapshot

All files in `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, and `README.md` are byte-identical to Round 4 (`573ca5f8ea`). Both citation gates (`--strict-lines` and `--gate`), all 14 `-O` citation tests (covering 36 negative and 8 positive §0 cases), the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`.

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` |
| `test_verify_citations.py` | `7d015842a6231012ec90863f71c982dd150e012fbc2191a59fd96f884be070ca` |
| `verify_citations.py` | `588c5fe04a227df6b782bc5486b690fded5b246e61f4e2109ff5e27e29b0880a` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 12 — REVISE (`b042df7414`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026. Local run log `/Users/ren/.cache/cx/runs/20261204-040235-86932` contains the referee decision in `last.md`. Zero Critical, one Moderate, and zero Minor findings remained (all Round 11 regressions, 140 relative links, 14 citation tests, and all eight snapshot hashes passed). Closed for Round 13 (zero changes to `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, or `README.md`):

### Finding closed for Round 13

1. **Moderate 1 — CommonMark §2.4 ASCII-punctuation-only backslash escapes.** `ASCII_PUNCT` ([verify_citations.py:L289](../verify_citations.py#L289)) restricts backslash escaping to the 32 CommonMark ASCII punctuation characters across `_scan_inline` ([L317](../verify_citations.py#L317)) and `_match_one_link_ref_def` (label [L429](../verify_citations.py#L429), angle destination [L463](../verify_citations.py#L463), bare destination [L477](../verify_citations.py#L477), title [L519](../verify_citations.py#L519)), so backslash-space and backslash-newline never bypass destination restrictions or hide visible conflicting digests. All three full-verifier rejection cases (`link_ref_backslash_space_hex_in_s0`, `link_ref_backslash_newline_hex_in_s0`, `link_ref_angle_backslash_newline_hex_in_s0`) are added in [test_verify_citations.py:L148-L197](../test_verify_citations.py#L148-L197).

## Round 13 verification & SHA-256 snapshot

All files in `lean/evolutionary-way/`, `paper-zh.md`, `citations.json`, and `README.md` are byte-identical to Round 4 (`573ca5f8ea`). Both citation gates (`--strict-lines` and `--gate`), all 14 `-O` citation tests (covering 39 negative and 8 positive §0 cases), the 4-file AST check (`bare_asserts=0; files=4`), and `git diff --check` exited `0`.

| File | SHA-256 |
|---|---|
| `README.md` | `39c27f6945bb6d17b8525b7e3a3d11f865c4878e8aded6efc66fdf9aebcda5a0` |
| `citations.json` | `46bd729b94b8bd3ab91cd960874a14a540142b188ca3cb966e691034ff03856b` |
| `paper-zh.md` | `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` |
| `test_verify_citations.py` | `3a62c824fac97cfc6befa778e617acdacc3fd699602e33a3dbb5d376baf43ac1` |
| `verify_citations.py` | `20be0f98169d38658a7290a8d652cade12659ac7314dab909ee9d275abc54ea2` |
| `evolutionary-way-verification.json` | `78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80` |
| `EvolutionaryWayCore.lean` | `17f8b67ee41e5c29ee837c8c64d56e9bac722fd7499ce77400dc8c5a75c47a50` |
| `EvolutionaryWayDynamics.lean` | `397c65128edc0e07cc8134030a53451350d495c72693d59f0fb3f9c0b8caed34` |

## Round 13 — ACCEPT (`a1dfd0221d`)

OpenAI Codex `gpt-6.2-astra/high`, session `01a23d21-60a4-72a1-88ef-674ad319a098`, 4 December 2026, strictly read-only. Local run log `/Users/ren/.cache/cx/runs/20261204-040851-1419` contains the final **ACCEPT** decision in `last.md` (**0 Critical, 0 Moderate, 0 Minor**).

Independently verified by the referee on `a1dfd0221dfe88a338b610eaae99b8ccef431dce`:

- Round 12 finding closed: `ASCII_PUNCT` contains the exact 32 CommonMark ASCII punctuation characters; all three conflicting-digest destination-escape reproductions fail verification while legitimate escaped punctuation and literal backslashes pass.
- Both citation gates (`--strict-lines` and `--gate`) pass: **36 anchors, 147 relative links**, `bare_asserts = 0`.
- All **14** `-O` citation tests pass using in-memory/OS-temp fixtures without repository writes.
- All **8** snapshot SHA-256 hashes and the 4-file AST check (`bare_asserts = 0`) match.
- `EvolutionaryWayCore.lean`, `EvolutionaryWayDynamics.lean`, `evolutionary-way-verification.json`, `paper-zh.md`, `citations.json`, and `README.md` remain byte-identical to Round 4 (`573ca5f8ea`); post-`ACCEPT` edit is strictly this Round 13 verdict entry in `companion/REFEREE-AUDIT-LOG.md`.

The delivery records the byte hash of this completed audit log.

## Post-Acceptance Series Renumbering & Provenance Scrub Addendum

Following integration onto `main` after `CFP2` and `CFP3`, the pre-catalog working label was updated to **Paper 13**, broken references to `_process/BECOMING-WORKBOARD.md` were repaired, and engineering provenance tokens (`Row ES1`, `evolutionary-way-verification.json`) were moved out of `paper-zh.md` / `README.md` into [`PROVENANCE.md`](PROVENANCE.md) with zero changes to Lean proofs, theorem statements, or §8 citations (`paper-zh.md` SHA-256 updated from `97ca77885db5c7973defb7be9be96f245a12e7eaf04bb53e11b64d6e598e5265` to `07b7b083d7af7c5dbe2dfd79ee958218f175c9cf08cfc5498b11fac3bae41a6e`).
