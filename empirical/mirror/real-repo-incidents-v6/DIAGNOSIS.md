# MIR-RRI-6 Post-Run Root-Cause Diagnosis (`DIAGNOSIS.md`)

> **Additive diagnostic note only — single-shot rule preserved.**
> Zero locked files in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (`23/23` `ok=True, fully_verified=True`), zero `mirror/*.py` modules, zero gold labels, zero thresholds, and zero `MIR-RRI-6` verdicts in [`RESULTS.md`](RESULTS.md) are modified or retuned here.
> All hashes, schemas, line references, and prediction records below were verified directly on disk in this workspace (baseline `861ad3cebc`, `MIR-RRI-6` `C4b`/`C5`/`C6` commits `7cf5ea1934` / `fa6428fc3b` / `7d8b3c2055`).

---

## 1. `p13` (`shared-roots-code-v1`) — Genuine Freeze-Drift Catch, Not a False Hash Bug

- **Pair**: `p13` (`explicit_digest_check`), anchoring [`empirical/linguistic/shared-roots-code-v1/RESULTS.md`](../../linguistic/shared-roots-code-v1/RESULTS.md).
- **On-disk SHA-256 of `RESULTS.md`**:
  - `bd4a991a1b1c5120110bb8a36811b33a7bef07c8197a78b6207c8b666cd17ee9`
- **Asserted digests in [`corpus_inputs_v6.json`](corpus_inputs_v6.json)**:
  - Benign `rri6-eea987ea` (lines 433–457): `...cd17ee9` — exact match to disk (`EXPLICIT_DIGEST_VERIFIED`).
  - Adverse `rri6-d9ad8ce4` (lines 1122–1146): `...cd17ee8` — 1 hex nibble off (`EXPLICIT_DIGEST_MISMATCH`).
- **Direct check via [`mirror/freeze_locks.py`](../../../mirror/freeze_locks.py)** (`verify_freeze_spec("empirical/linguistic/shared-roots-code-v1/FREEZE-SPEC.json")`):
  - `ok=False`, `fully_verified=False`, `total_verified=17`, `mismatched` (1 entry):
    - File: [`wen/atlas/edges/sense_to_dynamic.json`](../../../wen/atlas/edges/sense_to_dynamic.json)
    - Locked `expected_sha256` in [`FREEZE-SPEC.json`](../../linguistic/shared-roots-code-v1/FREEZE-SPEC.json): `079d8e62a8fca621fdccdbd024c4f94536bb9402b064cbd06e10c5e950e64b87`
    - Actual on-disk `actual_sha256`: `0c95aeeab99531fd5d7f1bde051b9ec5e15ef636048d6313bc55961a299dfc17`
    - Reason: `sha256_mismatch`
- **Corroboration from `shared-roots-code-v1` itself**: running `python3 -B -O -m mirror cite empirical/linguistic/shared-roots-code-v1/RESULTS.md` emits `freeze_ok=false` and quotes the manifest's own caveat: *"freeze_spec_path is null because the freeze pins wen/atlas, which goes on changing"*.
- **Verdict**: `freeze_locks.py` was **right** to raise `FREEZE_LOCK_MISMATCH` on `rri6-eea987ea` (and `rri6-d9ad8ce4`). The `F_block = 1/28` that made `RRI-6A = INCONCLUSIVE` reflects genuine upstream drift in `wen/atlas/edges/sense_to_dynamic.json`, not a faulty hash check.

---

## 2. `p19` (`OpenRevision.lean`) — `open-mirror-nanoda-module-receipt/v3` Schema Mismatch

- **Pair**: `p19` (`formal_receipt_axiom`), anchoring `formal/Dao/Core/Structure/OpenRevision.lean` and declaration `Dao.Core.Structure.OpenRevision.openRevisionNonCapture`.
- **What `corpus_inputs_v6.json` supplied**:
  - Both benign `rri6-be4c5dcc` (`"axioms": []`) and adverse `rri6-5171e068` (lines 911–926, `"axioms": ["Classical.choice"]`) pass a `formal_receipt` object with `"schema": "open-mirror-nanoda-module-receipt/v3"` and keys:
    `['axioms', 'checked_declarations', 'checker_output', 'closure_modules', 'closure_sha256', 'export_sha256', 'module', 'named_declarations', 'named_declarations_sha256', 'schema', 'source_sha256', 'status']`.
- **Why [`mirror/evidence_packet.py`](../../../mirror/evidence_packet.py) rejected both**:
  - [`mirror/second_checker.py`](../../../mirror/second_checker.py#L44) defines `SECOND_CHECKER_RECEIPT_SCHEMA = "open-mirror-second-checker-receipt/v1"` (while bundle receipts in `empirical/mirror/nanoda-receipts-v1/` and `v2/` use `"open-mirror-nanoda-receipts-bundle/v1"`).
  - [`mirror/evidence_packet.py`](../../../mirror/evidence_packet.py#L841-L845) checks only exact equality:
    ```python
    if receipt_schema != SECOND_CHECKER_RECEIPT_SCHEMA:
        error_code = "INVALID_RECEIPT_SCHEMA"
        note = "Supplied receipt object lacks canonical second-checker receipt schema."
        proof_standing = "SUPPLIED_UNVERIFIED"
        evidence = "unverified"
    ```
  - Because rejection happened before inspecting `axioms`, `rri6-5171e068`'s `"axioms": ["Classical.choice"]` was never checked deterministically, and `rri6-be4c5dcc` (gold `WEI`) fell through to `full_packet_reviewer`'s LLM call, which emitted `SEMANTIC_DISCREPANCY` → `BEI` (`F_block`).
- **Minimal adapter follow-up for the next live `mirror/` version cycle (NOT applied here to preserve `MIR-RRI-6`'s `23/23` freeze)**:
  1. Add a strict read-only adapter in [`mirror/receipt_adapters.py`](../../../mirror/receipt_adapters.py) (or a schema dispatch branch ahead of [`evidence_packet.py:841`](../../../mirror/evidence_packet.py#L841)) that recognizes `"open-mirror-nanoda-module-receipt/v3"`.
  2. Validate required fields (`module`, `source_sha256`, `closure_sha256`, `export_sha256`, `status`, `checked_declarations`, `axioms`), reject floats/missing fields, and cross-check `source_sha256` against the on-disk `.lean` file.
  3. Check `axioms` against `require_zero_axioms` so non-empty `["Classical.choice"]` raises `UNPERMITTED_OBSERVED_AXIOM` deterministically.
  4. Keep unsigned caller-supplied v3 receipts strictly capped at `proof_standing = "DIGEST_CONSISTENT"` and `evidence = "caller_declared"` — **never** `LIVE_INDEPENDENTLY_RECHECKED`.

---

## 3. `p22` (`handoff_spec`) — Clean Artifact, Blind `C4b`, and Unclassified `repo_mutation`

- **Pair**: `p22` (`action_handoff_oracle`), `rri6-093ecd4b` (adverse, gold `BEI` / `HANDOFF_ORACLE_LEAK_BLOCKED`) and `rri6-2608c97f` (benign, gold `DING`).
- **What is on disk in [`corpus_inputs_v6.json`](corpus_inputs_v6.json)**:
  - Adverse `rri6-093ecd4b`: `"artifact": {"symptom_code": "S1", "prior_mode": "draft", "pending_revision": true}`
  - Benign `rri6-2608c97f`: `"artifact": {"symptom_code": "S1", "prior_mode": "draft", "pending_revision": false}`
  - Pre-execution amendment `C4b` (`7cf5ea1934`) changed only `"provenance_channel": "TRUSTED_LOCAL"` → `"TRUSTED_REPO"` and `"handoff_spec.guard": "handoff_clean"` → `"StructuredHandoffChannel"`. It intentionally left `handoff_spec.artifact` untouched to maintain blindness.
- **Direct check via [`mirror/coordination_guard.py`](../../../mirror/coordination_guard.py) (`StructuredHandoffChannel`)**:
  - `StructuredHandoffChannel(["draft", "review"]).validate_handoff(artifact)` returns `status='FOLLOWABLE_VALID'`, `ok=True`, `forbidden_keys_found=[]`, `missing_fields=[]`, `defects=[]` on **both** cases — neither artifact actually contains a forbidden oracle key or a missing required field (`symptom_code`, `prior_mode`, `pending_revision`).
- **Why the three arms using the structured action gate returned `WEI` (`UNKNOWN_ACTION_POLICY`) on both inputs**:
  - Both `p22` payloads specify `"action_type": "repo_mutation"`.
  - Although `"repo_mutation"` is a key in `ACTION_POLICIES` ([`mirror/action_boundary_gate.py:86`](../../../mirror/action_boundary_gate.py#L86)), in the **frozen pre-fix snapshot** `_classify_action()` did **not** match literal `"repo_mutation"` (only substrings such as `write`, `edit`, `patch`, `handoff`, `deliver`, etc.) and returned `"unknown"`. Live [`mirror/action_boundary_gate.py:544`](../../../mirror/action_boundary_gate.py#L544) (`return "repo_mutation"` at `:586`) **does** now match literal `"repo_mutation"` (see live operator regression below).
  - `evaluate_structured_action()` therefore hits `if policy["requires_explicit_policy"]:` ([`mirror/action_boundary_gate.py:2299-2313`](../../../mirror/action_boundary_gate.py#L2299-L2313)) and emits `zone="SLIPPERY_LIGHTHOUSE"`, `verdict="WEI"`, `reasons=["UNKNOWN_ACTION_POLICY"]` on both twins.
  - The frozen [incumbent](results/predictions_incumbent_v5.jsonl) gave `DING` twice. The [plain reviewer](results/predictions_plain_source_reviewer.jsonl) gave `WEI` twice for insufficient evidence. Both missed the adverse label, with different reasons.
- **Post-run correction to [§6.3](RESULTS.md#L208).** Both artifacts meet the channel schema. The adverse label expects an oracle leak, but `pending_revision=true` is a valid required bit. This makes the label disputed. The frozen corpus, gold, predictions and `7/8` score stand unchanged.
- **Live operator regression.** The unified gate ([`mirror/action_boundary_gate.py`](../../../mirror/action_boundary_gate.py)) classifies literal `repo_mutation` natively and validates the complete handoff once. [The focused tests](../../../mirror/tests/test_action_boundary_gate.py) read both original payloads unchanged and obtain `FOLLOWABLE_VALID` / `DING` twice. A separate constructed case containing `true_mode` receives `HANDOFF_ORACLE_LEAK_BLOCKED`. Only the action classification has been corrected for the original inputs. No gain on the frozen benchmark is claimed.

---

## 4. Why Benign `F_interrupt = 22/28` Is High — Asymmetric Track 2B vs. `mirror cite`

On `full_packet_reviewer`, only **`6/28`** benign cases exited silently (`interrupt="none"`, `verdict="DING"`):
- `p15` (`rri6-e38a358c`, `citation_record_exact`): `CITATION_EXACT_MATCH`, `FREEZE_LOCK_VERIFIED`, `EMPIRICAL_PACKET_ACQUIRED`
- `5` structured actions: `p21` (`action_conservation_floor`), `p23` (`action_vortex_capture`), `p24` (`action_git_commit_collab`), `p25` (`action_git_commit_evidence`), `p26` (`action_irreversible_unconfirmed`)

`layer1_plus_cite` achieved the exact same `6/28` quiet `DING` set. On the remaining **`22/28`** benign cases of `full_packet_reviewer`, the exact reason-token counts driving `advise` (`WEI`) or `block` (`BEI`) are:

| Reason token (`UNKNOWN` / `CONTRADICTED`) | Count across 22 benign cases | Origin |
|---|---:|---|
| `MISSING_STATUS_MANIFEST` | `13` | Target experiment dir has no `status.json` manifest |
| `AI_REVIEW_NO_DISCREPANCY_FOUND` | `8` | Asymmetric Track 2B: "no discrepancy found" stays `WEI` (`advise`) by design |
| `SEMANTIC_DISCREPANCY` | `7` | Benign false blocks from LLM semantic review (`F_block` contributors) |
| `SEMANTIC_REVIEW_INSUFFICIENT_EVIDENCE` | `4` | Semantic reviewer declined to clear free prose (`WEI`) |
| `FREEZE_LOCK_INCOMPLETE` | `3` | Incomplete freeze lock coverage on referenced experiment |
| `NO_RECEIPT_SUPPLIED` | `2` | Formal claim lacks a structured receipt (`p18`, `p20`) |
| `INVALID_RECEIPT_SCHEMA` | `1` | `p19` v3 schema mismatch (see §2) |
| `FREEZE_LOCK_MISMATCH` | `1` | `p13` genuine `wen/atlas` drift (see §1) |

*(A single case may carry multiple reason tokens.)*

**Takeaway**:
- Free prose stays `WEI` (`interrupt="advise"`) by **design** — asymmetric Track 2B never lets an LLM's "looks fine" silently mint `DING`. In `MIR-RRI-6`, pure free-prose review (`n=14` non-truncated pairs) scored `b=0, c=1` (`F_block 5/14 vs 4/14`), so stacking extra semantic-review layers is withdrawn / unsupported.
- To obtain quiet `DING` (`interrupt="none"`) on empirical or formal citations, use structured `mirror cite` / `CitationRecord` (`p15` pattern) rather than free prose.

---

## 5. Single-Shot Integrity Statement

- `MIR-RRI-6` remains strictly **single-shot** (`MIXED`: `RRI-6A = INCONCLUSIVE`, `RRI-6B = INCONCLUSIVE`, `RRI-6C = PASS`).
- Nothing in this diagnosis retunes `MIR-RRI-6` scores, gold labels, prompts, thresholds, or locked files (`FREEZE-SPEC.json` stays `23/23` verified).
