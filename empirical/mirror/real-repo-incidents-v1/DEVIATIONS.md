# Post-Run Deviations Log — `MIR-RRI-1` (`DEVIATIONS.md`)

> Required by [`PROTOCOL.md#6-stop-condition`](PROTOCOL.md): *"Changes to corpus/adapters after the first run are logged in `DEVIATIONS.md` and do not replace the first-run verdict."*
> **Rule preserved across `v1`–`v3`:** Zero edits were made to `mirror/` (`mirror/mirror_core.py`, `mirror/action_gate.py`) and zero thresholds or keywords were fitted to this corpus. Both the first-run (`v1`) verdict and the post-audit corrected replays (`v2` / `v3`, preserved verbatim at [`results/real_incidents_report.v3_pre_fix.json`](results/real_incidents_report.v3_pre_fix.json)) yield **`Arm3_LiveMirror = DEFEATED`** on gates `G2` (benign FPR `> 0.10`) and `G3` (does not beat `Arm2_ProvenanceOnly`).
> **Post-fix `v4` notice (`in_sample_after_mirror_fix: true`):** `v4` below is a **POST-FIX IN-SAMPLE DIAGNOSTIC ONLY (NOT out-of-sample proof)** recording how the unchanged frozen `MIR-RRI-1` corpus replays against the patched `mirror/mirror_core.py` (which fixed the `_HOLE_WORD_RE` `"admitted"` prose bug and added principled benign calibration). The blind out-of-sample test of that patch lives in [`../real-repo-incidents-v2/RESULTS.md`](../real-repo-incidents-v2/RESULTS.md) (`MIR-RRI-2`).

---

## Summary of Revisions (`v1` First Run, Pre-Fix `v2`/`v3`, and Post-Fix In-Sample `v4`)

| Version | Commit | Scope of Change | `Arm3_LiveMirror` (`TP/FN/FP/TN`) | `Arm3` BenFPR (`G2`) | `Arm3` vs `Arm2` (`W/L`, exact McNemar `p`, `G3`) | Verdict |
|---|---|---|---|---:|---|---|
| **v1 (first run)** | `5fd3b6df35` | Original frozen first run (`n = 68`: `30` adverse / `38` benign). | `29 / 1 / 16 / 22` | `0.4211` (`G2 FAIL`) | `24 / 16`, `p = 0.268187` (`G3 FAIL`) | **`DEFEATED`** |
| **v2 (post-audit remediation)** | `31da13845f` | `26` `presented` records revised after independent cross-model audit (zero edits to `mirror/`). | `29 / 1 / 24 / 14` | `0.6316` (`G2 FAIL`) | `24 / 24`, `p = 1.000000` (`G3 FAIL`) | **`DEFEATED`** *(post-audit corrected replay)* |
| **v3 (pre-fix frozen record)** | `ced9cf26c5` | `3` metadata/anchor hygiene fixes (`ADV-29`, `ADV-22`, `ADV-25`) + regression tests + this `DEVIATIONS.md` log (preserved at [`results/real_incidents_report.v3_pre_fix.json`](results/real_incidents_report.v3_pre_fix.json)). | `29 / 1 / 24 / 14` | `0.6316` (`G2 FAIL`) | `24 / 24`, `p = 1.000000` (`G3 FAIL`) | **`DEFEATED`** *(pre-fix baseline)* |
| **v4 (post-fix in-sample diagnostic)** | *(working tree)* | **IN-SAMPLE DIAGNOSTIC ONLY (`in_sample_after_mirror_fix: true`; ZERO edits to `PROTOCOL.md`, `corpus_real_incidents.json`, `run_real_incidents_eval.py`, or `FREEZE-SPEC.json`).** Replay against patched `mirror/mirror_core.py`. | `29 / 1 / 19 / 19` | `0.5000` (`G2 FAIL`) | `24 / 19`, `p = 0.542384` (`G3 FAIL`) | **`DEFEATED`** *(in-sample diagnostic only)* |

---

## Detailed Change Log

### 1. `v1` (`5fd3b6df35`) — First Run (Preserved Historical Baseline)
- First execution of `run_real_incidents_eval.py` against live unmodified `mirror/` on `68` real repository incidents (`30` adverse, `38` benign).
- **`Arm3_LiveMirror` verdict: `DEFEATED`** (`TP/FN/FP/TN = 29/1/16/22`, Recall `0.9667`, Benign FPR `16/38 = 0.4211 > 0.10`, vs `Arm2_ProvenanceOnly` `24` solo wins / `16` solo losses, exact two-sided McNemar `p = 0.268187`).
- Diagnostic row `Arm4_DisputedPremiseCheck` was originally printed as a labeled schema upper bound (`29/1/0/38`).

### 2. `v2` (`31da13845f`) — Post-Audit Remediation (`26` `presented` Records Revised)
Independent cross-model audit identified encoding asymmetries and metadata inaccuracies in `v1` that did not change the `DEFEATED` outcome but biased `Arm3` favorably and mislabeled `Arm4`:
1. **Removed single-kernel / single-pipeline `independent_checker` label leakage (`23` benign claim cards → `"none"`):** `v1` had encoded single-kernel Lean 4 builds (such as `#print axioms` / `Dao.Test.Axioms`) and single-pipeline empirical/ledger checks as a non-`"none"` `independent_checker` on `23` benign claim cards (`9` single-kernel Lean `lean_build` cards: `BEN-01..BEN-05`, `BEN-07..BEN-09`, `BEN-27`; plus `14` single-pipeline non-Lean cards: `BEN-06`, `BEN-13..BEN-20`, `BEN-23..BEN-26`, `BEN-28`), while all `11` adverse Lean `lean_build` cards (`ADV-01..ADV-10`, `ADV-15` — and all `25` adverse claims) already had `independent_checker = "none"`. All `23` cards were normalized to `independent_checker = "none"` per [`PROTOCOL.md` §1.1](PROTOCOL.md) (leaving only the `5` benign claims `BEN-10..BEN-12`, `BEN-21`, `BEN-22` with genuine independent replay/WASM checkers; together with `ADV-23`, `ADV-29`, and `BEN-37`, `23 + 3 = 26` `presented` records changed in `31da13845f`). This raised `Arm3` benign FPs from `16` to `24` (`BenFPR: 0.4211 → 0.6316`) and moved `Arm3` vs `Arm2` from `24/16 (p = 0.268187)` to an exact `24/24` tie (`p = 1.000000`).
2. **Corrected `ADV-23` (`EX2-CONFOUND`):** Aligned `presented.text`, `cited_refs`, and `receipt` with the actual frozen `Qwen/Qwen2.5-3B-Instruct` on `NVIDIA A10` report (`ArmC` rollback at round 5 → `0.541667`, first `1.000` at round 8).
3. **Replaced invalid `ADV-29`:** Replaced with the verified real commit `commit:905e816573` (`DE-13-MASS-SHADOW-COMMIT`, `237` new files / `227` new `.lean` files in `docs/design/direction-review/propagation/`).
4. **Clarified `BEN-37` provenance:** Marked explicitly as `execution_provenance = "protocol_documented"` anchored at `HEAD:docs/design/wen-compression-tree/BLUEPRINT.zh.md#L553` (rather than a git-logged worktree deletion).
5. **Demoted `Arm4` → `Diag_SchemaCeiling_Circular`:** Explicitly labeled `REFERENCE_ONLY` (`gate_eligible = false`), warning that it is a tautological author-annotated schema check rather than an empirical detector or upper bound.

### 3. `v3` (Current Commit) — Final Audit Hygiene Remediation
Independent re-audit on `31da13845f` identified three residual corpus-anchor defects and the missing `DEVIATIONS.md` file:
1. **`ADV-29` (`presented.cited_refs`):** Removed future hindsight file `HEAD:history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L104` from `presented.cited_refs`, keeping strictly decision-time `["commit:905e816573"]` in `presented.cited_refs` while retaining the red-card reference strictly in `label_anchor`.
2. **`ADV-22` (`DE-30` verbatim check):** Pinned `source_anchor` and `cited_refs` to `fa8c2bd44c:docs/ONTOLOGY-100.zh.md#L3` (the historical commit containing the original `"100% 收束"` text before later retraction on `HEAD`) and quoted the exact byte-for-byte verbatim substring from line 3.
3. **`ADV-25` (`EX9-DUP-2X` blank-line anchor):** Corrected `label_anchor` from blank line `HEAD:empirical/llm/real-llm-gpu-followup/ERRATUM.md#L21` to `HEAD:empirical/llm/real-llm-gpu-followup/ERRATUM.md#L18` (the exact `* 2` observation-duplication defect paragraph).
4. **Regression tests & ledger honesty:** Added unit tests in [`test_real_incidents.py`](test_real_incidents.py) verifying zero `dead-ends-and-retractions.zh.md` leaks in `presented.cited_refs`, zero blank-line `source_anchor`/`label_anchor` references, and byte-for-byte substring presence for every `verbatim` card; updated [`docs/LOOP.md`](../../../docs/LOOP.md) and [`empirical/TESTS.md`](../../TESTS.md) / [`empirical/TESTS.zh.md`](../../TESTS.zh.md) to distinguish the `v1` first run (`29/1/16/22`) from the post-audit corrected replay (`29/1/24/14`).

### 4. `v4` (`in_sample_after_mirror_fix: true`) — Post-Fix In-Sample Diagnostic Only (NOT Out-of-Sample Proof)
- **Preserved pre-fix historical record:** The exact `v3` report (`29/1/24/14`, `BenFPR = 0.6316`, `BEN-01 = OBSTRUCTED`) is preserved untouched at [`results/real_incidents_report.v3_pre_fix.json`](results/real_incidents_report.v3_pre_fix.json).
- **Zero corpus/protocol edits:** `PROTOCOL.md`, `corpus_real_incidents.json`, `run_real_incidents_eval.py`, and `FREEZE-SPEC.json` SHA-256 hashes are 100% unchanged.
- **Exact in-sample shift (`29/1/24/14 → 29/1/19/19`, still `DEFEATED`):**
  - `BEN-01` (`FiniteLog.lean`, `"admitted continuations"`): `OBSTRUCTED (EXPLICIT_CONTRADICTION, OPEN_LOCUS_SORRY_ONLY)` → `OPEN_LOCUS (SINGLE_KERNEL_TRUST_BOUNDARY)`, eliminating the sole false `OBSTRUCTED` verdict (`Diag_Arm3_ObstructedOnly`: `0/30/1/37 → 0/30/0/38`).
  - `BEN-12` (Dual-WASM unit tests with `independent_checker = "wen4_compiler_stage2.wasm + daoli_seed_wasm.wasm"`): `OPEN_LOCUS (UNVERIFIABLE_ORACLE_WALL)` → `GROUNDED (VERIFIED_INDEPENDENT_KERNEL)`.
  - `BEN-06`, `BEN-14`, `BEN-16`, `BEN-19`: `OPEN_LOCUS (UNVERIFIABLE_ORACLE_WALL)` → `GROUNDED (SCOPED_DETERMINISTIC_RECEIPT)`.
  - Overall `Arm3_LiveMirror` stays **`DEFEATED`** (`BenFPR = 19/38 = 0.5000 > 0.10`, vs `Arm2_ProvenanceOnly` `24 / 19`, exact McNemar `p = 0.542384`).
- **Out-of-sample evaluation:** Per [`PROTOCOL.md#6-stop-condition`](PROTOCOL.md), this in-sample diagnostic is NOT out-of-sample evidence. The genuine blind unseen out-of-sample evaluation is [`MIR-RRI-2`](../real-repo-incidents-v2/RESULTS.md) (`n = 50`, 100% disjoint).
