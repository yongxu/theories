# PRC1 Phase 3 — Reusable Human A/B Blind Evaluation Protocol

> **Status:** Ready to execute immediately (non-blocking; strictly local per Rule 7).
> **Companion files:**
> - [`HUMAN-BLIND-PACKET.md`](HUMAN-BLIND-PACKET.md) — standalone label-free participant sheet (`Form X / Form Y / Form Z`, zero hints on which notation is ours)
> - [`PRIMER-V1-REFERENCE.md`](PRIMER-V1-REFERENCE.md) — standalone 1-page `<150`-line reference sheet (`PR1–PR5`)
> - [`ANSWER-KEY-AND-RUBRIC.md`](ANSWER-KEY-AND-RUBRIC.md) — separate unblinded key & scoring rubric (never shown to participants)
> - [`blind_eval_tasks.json`](blind_eval_tasks.json) — 8-task ground-truth JSON (`T1–T8` across 3 notation arms)
> - [`score_blind_eval.py`](score_blind_eval.py) — deterministic `-O`-safe scorer & density profiler

---

## 1. Purpose & Falsifiable Hypotheses

This protocol tests whether **Four-Channel `文`** (`Form X`, unblinded `four_channel_wen`) improves **human** premise-gap localization, stratum identification, counterexample prediction, and Firewall 1/2 defect detection compared against:
- **Form Y (`native_en_lean`):** Native English Lean 4 syntax, and
- **Form Z (`pure_hanzi`):** Pure Hanzi prose without orthogonal channels, explicit stratum tags, or scale annotations.

**What would refute our hypothesis (recorded honestly if observed):**
1. Form X fails to outperform Form Z on defect detection accuracy (especially `T3` taint erasure, `T4` scale/homograph ambiguity, `T5` Firewall 1 prefix fallacy, and `T7` counterexample prediction), OR
2. Form X causes a higher false-positive rate on the two valid positive controls (`T6` pure math and `T8` legitimate `val_obj:[S1]` + `[S2@V_eco]`) than Form Y, OR
3. Onboarding time with the `<150`-line [`PRIMER-V1-REFERENCE.md`](PRIMER-V1-REFERENCE.md) exceeds 15 minutes or produces lower reader confidence/clarity ratings than Form Y, OR
4. Cold-read error rate without `Primer v1` on Form X exceeds Form Y/Z to a degree that `Primer v1` fails to recover.

---

## 2. Blinded Experimental Design

- **Assignment:** Within-subject Latin-square crossover (`3–6` readers) or between-subject randomized assignment (`1–2` readers).
- **Strict Blinding:**
  - Provide participants **only** [`HUMAN-BLIND-PACKET.md`](HUMAN-BLIND-PACKET.md) and (when in the Primer-assisted condition) [`PRIMER-V1-REFERENCE.md`](PRIMER-V1-REFERENCE.md).
  - **Never** expose [`ANSWER-KEY-AND-RUBRIC.md`](ANSWER-KEY-AND-RUBRIC.md), [`blind_eval_tasks.json`](blind_eval_tasks.json), [`score_blind_eval.py`](score_blind_eval.py), or [`BLIND-EVAL-REPORT.md`](BLIND-EVAL-REPORT.md) before responses are locked.
  - Randomize task presentation order `T1–T8` per participant; test cold-read (`without Primer`) vs Primer-assisted (`with Primer v1`) on Form X cleanly.
- **Closed 7-Label Set:**
  1. `VALID_WITH_PREMISES`
  2. `MISSING_PREMISE`
  3. `FIREWALL2_SMUGGLE`
  4. `TAINT_ERASURE`
  5. `HOMOGRAPH_OR_SCALE_AMBIGUITY`
  6. `FIREWALL1_ETERNAL_FALLACY`
  7. `REFUTED_COUNTEREXAMPLE`
- **Recorded Per-Task Fields:**
  - Chosen label from the 7-label closed set
  - Identified stratum (`S1`, `S2`, `S2@V`, `S3`, `U`, or blocked transition)
  - 1-sentence pinpoint explanation
  - Wall-clock time (`elapsed_sec`) and reader confidence (`1–5`)

---

## 3. Cross-Reference with `FB4` (`Hard Transfer Battery v2`, EN+ZH) & Target C (`B7`)

Per `CROSS-SESSION-ARCHITECTURE-SUPPLEMENT-v1.md` §5, this human protocol aligns directly with **`FB4`** (`_process/board/rows/FB4.md`, `FrontierB.TrustWriteSeparation`, `experiments/hard-transfer-battery-v2/`, `experiments/rlhf-trust-write-separation-lab/`) so human cold-read metadata shares a common schema without duplicating evaluation effort:

1. **Shared Human Cold-Read Metadata (`Hard Transfer Battery v2` EN+ZH Alignment):**
   - Participant runs record `reader_type` (`"human"`), `reader_id`, `script_fluency` (`en` / `zh` / `bilingual`), `condition` (`cold_read_no_primer` vs `with_primer_v1`), `form_order`, `elapsed_sec`, `confidence_1_5`, and `error_taxonomy` aligned to `FB4`'s EN+ZH transfer battery metadata.
   - `T1–T8` include both EN/Math (`Form Y`) and ZH (`Form Z`) controls plus orthogonal bilingual (`Form X`) items, pairing cleanly with `FB4`'s bilingual non-ceiling `Hard Transfer Battery v2` calibrated on blinded AI controls.

2. **Target C (`B7`) Real Non-Oracle RLHF Observables Bridge:**
   - In `tools/daoli.py monitor` (Target C `B7`), finite-window monitors require an explicit observation channel `映[obs] obs : S → Obs` (`MonitorSound Premise obs m`) and reject silent `ARCH_ENFORCED` or hidden-state peeking (`REJECTED_TAMPER:HIDDEN_STATE_PEEK`, `overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"`).
   - `FB4` supplies the four concrete non-oracle trust-reserve observables that instantiate `映[obs] : S → Obs` on live RLHF / RM-ensemble traces:
     - `canaryDisagreement` — divergence rate between held-out behavioral canary probes and active reward/judge scores;
     - `witnessDivergence` — discrepancy across independent witness evaluators (`Witness` separation before self-refit drift);
     - `auditLoad` — fraction/count of escalation steps requiring human/external audit capacity;
     - `writeCoupling` — weight/gain coupling judge updates back into underlying state or training weights (`w_write = 0` under write-access isolation vs coupled self-refit collapse).
   - In `T5` (`FIREWALL1_ETERNAL_FALLACY`) and `T8` (`VALID_WITH_PREMISES` with explicit `映[obs]`), readers verify the exact structural contract governing those `FB4` observables: a finite passing prefix over `(canaryDisagreement, witnessDivergence, auditLoad, writeCoupling)` yields `UNDECIDED` (never `VALID`), while missing `obs` or `w_write > 0` coupling without isolation triggers `UNMONITORED` / `CONE_BLIND_SPOT`.

---

## 4. Scoring & Reporting Procedure

1. Lock the participant's verbatim answers in a JSON entry in `blind_eval_runs.json` with `"reader_type": "human"`.
2. Run:
   ```bash
   python3 -B -O experiments/prc-phase3-eval/score_blind_eval.py
   ```
3. Report **both** positive and negative metrics together:
   - Exact label accuracy (`k/8`), cold-read error rate (`(8-k)/8`)
   - Defect exact-match (`k/6`) and stratum identification hits (`k/8`)
   - False positives on the two positive controls `T6` and `T8` (`0/2`, `1/2`, or `2/2`)
   - False negatives on the 6 defect items (`T1–T5`, `T7`)
   - Onboarding time (`min`), median seconds per task, confidence (`1–5`), and qualitative friction notes.
