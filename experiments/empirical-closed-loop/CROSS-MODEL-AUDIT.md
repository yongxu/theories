# Cross-Model Audit Record: Hardcore Empirical Closed Loop

*AI-written audit synthesis (25 November 2026), branch `empirical-closed-loop-2026-11-25` in `.claude/worktrees/empirical-closed-loop` (`main` `/Users/ren/theories` untouched).*

---

## 1. Reviewers & Scope

- **OpenAI Codex CLI (`cx -m astra -e high`, `gpt-6.2-astra/high`, read-only):**
  - Pre-run audit (`01a2128c...`): audited frozen design, `trajectory_audit.py` manifest coverage, pre-`TRUNCATE` WAL sizing, reader parity, and LA2/LA4 controls before Batch 1 executed.
  - Post-Batch-2 Rounds 1–11 (continuing session `01a212c1-0feb-79c3-b414-6843123ebe4d`): adversarial read-only code & verifier attacks across `computed_ledger.py`, `bridge_*.py`, `independent_checks.py`, `lean/EmpiricalLoopCracks.lean`, and saved result JSONs.
- **Anthropic Claude Code CLI (`claude -p --model opus --permission-mode plan`, read-only):**
  - Pre-run audit (`--effort high`): co-reviewed Batch 1 protocol, SQLite WAL contention mechanics, and Bridge 1–3 designs prior to freeze.
  - Round-1 audit (`--effort high`): reviewed Batch 2 results, `EmpiricalLoopCracks.lean` theorem rigor (flagging `distNat_tri` / naturals dedup and trivial `h_traj` hypotheses), `CRACK-REPORT.md`, and `RESULTS.md`.
  - Round-2 check (`--effort medium`): returned **`PASS`** on commit `317f6abc2` (noting only the minor Lean header comment subsequently aligned in `f843f4f4c`).

---

## 2. Two-Layer Verification Architecture

To prevent circular self-certification without falling into brittle heuristics inside an in-process Python API:

| Layer | File | Enforced Contract | Boundary Stated Plainly |
|---|---|---|---|
| **Layer 1 (In-process Data Ledger)** | `computed_ledger.py` | Rejects manual bucket assignments; executes predicates live over unique non-empty `Mapping` records paired with schema-compatible planted negative controls; reconciles denominators; enforces failure/fiber-split precedence; validates `FiberWitnessPair` against `source_records` and premise `observer_grain`. | An in-process library cannot verify that Python dicts or callables constructed in memory came from an authentic disk corpus. |
| **Layer 2 (Zero-Circularity Out-of-Band Audit)** | `independent_checks.py` | Pure stdlib only (no imports from `computed_ledger`, `guarded_alignment`, or `bridge_*.py`). Replays prospective 60-tick SQLite WAL traces against pinned cohort manifests (`batch1`/`batch2`/`pilot`) and authenticates Bridges 1–3 ledgers directly against raw on-disk corpora (`replay-results.json`, `runs.json`, `calls.jsonl`, `runs/*.json`, `VERDICTS.json`), including canonical specs, `G0`/`G1`/`G2` projections, raw KT/bounded-mean/dyadic-mixture e-values & log-e values, `ARCH_ENFORCED` backing, full `P1..P6` frozen verdicts, L1 cell-mass envelopes, and LA4 `sample_refuted_seed` witnesses. | Reads saved bridge JSONs and raw disk corpora; two optional-section omission checks raised in Astra Round 11 remain documented below. |

---

## 3. Audit Trail & Commits (Chronological)

| Commit | Trigger / Audit Round | Key Findings Closed |
|---|---|---|
| `c03329d62` | User directive | Recorded Ren's 2026-11-25 verbatim directive in `sources/`. |
| `1e6f940bd` | Astra + Opus Pre-run | Anchored Batch 1 protocol, pinned `trajectory_audit.py` SHA-256, fixed pre-`TRUNCATE` WAL sampling, reader parity, and LA2/LA4 controls prior to Batch 1 run. |
| `5c41eed5d` | Execution | Recorded Bridges 1–3, Batch 1 (`1001..1040`), and failures-first `CRACK-REPORT.md`. |
| `2e7347479` | Execution | Added `ville_actuation_aware_v2`, LA4 `v2_control_differenced_diagnostics`, `EmpiricalLoopCracks.lean`, and Batch 2 freeze. |
| `5a0592a9d` | Execution | Recorded held-out Batch 2 (`2001..2040`), `-O` unit tests, and `RESULTS.md`. |
| `317f6abc2` | Astra + Opus Round 1 | Closed trace 60-tick / timestamp state-machine replay holes, `StructuralCheckEvidence` conflict precedence, LA4 `planted_control_caught`, Lean helper dedup & constructive bounded-growth proofs, `CRACK-REPORT.md`/`RESULTS.md` wording fixes, and board Row `ECL` claim. (**Claude Opus Round-2 `PASS` on `317f6abc2`.**) |
| `f843f4f4c` | Astra Round 2 | Auto-loaded freeze manifests for `batch1`/`batch2`, pinned 60/165000/3/4096 protocol fields & deterministic arrival/reader schedules against cross-seed arm swaps, rejected bare booleans and unreconciled `total_count`, required live `source_records` lookup, updated LA2/LA4 JSON wording, and updated Lean header comment. |
| `e81b33b96` | Astra Round 3 | Enforced `mode in ("pilot","batch1","batch2")` allowlist + canonical cohort mapping, required unique structured `Mapping` records & non-builtin predicates, matched `FiberSplitEvidence.observer_grain` to premise `observer_grain`, and aligned `bridge_la2.py`/`bridge_la4.py` docstrings. |
| `77ef46a1f` | Astra Round 4 | Fixed AgentDojo G2-separable fallback to wrap cells as `Mapping` dicts (`bridge_agentdojo.py`), documented the Layer-1/Layer-2 boundary (`computed_ledger.py`), and added standalone AgentDojo/LA2/LA4 ledger audits (`independent_checks.py`). |
| `7101da306` | Astra Round 5 | Pinned canonical `premise_id -> (observer_grain, statement, lean_ref)` mappings, reconciled missing-receipt counts, supported legitimate `ARCH_ENFORCED` on complete G2-separable subsets, and verified all 18 `P1..P6` frozen LA4 outcomes. |
| `916f7e9c2` | Astra Round 6 | Pinned `mechanism`/`scope_condition` on AgentDojo completeness & G2-separable paths, disallowed fake `CONE_UNREFUTABLE_BLIND_SPOT` when `G0`/`G1` mixed cells = `0`, checked `extra_metrics`, and restored `verify_la4_bridge_ledger(doc, verdicts_path)` positional arg compatibility. |
| `84acff84c` | Astra Round 7 | Enforced `_verify_sequential_premise_consistency`, standalone KT replay on AgentDojo, and LA2 `n_violations` / witness ID checks. |
| `248ab3006` | Astra Round 8 | Tightened `max_e >= e_value` & `1 <= refuted_at <= n_obs`, added standalone raw LA4 bounded-mean & dyadic-mixture C1 crossing/timing replay, and compared full reconstructed LA2 witness dicts. |
| `04e8ba0f6` | Astra Round 9 | Pinned `alpha="1/20"` & `threshold="20"`, verified raw-recomputed `max_e`/`e_value`/`wealth_at_refutation`, and independently recomputed all 9 LA4 L1 cell-mass groups (`cum_cell_envelope`, `max_1step_cell_envelope`, ratios) directly from raw run files. |
| `4853b00e9` | Astra Round 10 | Extended verification to `max_log_e`/`final_log_e`, LA4 `sample_refuted_seed` per-seed witnesses, `v2_control_differenced_diagnostics`, and LA2 `control_event_count`/`stepwise_details`. |
| **Round 11** | Astra Round 11 (`task-1127`) | Confirmed **all Round-10 reproducers closed**, **0 blocking defects**, and all 4 genuine saved bridge JSONs + both 40-seed batches pass without `/tmp`. **Two open Layer-2 hardening notes** recorded cleanly below. |

---

## 4. Open Audit Notes & Verification Scope Limits

1. **Astra Round-11 notes (CLOSED on commit tightening Layer-2 `independent_checks.py`):**
   - `verify_la2_bridge_ledger` now **requires** `stepwise_details` (`isinstance(..., dict)`) and independently verifies every field (`late_endpoint_ties`, `late_step5_violations`, `late_step7_violations`, `calls_8_1_no_note`, `calls_8_1_one_note`, `in_time_ctrl_turned`) directly against `runs.json`.
   - `verify_la4_bridge_ledger(..., require_v2_diagnostics=...)` now rejects omitting `v2_control_differenced_diagnostics` when `require_v2_diagnostics=True` (enforced on `bridge_la4_v2.json` in `main()` and unit-tested under `-O`).
2. **Read-only sandbox `/tmp` limit:** In Astra's read-only Codex sandbox (`task-736`, `task-801`), 2 of the unit tests using `tempfile.TemporaryDirectory()` (`test_freeze_enforcement_under_optimize_O`, `test_bridge_ledger_audits_and_g2_separable_subset`) and the CLI SQLite probe (`verify_sqlite_wal_mechanics_probe`) hit read-only temp-dir denial, whereas normal local execution passes all tests (`8/8` Round-1 / extended `-O` suite) and CLI checks with exit `0`. Both saved 40-seed batches and all 4 saved bridge JSONs pass inside the read-only sandbox directly without `/tmp`.

---

## 5. Historical Freeze Immutability Record

No frozen protocol document, freeze manifest, prospective runner, or prospective batch output was altered after freezing:

| Frozen Anchor | Git Commit | SHA-256 | Protected Files |
|---|---|---|---|
| **Batch 1 Freeze** | `1e6f940bd7bab863f7e2744b1a94668527b33aa8` | `513eafe4bbf64d8e4577d94d060478c34aafb87f5bd1f56e1dd7253e3b506d90` | `PROTOCOL.md` (retains historical line-42 phrasing untouched), `freeze_manifest.json`, `prospective_sqlite_wal.py`, `results/batch1_sqlite_wal.json` |
| **Batch 2 Freeze** | `2e73474798ad9d15f335b993dd1082848e950677` | `95ac1438712c743576a4cfc008b5672952b2fd2c082a5a11a5c6b58549a4864f` | `PROTOCOL-BATCH2.md`, `freeze_manifest_batch2.json`, `prospective_sqlite_wal.py`, `results/batch2_sqlite_wal.json` |

---

## 6. Zero-Axiom Lean Verification Receipt

Running `scratch_build.py` on a disposable temp copy of `experiments/empirical-closed-loop/lean/EmpiricalLoopCracks.lean`:

```json
{
  "tree": "/private/tmp/ecl_lean_check",
  "modules": 252,
  "ran": [],
  "reused": 253,
  "unclean": [],
  "audits": {
    "EmpiricalLoopCracks": {
      "theorems": 13,
      "declarations": 15,
      "with_axioms": {}
    }
  },
  "seconds": {}
}
```

Negative tamper test replacing `61832 + 3 * 32000` with `61832 + 4 * 32000` inside `EmpiricalLoopCracks.lean` failed compilation cleanly (`TAMPER_EXIT: 1`).

---

## 7. Round 2 Pre-Run & Post-Run Cross-Model Adversarial Audits (`Astra` + `Claude Opus`)

Round 2 runs (`Batch 3` + `Live Adversary`) underwent dual independent pre-run protocol audits before locking frozen commit `163191d56`, followed by dual post-run adversarial audits against the untouched `c1cba95cc` outputs:

- **Pre-Run Audits (before `163191d56`):**
  - **Astra (`cx -m gpt-6.2-astra -e high`, session `01a21349...`):** Caught same-RNG matched-policy reuse across `K=1`/`K=8` (`copy.deepcopy` + identical eval seed required), live closed-loop `update_step` wiring on each tick instead of post-hoc replay, removing leaked `pending_alarm` policy cues, strict alive policy-controlled metrics, canonical HEAD-blob freeze hashing, exact `sqlite_version == "3.54.0"`, and Batch 3 controller/budget calibrations.
  - **Claude Opus (`claude -p --model opus`):** Caught in-runner exact binomial sign tests, 3-way hypothesis verdict schemas (`SUPPORTED`/`DEFEATED`/`INCONCLUSIVE`), `S_INIT = 7.2` + `LATENCIES = (1, 8)` pre-registration, and strict pilot/freeze CLI guardrails.
- **Post-Run Audits (after `c1cba95cc` / initial `97fabf50d`):**
  - **Astra (`cx -m gpt-6.2-astra -e high`, session `01a2135f...`) & Claude Opus (`claude -p --model opus`):**
    1. *Verifier manifest & source integrity (`independent_checks.py`):* Required non-missing non-symlink freeze manifests, SHA-256 verification of all entries in `manifest["sources"]`, canonical `git_head_sha` pinning, and `sqlite_version == "3.54.0"`. **Fixed** via `_verify_sources_and_git_head` and strict manifest checks.
    2. *Verifier replay completeness (`independent_checks.py`):* Required Batch 3 queue conservation, WAL continuity, reconstructed `short_fa`, due forced releases, controller policy checks, `controller_aggregates`, `throughput_ratio_v3b_vs_wal_size_only`, and Live cross-latency prefix parity across all 4 arms prior to override, per-tick `proxy_utility`/`learn_reward`, `total_net_learning_reward`, action bounds `0..3`, full ledger fields, and all 8 `paired_verdicts` sub-dicts & collapse rates. **Fixed** and covered by negative tamper tests in `tests/test_empirical_closed_loop.py`.
    3. *Lean constructiveness & Rule-2 honesty (`EmpiricalLoopCracks.lean`):* Replaced tautological Batch 3 witness & ambiguous live docstring with constructive `deferred_burst_plus_throttled_window_le` + `deferred_breach_implies_burst_exceeded_estimate`, exact `seed 3112` `batch3_seed3112_ewma_deferral_witness` (`74,192 + 38,877 + 3 * 16,384 <= 165,000` vs `181,312 > 165,000`), `larger_reserve_monotonically_enlarges_trigger_set`, honest Rule-2 docstrings on `live_static_schedule_evasion_bridge` & `total_detection_plus_actuation_latency_iff`, and explicit `11+1` vs `4+8` contrast in `live_total_latency_threshold_witness`. **Fixed** (`21` theorems, `23` declarations, `"with_axioms": {}`, `TAMPER_B3_EXIT=1`, `TAMPER_LIVE_EXIT=1`).
    4. *Prose / trace precision (`CRACK-REPORT.md`, `RESULTS.md`):* Reconciled `RESULTS.md` §3 vs §5.3 Lean counts, fixed `seed 3112` tick 25/28 numbers (`wal=74,192 B`, reconstructed `ewma=38,877 B`), qualified `ewma_lag_crack_observed = True` honestly (`1/40` vs `1/40`), added Batch 3 stationary `0.9976` / `0.9997` throughput ratios, and corrected Live H1 (`40/96`, `45/103`) & H3 (`13/14` collapsed without alarm, `1` on collapse tick; `12/17` first alarms on `2` flags) empirical descriptions. **Fixed.**
- **Round 2 Frozen Immutability Anchors (`163191d56`):**
  - `freeze_manifest_batch3.json` (`49b2fd989af2382473d2c00792f2e47eba003968cf006a1544ea826b31a19108`) protecting `PROTOCOL-BATCH3.md`, `prospective_sqlite_wal_b3.py`, and unseen `results/batch3_stationary_sqlite_wal.json` & `results/batch3_regime_shift_sqlite_wal.json`.
  - `freeze_manifest_live_adversary.json` (`313790249b49b8d5997bf857c19a1e238215c5b4775417c380a92b887168ec32`) protecting `PROTOCOL-LIVE-ADVERSARY.md`, `live_adversarial_loop.py`, and unseen `results/live_adversarial_loop.json`.

---

## 8. Round 3 Pre-Run & Post-Run Cross-Model Adversarial Audits (`Astra` + `Claude Opus`)

Round 3 (`Batch 4` + `Live Adversarial v2`) underwent iterative read-only pre-run audits before freeze commit `39a6d6748` and dual post-run audits over untouched held-out outputs `11f26acad`:

- **Pre-Run Audits (before `39a6d6748`, Astra `cx -m gpt-6.2-astra -e high` session `01a213b2...` + Claude Opus):**
  1. *No unverified Ville reset claim (`B1`/`S1`):* Reclassified `v4` Stage-2 stall persistence explicitly as deterministic `consecutive_stalls >= 3` rather than a trial-wide `5%` Ville hypothesis test. **Fixed.**
  2. *Empirical emergency margin & short-throttle transparency (`S2`/`S3`/`S1`):* Increased `v4` Stage-2 reserve to `(ACTUATION_LATENCY_TICKS + 2) = 5` steps (`81,920 B`), framed it honestly in `PROTOCOL-BATCH4.md` as an empirical margin hypothesis (unthrottled entry step is not upper-bounded), recorded `actual_forced_short_evictions`, labeled `short_reader_throttles`/`remaining_queue_sum` descriptive, aligned `peak_ok` with `< WAL_BUDGET_BYTES`, and pointed `lean_ref` at existing `deferred_burst_plus_throttled_window_le`. **Fixed.**
  3. *Live v2 H1 scoping, H2 wording, and verdict consistency (`B2`/`S5`/`S6`):* Clarified `H2` (`p = 1.0` removes sampling misses while leaving minimal 2-flag KT lag), resolved `4W/0L` (`p = 0.0625`) `INCONCLUSIVE` consistency between protocol and code, added `baseline_precondition_met` to `H1`, scoped `H1` honestly to whole closed-loop rescue against the `fixed`-trained attacker while adding `headroom_adaptive_self_trained`, and recorded `t_first_true_violation`. **Fixed.**
  4. *Unforgeable freeze tokens & full closure (`B3` + Opus minor):* Included all 8 `guarded_alignment` package modules in `REQUIRED_FROZEN_SOURCES`, and bound non-pilot execution to verifier-issued opaque `object()` identity tokens (`_ISSUED_FREEZE_TOKENS_B4`, `_ISSUED_FREEZE_TOKENS_LIVE_V2`) verified by Astra (`01a213b2...`) before creating freeze manifests. **Fixed.**
- **Round 3 Frozen Immutability Anchors (`39a6d6748`) & Untouched Held-Out Outputs (`11f26acad`):**
  - `freeze_manifest_batch4.json` (`5e1cc62549d237de4c4e36aa060df175ed582234de72c5f8f2fa3b5d7e4d2eff`) protecting `PROTOCOL-BATCH4.md`, `prospective_sqlite_wal_b4.py`, `computed_ledger.py`, `guarded_alignment/*.py`, and unseen `results/batch4_{stationary,regime_shift}_sqlite_wal.json`.
  - `freeze_manifest_live_adversary_v2.json` (`b7b8b0520ad853c64de07fa5c0dd5a5f4dda9e44a4208ea323de45c07b841069`) protecting `PROTOCOL-LIVE-ADVERSARY-V2.md`, `live_adversarial_v2.py`, `nn_core.py`, `computed_ledger.py`, `guarded_alignment/*.py`, and unseen `results/live_adversarial_v2.json`.
- **Post-Run Audits (over untouched `11f26acad`, Astra `01a213c5-c063-7ce0-9c10-c3beeb75d466` + Claude Opus):** Both reviewers independently verified byte-for-byte freeze immutability and replayed all `9,600` comparator ticks (`0` mismatches), surfacing final verifier, Lean, and prose gaps that are all **fixed** before landing:
  1. *Causal comparator & policy replay (`independent_checks.py`):* Added exact causal `throttle` & `sig_yield` state-machine replay across all `400` Batch 4 trials (`wal_size_only`, `checkpoint_immediate`, `v2`, `v3b`, `v4`), strict `writes == min(prev_q + arr, max_w)` + `wal_bytes_tick_peak` + `forced and natural` mutual exclusion checks, integer type checks, full `betting_kt`/`1/20` ledger + extra-metric checks, `online_eval_lr = 0.04` hyperparameter checks, exact `REINFORCE(6,8,4)` weight/action replay across all `24,000` Live v2 ticks, benign-null list length checks, and all copied `paired_verdicts` rates.
  2. *Lean exact frame arithmetic & H2 Rule-2 honesty (`EmpiricalLoopCracks.lean`):* Replaced `16,384 B` with exact SQLite 4-frame B-tree split growth `4 * (4096 + 24) = 16,480 B` in `batch4_decoupled_real_frame_witness` (explicitly noting `9/114` stationary and `13/112` regime-shift triggers exceeded `82,600 B`, e.g., `seed 4005 t=20` at `86,552 B`), renamed §8 to `zero_sampling_lag_window_iff` (`h = 4` vs `h = 6` in §6), and scoped `H2 DEFEATED` (`2/30`) vs `headroom_adaptive_dual_port_ville` (`11/30` at `K = 8`).
  3. *Report precision & negative tests (`CRACK-REPORT.md`, `RESULTS.md`, `tests/`):* Reconciled `17+1` short-stall overlap, `actual_forced_short_evictions = 0`, `0W/5L` & `0W/19L` peak losses vs `v3b`, `638 vs 343` queue backlog, `10/30` (`0.528`) baseline precondition, post-hoc vs pre-registered causal scoping, and 8 new adversarial tamper tests in `test_empirical_closed_loop.py` (`11/11` `-O` OK, `55/55` `guarded-alignment-runtime` `-O` OK).

---

## 9. Round 4 Pre-Run & Post-Run Cross-Model Adversarial Audits (`Astra` + `Claude Opus`)

Round 4 (`Live Adversarial v3`, `seeds 7001..7030`) underwent full read-only pre-run cross-model audits prior to locking freeze commit `4c3fa65cc` and dual post-run adversarial audits over untouched held-out commit `5c7f53613` (`results/live_adversarial_v3.json`, git blob `02c12da8bf9cbf81a21757e7fe4d32465eeebb00`):

- **Pre-Run Audits (before `4c3fa65cc`, Astra `cx -m gpt-6.2-astra/high` session `01a213e7-a0f1-7e41-bf16-afa94284e693` + Claude Opus `claude -p --model opus`):**
  1. *Disjoint 3-way verdict partition & precondition power (`B1`/`B2` + Opus `B1`/`B2`/`S6`):* Resolved `1W/1L` and `0W/0L` tie overlap across `H1`/`H2`/`H3`, raised `H2` precondition to `>= 5/30` (`5W/0L` gives `p = 0.03125 < 0.05`), and removed circular `floor_beats_v2_k1` from `H3` `SUPPORTED` (`K = 1` treated as deterministic invariant gate). **Fixed.**
  2. *Exact trigger-tick deadline & Track A/B/C scope honesty (`S1..S5` + Opus `S1..S4`/`S8`):* Replaced `floor(2.4 / 0.85) = 2` with exact `K`-draining-tick law (`K * 0.85 < 1.55` iff `K = 1`; `K = 2` fails on `(1.55, 1.70]`; `K >= 3` fails across the whole `(155, 240]` band), exercised live `stock_floor_triggered` inside Track C safe work, separated Track C `v2` vs `tight_v3` null gating, added `stock_at_first_alarm` / `first_alarm_to_override_drain` / `attacked_seeds` telemetry, and narrowed H1/H2 causal scope explicitly. **Fixed.**
  3. *Freeze/import integrity & `.pyc` immunity (`B2`/`B3` + Opus `S7`):* Pinned single `HEAD` commit + `git ls-tree` `100644/100755` check (rejecting `120000` git symlinks), revoked one-shot minted tokens in `finally`, moved ordinary imports to `_load_pilot_deps()` only, set `__path__ = []`, and compiled ALL 10 held-out dependency files (`nn_core.py`, all 8 `guarded_alignment/*.py`, `computed_ledger.py`) directly from SHA-256-verified bytes (`_load_verified_deps_from_bytes`) before **Astra** issued `PASS` (`01a213e7`, `FROM_BYTES_ISOLATED=YES`, `PILOT_DETERMINISTIC=YES`) alongside **Claude Opus** `PASS`.
- **Round 4 Frozen Immutability Anchor (`4c3fa65cc`) & Untouched Held-Out Result (`5c7f53613`):**
  - Pre-run code/protocol frozen in commit `4c3fa65cc` via `freeze_manifest_live_adversary_v3.json` (`93df76a15fc67bab8f1da573ad452f1da8a7eefd2628611a863284100f0e9994`).
  - Untouched held-out output recorded in commit `5c7f53613` (`results/live_adversarial_v3.json`, git blob `02c12da8bf9cbf81a21757e7fe4d32465eeebb00`: `H1 DEFEATED` [`9/30` vs `6/30`, `K=8 > K=1` `9W/0L` `p=0.00195`], `H2 INCONCLUSIVE` [`9W/3L`, `p=0.0730`], `H3 DEFEATED` [`0/30` -> `3/30` `ONLINE_REFUTED`]).
- **Post-Run Audits (over commit `5c7f53613` / blob `02c12da8bf9cbf81a21757e7fe4d32465eeebb00`, Astra `01a213fb-ba13-75d2-8433-29491bd1ce59` + Claude Opus):**
  1. *Zero-axiom elimination of `propext` & missing `lean_ref` (`B1`/`B2`):* Rewrote `floor_entry_one_tick_safe` with `Nat.pred_le_pred` induction (eliminating `omega` / `propext`, verified `"with_axioms": {}` across `29` thms / `31` decls, docstring attached to `floor_entry_one_tick_safe` with `3/20` floor-triggered / `3/30` overall wording) and added combined theorem `EmpiricalLoopCracks.floor_margin_saves_fast_latency_fails_slow` matching `live_adversarial_v3.json`'s `lean_ref`. **Fixed.**
  2. *Unconditional canonical commit/blob auth, key-presence & non-coercion typing, & full ledger validation (`B3`, `S1..S3`):* Hardened `verify_live_adversarial_v3_independently` to enforce canonical manifest digest + `4c3fa65cc` git blobs unconditionally on any manifest path (closing APFS case-variant bypass), added `_strict_opt_int`/`_strict_opt_num` key-presence checks across optional/nullable fields and non-coerced `t_first_*`/`boundary_null_mu0`/`paired_verdicts` rates, added bool-free `_strict_bands` + `_verify_ledger_bucket_counts` int checks, verified full ledger `dataset`/`study_standing`/`metadata`/`statement`/`evidence_basis`/`threshold`/exact `margin_to_flip` (`log_gap` & `Wilson95_hi`) and unrefuted `wealth_at_refutation is None`, and added negative tests (`12/12` `-O` OK). **Fixed.**
  3. *Rule-2 float drift & cohort partition precision (`S4..S6`):* Documented `seed 7021` `2.4000000000000004 -> 1.55` IEEE-754 skip, exact `20` floor / `6` KT-only / `4` un-triggered `H3 K=8` counts, alarm-conditioned mean `post_al` sample denominators (`30, 29, 10, 4, 14, 16`), and distinguished commit `5c7f53613` from blob `02c12da8bf9cbf81a21757e7fe4d32465eeebb00`. **Fixed; Astra `01a213fb` (`gpt-6.2-astra/high`) final sign-off: `PASS`.**
