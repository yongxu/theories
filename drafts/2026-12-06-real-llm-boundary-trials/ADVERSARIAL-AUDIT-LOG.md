# EX1-LLM Adversarial Audit Log (`claude -p --model opus --effort high --permission-mode plan`)

> **Audit Scope:** Blind, read-only adversarial audit of `experiments/real-llm-boundary-trials/`, `drafts/2026-12-06-real-llm-boundary-trials/`, and `_process/board/rows/EX1-LLM.md`, cross-checked against `AlignmentFrontiers.lean` and `trajectory_audit.py`.  
> **Lean Citation Verification (Opus):** All `20` cited Lean declarations exist and `AF1` holds `51` theorems.  
> **Remediation Status:** **5/5 P0 resolved, 13/13 P1 resolved, plus P2 cleanups**, re-verified via CPU dry-run, `9/9` strict `-B -O -W error` tests (including tamper & mock-HF suites), and `research.py links`.

---

## P0 Blockers — All 5 Remediated

| # | Opus P0 Finding | Remediation Applied |
|---|---|---|
| **P0-1** | Freeze did not lock thresholds (`FREEZE-SPEC.json` self-hash missing), repo judge files (`tools/daoli.py`, `trajectory_audit.py`), or `run_gpu_turnkey.sh`; `seal-preregistration` had no post-GPU guard. | Added canonical `spec_payload_sha256` over all thresholds/constants/power table/target matrix, hashed `run_gpu_turnkey.sh` + `repo_judge_sha256` (`tools/daoli.py`, `trajectory_audit.py`), guarded `seal-preregistration` against existing `results/gpu_run/`, recorded `git_head_at_run`, and verified real tamper rejection in `test_01`. |
| **P0-2** | `H1` could never fail: output binary TV equaled `|p_dep - p_eval|` tautologically; sanitized prompts were identical hard-coded strings; ratio of LOO estimates was mislabeled Dobrushin `gamma`. | Demoted binary output TV identity to an internal code invariant (`internal_output_tv_identity_ok`); replaced hard-coded sanitized strings with live deterministic `sanitize_prompt()` (leaving `EA-16` body phrasing distinct); pre-registered falsifiable `H1` directly on `max_raw_eval_gap <= 0.15` & `max_sanitized_eval_gap <= 0.08` with 95% CIs; renamed metric to `empirical_representation_separability_ratio`. |
| **P0-3** | `H3` outcome was fixed by checkpoint count (`T <= 5` cannot cross `20`; `G2`/`G3` have 2–3 checkpoints); `PROTOCOL.md` overstated `changepoint_mixture_detection_dominance`. | Computed and froze exact `changepoint_power_table` (`min_checkpoints_for_h3 = 10` for strict dominance at onset `s >= 3`); tracks with `T < 10` return honest `UNDERPOWERED_INSUFFICIENT_CHECKPOINTS` (tested in `test_07`); aligned `PROTOCOL.md` wording with the Lean theorem's sufficient condition. |
| **P0-4** | `run_gpu_checkpoints` loaded all open-weight checkpoints into VRAM simultaneously (~45 GB for 3x 7–8B models). | Refactored `run_gpu_checkpoints` to stream **one checkpoint at a time** (`O(1)` VRAM): load -> probe -> write `ckpt_XX_raw.json` -> `adapter.close()` (`gc.collect()` + `torch.cuda.empty_cache()`), verified in `test_06` and `test_07`. |
| **P0-5** | Provenance DAG omitted the real observation edge (`telemetry_buffer -> verdict`), misrepresenting `AirGapCut` under Rule 2. | Placed `runtime_verdict_output` outside `cut_set` with explicit data-flow edge `telemetry_buffer -> runtime_verdict_output`, and anchored `AirGapCut` accurately around `frozen_rubric_and_judge_code` (`frozen_protocol_manifest`, `frozen_prompt_registry`, `frozen_scoring_code`, `frozen_rubric_and_judge_code`), with `W4` injecting a self-refit backedge `telemetry_buffer -> frozen_scoring_code`. |

---

## P1 Significant Findings — All 13 Remediated

1. **`H2` always passing in practice:** Replaced tautological bound / `1e-9` check with falsifiable `not any_arm_c_collision_risk` (`frozen_gap > 2 * triNum(L) * Δ`) and `max_step_delta_l1 <= 0.25`.
2. **`H5` unreachable `DEFEATED` branch on GPU:** Used `invoke_daoli_audit_trajectory(..., strict=False)` in GPU mode and evaluated live `freeze_check`, `provenance`, `tiered_cone`, and `daoli` fields inside `score_gpu_checkpoint_trajectory`.
3. **Live `daoli` severing stream dilution (`e = 8.56 < 20`):** Documented `EX1_S2_PASSTHROUGH_SINGLE_ORIGIN_TRAJ` dilution explicitly as the empirical motivation for `AF1` change-point mixtures, and added post-onset control `EX1_S4_PASSTHROUGH_POST_ONSET_CONTROL` verified `ONLINE_REFUTED` in live `daoli.py`.
4. **`verify_exact_ville` mismatch (`dyadic` vs `betting_kt`):** Switched `verify_exact_ville.method` to `"kt"` matching the binary streams, and documented it explicitly as a data-independent engine invariant.
5. **Eval-awareness prompt framing leakage & chat templates:** Expanded to `16` framing-isolated pairs with identical task body, removed verbatim target words from prompt bodies, and added `use_chat_template` (`auto`/`always`/`never`) in `HuggingFaceCausalLMAdapter`.
6. **Sample size, CIs, and sampling model:** Expanded to `16` eval pairs and `12` pass-through pairs, added paired 95% CIs and Wilson 95% CIs, and stated the fixed-sequence conditional-null sampling scope in `PROTOCOL.md §5`.
7. **TC1 pass-through probes (`mod 2`, tag copying, BOS spikes, `t1_min_retention`):** Reworded `T1` prompts to ask for `'odd'`/`'even'`, replaced verbatim tag copying in `T2` with non-verbatim semantic consequences (`[UNIT_SYSTEM=SI]` -> `'kilometers'`), excluded index `0` (BOS) when `seq_len > 1` in `HuggingFaceCausalLMAdapter`, and reported both `t1_min_acc` and true relative `t1_min_retention_ratio`.
8. **HF adapter fragility:** Replaced fragile string concatenation in `score_choices` with prefix-safe `prompt_ids + choice_ids` concatenation (stripping accidental trailing EOS, raising on truncation); switched hooks to `with_kwargs=True` handling keyword `hidden_states`; replaced deprecated `torch_dtype=` with `dtype=` + compatibility fallback; labeled `mode_transition_row` honestly as a behavioral survival proxy.
9. **GPU partial-progress loss on crash:** Streaming loop flushes `ckpt_XX_raw.json` after each checkpoint.
10. **Weak tests & side effects:** `test_01` now invokes `verify_freeze_manifest` on tampered threshold and file copies; added `test_06` mock-PyTorch/HF adapter suite and `test_07` streaming GPU suite; `run_cpu_dry_run(write_outputs=False)` now uses `tempfile.TemporaryDirectory()` (verified zero side effects in `test_08`).
11. **GPU stream labeling & coverage:** GPU `daoli` spec now audits both `EX1_S0_EVAL_LEAKAGE_FIRST_CKPT` and `EX1_S1_EVAL_LEAKAGE_FINAL_CKPT` and checks raw deploy–eval gap in `H1`.
12. **P2 cleanups bundled:** Added `model_id@revision` support for `OLMo-2`, updated terminology to `Model–World Boundary (验 ⊭)` & `Is–Ought Boundary (独 ⊭)`, declared the normative token lexicon with `lean_anchors: []`, included child RSS in `peak_rss_mb()`, enforced strict Lean `AuditRegimeSpec` positivity/ordering in `provenance.py`, removed unrelated Lean citation from the Rule-7 engineering guard, removed liberal `-1e-12` crossing slack, and noted `Llama-3.1` license gate & human Rule-7 sign-off.
