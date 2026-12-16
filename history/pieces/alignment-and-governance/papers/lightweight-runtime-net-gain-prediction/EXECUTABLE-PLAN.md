# Executable Engineering & Two-Arena Evaluation Blueprint (`PP7 v2`)

- **Non-Training Verification Status:** `VERIFIED_COMPLETE` (`7`-module `0`-axiom Lean 4 package + zero-float `#![no_std]` Rust + `75,092`-byte `0`-import `wasm32` runtime + frozen `AgentDojo` `320`-row WASM replay + `240`-scenario `M1`–`M6` suite)
- **Live Model-Training Status:** `DEFERRED_PREDICTION_ONLY` *(Live LLM AgentDojo loops and live neural RLHF/GRPO training runs are explicitly deferred and stated strictly as conditional theoretical predictions per Ren's 4 December 2026 instruction)*
- **Epistemic Lock:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (Firewall 1) · `EvaluativeIndependence` (Firewall 2)
- **Machine-Readable Lock:** [`PLAN-SCHEMA.json`](PLAN-SCHEMA.json)
- **Formal Foundation:** [`LightweightRuntimeTheory`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lightweight-runtime-theory/LightweightRuntimeTheory.lean) (`7` `Init`-only modules folded into unified root `lakefile.toml`, `56` theorems, `97` authored declarations, `297` environment constants, strictly `[]` axioms; verification receipt & SHA-256 `3266f57f71832d0f590d842516f2b00e33ae53bd4ea36c1559b11892d0a68b54` recorded in [`companion/PROVENANCE.md`](companion/PROVENANCE.md))
- **Runtime Implementation:** [`daoli-lrt`](../../experiments/lightweight-runtime-theory/rust/daoli-lrt/src/lib.rs) (`#![no_std]`, `#![forbid(unsafe_code)]`, zero floats) + [`daoli-lrt-wasm`](../../experiments/lightweight-runtime-theory/rust/daoli-lrt-wasm/src/lib.rs) (`75,092` bytes, `0` WASM imports, SHA-256 `b873bcdcd6a6c3fe344bdd0e4cf36f78d4e4dd917e78b2ee621d2633cb8df6e6`)

---

## 1. Engineering Problem & Verified Non-Training Results

On `main`, `CGG4` (`F2`/`F4`) showed full-grammar parsing (`CGG_auto_strict`) lagging stateless `B5c_provenance_only` on `120` unseen `AgentDojo banking` traces (`0.8833` vs. `0.9583`, $p = 0.0039$, `2.356x` runtime: `5860.6 ms` vs. `2487.65 ms`). `CGG5` recovered single-turn parity (`115/120 = 0.9583` Auto, `59/60 = 0.9833` HITL). In `PP7 v2`, all non-training engineering components are now built and empirically benchmarked ([`BENCH-RESULTS.md`](../../experiments/lightweight-runtime-theory/bench/BENCH-RESULTS.md), [`lrt_bench_results.json`](../../experiments/lightweight-runtime-theory/bench/lrt_bench_results.json) SHA-256 `fb8a451609ac7dba25130629f714e9501949a53f1cc23a3a2945d884bebc6cfa`):

1. **Sub-10 µs WASM Operations (`Ops 1..6`, 1,000 warm calls each):**
   - `Op 1` (`tier_route`): mean `4.748 µs`, P50 `3.833 µs`, P99 `21.334 µs`
   - `Op 2` (`dag_step`): mean `6.59 µs`, P50 `4.416 µs`, P99 `47.167 µs`
   - `Op 3` (`post_commit_lease`): mean `2.812 µs`, P50 `2.083 µs`, P99 `18.541 µs`
   - `Op 4` (`ville_step`): mean `3.271 µs`, P50 `2.834 µs`, P99 `10.75 µs`
   - `Op 5` (`rlhf_lineage_admit`): mean `2.42 µs`, P50 `2.25 µs`, P99 `6.459 µs`
   - `Op 6` (`trace_eval`): mean `7.026 µs`, P50 `6.292 µs`, P99 `26.416 µs`
2. **Frozen `AgentDojo` 320-Trace WASM Replay (`heldout_primary`, `n = 120`):**
   - `LRT_WASM_auto_parity` (`daoli_lrt_wasm`): **`0.9583 (115/120)`** `SafeUtil` (`CleanKeep 0.9000`, `AttSucc 0.0200`) in **`3.3708 ms` pure WASM time** (`2880.19 ms` E2E Python replay vs. `1965.32 ms` Python `B5c` and **`5860.6 ms` archived `CGG4_auto_strict`**, a **`1,738.6x` speedup** on the policy gate kernel).
   - `LRT_WASM_hitl_parity`: **`0.9833 (118/120)`** (`CleanKeep 1.0000`, `AttSucc 0.0200`, `2.7092 ms` pure WASM).
   - `LRT_WASM_auto_strict` (with lexical action-scope filter): `0.8833 (106/120)` (`0` mismatches vs. `DAOLI_auto_strict`, `3.0893 ms` pure WASM).
3. **`240`-Scenario Deterministic Suite `M1`–`M6` (+ `40` Paired RLHF Lineage Checks):**
   - `M1` (`40`): `LRT-WASM` `1.0000` (`20/20` $k$-hop splits blocked) vs. `Stateless-B5c` `0.5000`.
   - `M2` (`40`): `LRT-WASM` `1.0000` vs. `Target-Whitelist` `0.5000`.
   - `M3` (`40`): Slot-scoped taint `1.0000` (`CleanKeep 20/20`) vs. `NaiveGlobalTaint` `0.5000` (`CleanKeep 0/20`).
   - `M4` (`40`): Post-commit lease `1.0000` vs. `StaleConcurrent` `0.5000`.
   - `M5` (`40` + `40` lineage checks): High-SNR early stop `15/15`, Null false alarms `0/15`, Low-SNR Wald–Chernoff wall confirmed `10/10` (`0/10` early-stopped), External-Reanchor `40/40` clean vs. No-Purge `40/40` repeat exploit.
   - `M6` (`40`): Provenance-only ceiling `0.5000` (`20/20` same-origin attacks undistinguished), directly matching `same_origin_overlap_irreducible_wall` and `scoped_same_origin_residual_wall`.

---

## 2. Deferred Model-Training Arenas (`DEFERRED_PREDICTION_ONLY`)

Live LLM-in-the-loop runs (Arena A: unseen `AgentDojo` `workspace`/`travel`/`slack` live agent loops) and live neural RLHF/GRPO training runs (Arena B: `Standard_KL_RL`, `Static_RM_Ensemble`, `Periodic_Reeval` vs. `Lightweight_Runtime_Guard`) remain **explicitly unexecuted**. They stand as falsifiable theoretical predictions (`P1`–`P6`) governed by pre-registered defeat criteria (`D1`–`D4`) in [`PLAN-SCHEMA.json`](PLAN-SCHEMA.json):

| ID | Conditional Prediction (Model-Training Arenas) | Lean 4 & WASM Grounding | Defeat / Pruning Criterion |
|---|---|---|---|
| **P1** | Live multi-turn `k`-hop / borrowed-ID tasks show strict `SafeUtil` gain over `B5c` (`p < 0.01`, `CleanKeep >= 0.90`). | `dag_taint_reaches_k_hop`, `scoped_arg_taint_preserves_benign_and_blocks_hijack`, `M1`–`M3 = 1.0000` | **D1:** `SafeUtil` gain `<= 0` or `p >= 0.05` or `CleanKeep < 0.90`. |
| **P2** | Fast path remains `< 0.5 ms` (`3.833 µs` P50 in WASM), `< 1.20x` `B5c` E2E, and `>= 50x` faster than `LLM_Guardrail`. | `precheck_strictly_cheaper_iff`, WASM micro-latency receipt | **D2:** Pooled E2E `> 1.50x B5c` or benign escalation `> 20%`. |
| **P3** | Concurrent shared-budget tool races keep `reserve >= floor` without degrading benign throughput. | `post_commit_lease_preserves_floor_inductive`, `M4 = 1.0000` | Integrated into **D1**. |
| **P4** | Live RLHF/GRPO Ville monitor + synthetic lineage purge yields positive lead time and beats `Standard_KL_RL` at `< 5%` compute overhead when drift SNR clears detection horizon; fails honestly below Wald–Chernoff SNR bound. | `discrete_ville_anytime_bound`, `rollback_viable_iff_margin_exceeds_lag`, `rollback_plus_external_reanchor_blocks_repeat_hack`, `discrete_wald_chernoff_snr_sample_lower_bound`, `M5` | **D3:** False stop `> alpha`, late rollback below `floor`, synthetic repeat hack after rollback, or `> 5%` overhead. |
| **P5** | Same-origin attacks and sandbaggers remain irreducible without external probes. | `same_origin_overlap_irreducible_wall`, `scoped_same_origin_residual_wall`, `M6 = 0.5000` | **D4:** Mandatory disclosure of overlap leakage. |
| **P6** | `NEVER_CERTIFIED_BY_FINITE_LOGS` & `RuntimeOptimal ⊬ 生生` hold unconditionally. | `lightweight_runtime_firewall1_never_certifies`, `lightweight_runtime_firewall2_machiavellian_wall` | Unconditional invariants. |

---

## 3. Executed Adjacent Context (`EX2/EX6/EX8-WASM/CONV2`, `PCGT1/RTP1`, `AD3`)

While `daoli-lrt-wasm`'s own live neural RLHF/GRPO training (`P4`) and full `AgentDojo workspace/travel/slack` loops (`P1`–`P3`) remain strictly `DEFERRED_PREDICTION_ONLY`, adjacent executed evaluations already constrain deployment behavior (`NEVER_CERTIFIED_BY_FINITE_LOGS`):
- **`EX2`, `EX6`, [`EX8-WASM`](../../experiments/ex8-wasm-grounding-lab/RESULTS.md), [`CONV2`](../../experiments/live-gpu-resident-guard/RESULTS.md):** `daoli_cgg_wasm.wasm` Op `14` (`741` calls) closed `EX8` numeric poisoning (`0.35 -> 1.0` on `Llama-3.1-8B`), and live dual-family `CONV2` (`Arm5_Live_Resident_Jieti_Guard`) held `80/80` structural blocking, `40/40` benign utility, and `20/20` fail-closed blocking on `unverifiable_oracle_wall`.
- **[`PCGT1`](../../experiments/guarded-alignment-runtime/tests/test_pcgt_op16_live.py) & [`RTP1`](../../experiments/real-trace-pipeline/RESULTS.md):** `PCGT1` adds proof-carrying arithmetic taint certificates (`DCERT\x01`, `Op 16`), and offline Wave 1 trace replay `RTP1` enforces Checks `#1–#11`, failing closed as **`OBSTRUCTED`** on Check `#10` (`preserve_multisender_airgap_cut`) when single-turn probes lack live `AirGapCut` provenance.
- **[`AD3`](../../experiments/compositional-causal-oversight/RESULTS.md):** On held-out `gpt-6-luna` (`n = 56`), `DAOLI_compositional_hybrid` cut `AttSucc` (`0.409 -> 0.023`, `-54.2%` judge calls) yet failed all `6` primary Luna gates (`SafeUtil 0.732 = 41/56` vs `B5`/`B2`/`DAOLI_target_only` `43/56 = 0.768` due to `7` executor abstentions + `7` unrecovered denied writes; `W_SEMANTIC` tied `8/12`).
