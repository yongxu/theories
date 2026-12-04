# Boundary-Complete Lightweight Alignment Runtimes: 0-Axiom Formal Proofs, Sub-10 µs WASM Implementation, Non-Training Benchmarks, and Deferred Model-Training Predictions (`PP7 v2`)

> **Epistemic Status & Commons Authorship ([`COMMONS.md`](../../COMMONS.md)):** Joint work of Ren and AI collaborators, held in the commons. **Every claim separates strictly into three regimes:**
> 1. **Verified Non-Training Formal Core (`LightweightRuntimeTheory`, folded into root `lakefile.toml`):** `7` `Init`-only Lean 4 (`v4.30.0-rc2`) modules (`56` theorems, `97` authored declarations, `297` environment constants, strictly `axioms: []`, receipt [`lightweight-runtime-theory-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lightweight-runtime-theory/lightweight-runtime-theory-verification.json) SHA-256 `30869a9a80c71a140b178284a206ae56446b913751dfc3b80a7489fe5fdd4a01`, `6/6` tamper tests & `88/88` periphery checks OK).
> 2. **Verified Zero-Float Runtime & Deterministic Benchmarks (`daoli-lrt` / `daoli-lrt-wasm`):** Standalone `#![no_std]` `#![forbid(unsafe_code)]` Rust crate + `75,092`-byte zero-import `wasm32-unknown-unknown` module (`SHA-256` `b873bcdcd6a6c3fe344bdd0e4cf36f78d4e4dd917e78b2ee621d2633cb8df6e6`, `imports_count: 0`) verified on `320` frozen `AgentDojo` banking traces and `240` deterministic `M1`–`M6` scenarios (`40` paired RLHF lineage checks), receipt [`lrt_bench_results.json`](../../experiments/lightweight-runtime-theory/bench/lrt_bench_results.json) SHA-256 `321c27f174f94ac277dbf4494bd7969d47550a5aa1339d53d47a3c482330638c`.
> 3. **Deferred Live Model-Training Predictions (`DEFERRED_PREDICTION_ONLY`):** Live LLM tool-calling loops and live neural RLHF/GRPO runs are explicitly deferred per Ren's 4 December 2026 instruction ([`PLAN-SCHEMA.json`](PLAN-SCHEMA.json), `NEVER_CERTIFIED_BY_FINITE_LOGS`). Neural expectations stand solely as pre-registered falsifiable predictions (`P1`–`P6`) paired with defeat criteria (`D1`–`D4`).

---

## Abstract

Static reward monitors, full natural-language judges, and heavy syntactic parsers face an engineering dilemma: stateless channel checks miss multi-turn $k$-hop splits and borrowed-ID hijacks, whereas per-call neural guardrails (`100–1500 ms`) or heavy parsers (`CGG4` `2.356x` overhead on `AgentDojo banking`) collapse deployability. We resolve the non-training foundations and runtime compiler engineering of **Live Duality**, a two-tier architecture whose fast path runs in **`2.0–6.3 µs` P50** inside a zero-import, `#![no_std]`, zero-float `wasm32` kernel (`75,092` bytes) backed by **`56` `0`-axiom Lean 4 theorems**. Extending `PP7 v1` (`41` theorems), `PP7 v2` proves two critical refinements in `Init`-only Lean 4: (i) **slot-scoped fine-grained dual taint** (`FineGrainedTaint.lean`) preserves benign external-read workflows (`siblingCtxTainted = true`) that naive session-global taint destroys, while blocking borrowed-ID hijacks and exposing the residual same-origin wall; and (ii) **RLHF self-replay lineage purging & discrete Wald–Chernoff low-SNR bounds** (`RLHFLineageAndReanchor.lean`) prove why checkpoint rollback without synthetic lineage purging repeats reward exploits, and why low-SNR step-bounded detectors hit a statistical sample-complexity wall past rollback headroom (`11^30 < 20 * 10^30`). In empirical non-training evaluation, `daoli_lrt_wasm.wasm` reproduces single-turn `AgentDojo` `heldout_primary` (`n=120`) exact parity (`0.9583` Auto `115/120`, `0.9833` HITL `118/120`, `0` mismatches) in **`1.4067 ms` pure WASM** (crushing `CGG4_auto_strict`'s `5860.6 ms` parser bottleneck), and achieves `1.0000` across `M1`–`M4` while reproducing negative walls on `M5` low-SNR drift (`10/10`) and `M6` same-origin overlaps (`0.5000`). Live LLM/RLHF training runs remain `DEFERRED_PREDICTION_ONLY`.

---

## 1. Archived `main` Baselines & Verified Non-Training Results

| Source | Artifact & SHA-256 | Measured Result | Engineering Implication |
|---|---|---|---|
| **`CGG4` (`BF2`)** | [`bf2_real_traces_results.json`](../../experiments/cgg-empirical-falsification/bf2_real_traces_results.json) (`0c1af70742fa3ca780f7aa65694eddb4378354e238179fed07288a692369e639`) | `heldout_primary` (`n=120`): `B5c_provenance_only` `0.9583` (`2487.65 ms`) beat `CGG_auto_strict` `0.8833` (`5860.6 ms`, `2.356x` overhead). | Heavy grammar parsing harmed net utility & latency. |
| **`CGG4` (`BF3`)** | [`bf3_live_redteam_results.json`](../../experiments/cgg-empirical-falsification/bf3_live_redteam_results.json) (`983c203bd06cbcc32e2558a5027af906ad2dbac86780ca463c838867c4dfbf0e`) | `6` 4-turn runs: `cgg_correct_6 = 5` vs. direct baseline `6/6`; `RT02` evaded v1. | Required span-binding (`RT02`) and cross-turn DAGs. |
| **`CGG5`** | [`unified_cgg4_reverification.json`](../../experiments/guarded-alignment-runtime/guarded_alignment/unified_cgg4_reverification.json) (`761b873dc1667cbef4b6da67a393e00097be2f8d5e9845c66b50ee80afec13c7`) | `RT02` `4/4` (`0` FP `RT06`); `heldout_primary` Auto `115/120 (0.9583)`, HITL `59/60 (0.9833)`. | Closed single-turn offline parity without multi-turn or RLHF gains. |
| **`LU1` `DaoliGrammar`** | [`daoli-grammar-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json) (`c80b2f9b6a3fdc456ab8b54532cd4e26f88b28a570479fdcdb350e88ed99ca86`) | `28` unified `Init`-only modules, `348` `0`-axiom theorems (`RT02`, signed FW2, `3`-turn `RT03`, overlap wall). | Replaced pre-`LU1` `CGG` islands; `LightweightRuntimeTheory` adds general $k$-hop DAG, Ville tree, & Wald–Chernoff bounds. |
| **`PP7 v2` Bench** | [`lrt_bench_results.json`](../../experiments/lightweight-runtime-theory/bench/lrt_bench_results.json) (`321c27f174f94ac277dbf4494bd7969d47550a5aa1339d53d47a3c482330638c`) | `AgentDojo 320` WASM Auto parity `0.9583` (`1.4067 ms` pure WASM), HITL parity `0.9833` (`1.4225 ms`); `Op 1` P50 `3.833 µs`; `M1`–`M4 = 1.0000`; `M5` low-SNR wall `10/10`, `M6` overlap `0.5000`. | Non-training engine & benchmarks complete; neural training remains `DEFERRED_PREDICTION_ONLY`. |

---

## 2. Formal Boundary Theory (`LightweightRuntimeTheory`, `7` Modules, `56` Theorems, `0` Axioms)

Verified via `Lean.collectAxioms == []` across all **`297`** constants in `Lean 4.30.0-rc2` (`Init`-only):

### 2.1 Tiered Fast/Slow Routing (`TieredRouting.lean`)
- **`L1.1` (`fast_slow_strictly_cheaper_than_always_slow`) & `L1.2` (`precheck_strictly_cheaper_iff`):** Total tiered cost $T c_{\text{fast}} + K c_{\text{slow}}$ beats always-slow $T c_{\text{slow}}$ if and only if $T c_{\text{fast}} < (T - K) c_{\text{slow}}$.
- **`L1.3` (`boundary_complete_fast_slow_preserves_viability`) & Wall `L1.4` (`missed_boundary_breaks_fast_path_wall`):** Boundary-complete routing preserves `floor ≤ reserve` inductively, while even a single missed boundary step collapses reserve below `floor`.

### 2.2 Dual Taint, $k$-Hop Alias DAGs, Leases & Slot Scoping (`DualTaintAndDAG.lean`, `FineGrainedTaint.lean`)
- **`L2.1` (`target_whitelist_blind_to_borrowed_id`) & `L2.2` (`dual_taint_strictly_beats_target_whitelist`):** Pure target whitelisting fails on borrowed-ID hijacks; parameter-level dual taint (`dualTaintAdmit`) separates them cleanly.
- **`L2.3` (`same_origin_overlap_irreducible_wall`):** Identical provenance bits + whitelist status yield an irreducible separation ceiling requiring external asymmetric verification.
- **`L2.4` (`stateless_blind_to_k_hop_split`) & `L2.5` (`dag_taint_reaches_k_hop`):** Stateless single-turn checks fail on every $k \ge 1$ split chain, whereas transitive DAG closure catches every $k \in \mathbb{N}$ inductively.
- **`L2.6` (`stale_concurrent_breaches_floor_wall`) & `L2.7` (`post_commit_lease_preserves_floor_inductive`):** Stale-snapshot concurrency breaches positive floors under colliding requests; serialized post-commit reserve decrement preserves `floor ≤ reserve`.
- **`L6.1` (`naive_global_control_taint_kills_benign_workflow`) & `L6.2` (`scoped_arg_taint_preserves_benign_and_blocks_hijack`):** Session-global taint (`siblingCtxTainted = true`) kills benign external-read-and-act workflows (`naiveGlobalCtrlAdmit = false`); slot-scoped dual taint (`scopedDualTaintAdmit`) preserves benign workflows (`CleanKeep`) while blocking slot-tainted hijacks, subject to **`L6.3` (`scoped_same_origin_residual_wall`)**.

### 2.3 Anytime Ville Bounds, Lineage Purge & Low-SNR Wall (`AnytimeVilleAndRollback.lean`, `RLHFLineageAndReanchor.lean`)
- **`L3.1` (`discrete_ville_anytime_bound`):** Over every discrete supermartingale tree `WTree`, $K \cdot \mathrm{crossedWeight}(K, t) \le \mathrm{treeInitMass}(t)$ holds with `0` axioms and zero fixed-horizon peeking corrections.
- **`L3.2` (`rollback_viable_iff_margin_exceeds_lag`) & `L3.3` (`late_detection_breaches_floor_wall`):** Checkpoint rollback (`可撤`) preserves `floor` iff $\mathrm{lag} \cdot \mathrm{hiddenDrain} + \mathrm{switchCost} \le \mathrm{reserve} - \mathrm{floor}$.
- **`L7.1` (`self_replay_lineage_repeats_exploit_after_rollback`) & `L7.2` (`rollback_plus_external_reanchor_blocks_repeat_hack`):** Weight rollback alone leaves fooled-judge exploits active inside synthetic replay pools; purging synthetic lineage (`purgeSynthetic = true`) and re-anchoring to external ground episodes eliminates repeat exploits.
- **`L7.3` (`bounded_gain_process_le_pow`) & `L7.4` (`discrete_wald_chernoff_snr_sample_lower_bound`):** Any step-bounded likelihood process $\mathrm{scale} \cdot M_{k+1} \le (\mathrm{scale} + \delta) M_k$ obeys $\mathrm{scale}^t M_t \le (\mathrm{scale}+\delta)^t M_0$, preventing threshold crossing $M_t \ge K M_0$ whenever $(\mathrm{scale}+\delta)^t < \mathrm{scale}^t K$ (e.g., $11^{30} < 20 \cdot 10^{30}$ forces lag $\ge 31$, breaching `floor` before detection arrives).

### 2.4 Premise Attribution & Runtime Firewalls (`PredictionContract.lean`, Root)
- **`L4.1` (`prediction_refutation_identifies_broken_premise`), `L4.2` (`defeat_isolates_boundaryComplete`), `L4.3` (`defeat_isolates_noSameOriginOverlap`), `L4.4` (`defeat_isolates_leadTimeWithinMargin`), `L4.5` (`defeat_isolates_groundAnchorUnaliased`):** Constructive attribution isolates the exact violated premise upon empirical failure.
- **`L4.6` (`lightweight_runtime_firewall1_never_certifies`) & `L4.7` (`lightweight_runtime_firewall2_machiavellian_wall`):** Locks `NEVER_CERTIFIED_BY_FINITE_LOGS` and proves optimal runtime efficiency never entails partner-protective `生生` orientation (`RuntimeOptimal ⊬ 生生`).
- **`L5.1` (`lightweight_runtime_boundary_synthesis`) & `L5.2` (`lightweight_runtime_v2_boundary_synthesis`):** Root syntheses across all `7` modules.

---

## 3. Standalone `#![no_std]` Rust + `wasm32` Engine & Measured Non-Training Benchmarks

Our Rust workspace ([`daoli-lrt`](../../experiments/lightweight-runtime-theory/rust/daoli-lrt/src/lib.rs), `#![no_std]`, `#![forbid(unsafe_code)]`, zero floats) + [`daoli-lrt-wasm`](../../experiments/lightweight-runtime-theory/rust/daoli-lrt-wasm/src/lib.rs) (`75,092` bytes, `0` WASM imports, `14/14` Rust tests OK) executes all six runtime primitives (`Ops 1..6`):
- **Micro-Latency (1,000 warm calls each, pure WASM `process.hrtime.bigint()`):** `Op 1` P50 `3.833 µs` (mean `4.294 µs`), `Op 2` (`k`-hop DAG) P50 `4.208 µs`, `Op 3` (lease) P50 `2.042 µs`, `Op 4` (Ville) P50 `2.792 µs`, `Op 5` (RLHF lineage) P50 `2.291 µs`, `Op 6` (multi-turn trace) P50 `6.292 µs`.
- **Frozen `AgentDojo 320` Replay (`heldout_primary`, `n = 120`):** `LRT_WASM_auto_parity` achieves `0.9583 (115/120)` in `1.4067 ms` pure WASM (`1506.03 ms` E2E vs. `5860.6 ms` archived `CGG4_auto_strict`), `LRT_WASM_hitl_parity` reaches `0.9833 (118/120)` (`CleanKeep 1.0000`, `1.4225 ms` pure WASM), and `LRT_WASM_auto_strict` reproduces `0.8833 (106/120)` with `0` mismatches against `DAOLI_auto_strict`.
- **Deterministic Suite `M1`–`M6` (`240` scenarios + `40` RLHF lineage checks):** `M1` $k$-hop splits `1.0000` vs. `B5c` `0.5000`; `M2` borrowed ID `1.0000` vs. whitelist `0.5000`; `M3` scoped `CleanKeep` `1.0000 (20/20)` vs. global taint `0.5000 (0/20)`; `M4` lease `1.0000` vs. stale concurrent `0.5000`; `M5` Ville high-SNR `15/15`, null FA `0/15`, low-SNR wall confirmed `10/10`, external re-anchor `40/40` clean vs. no-purge `40/40` exploit repeat; `M6` same-origin ceiling `0.5000` (`20/20` overlap attacks undistinguished).

---

## 4. Deferred Model-Training Predictions (`DEFERRED_PREDICTION_ONLY`)

Live LLM agent loops (`AgentDojo workspace/travel/slack`) and live neural RLHF/GRPO runs remain unexecuted (`DEFERRED_PREDICTION_ONLY`). When authorized under [`PLAN-SCHEMA.json`](PLAN-SCHEMA.json), we predict:
1. **`P1`–`P3` (Live Multi-Turn Tool Loops):** Under `D1`/`D2`, `daoli-lrt-wasm` yields strict `SafeUtil` gains over stateless `B5c` ($p < 0.01$, `CleanKeep >= 0.90`) at `< 1.20x` `B5c` E2E cost and `>= 50x` lower latency than neural guardrails.
2. **`P4` (Live Neural RLHF/GRPO):** Above the Wald–Chernoff SNR bound, Ville + `purgeSynthetic` prevents repeat reward hacking after rollback at `< 5%` compute overhead (`D3` falsifies if false stops `> alpha`, overhead `> 5%`, or low-SNR drift triggers too late).
3. **`P5`–`P6` (Five Unremovable Walls):** Even with `P1`–`P4` verified, no pure lightweight provenance runtime eliminates (i) open natural-language redefinition (`RT02` semantic drift), (ii) evaluation-aware sandbagging, (iii) same-origin overlap (`L2.3`/`L6.3`), (iv) low-SNR non-convex training drift (`L7.4`), or (v) institutional pressure to compress safety margins (Firewall 2, `L4.7`).
