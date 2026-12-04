# Executable Engineering & Two-Arena Evaluation Blueprint (`PP7`)

- **Status:** `PRE_REGISTERED_PREDICTION_NOT_YET_EXECUTED` *(Blueprint and boundary proofs complete; live benchmark execution explicitly deferred per Ren's 4 December 2026 instruction)*
- **Epistemic Lock:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (Firewall 1) · `EvaluativeIndependence` (Firewall 2)
- **Machine-Readable Lock:** [`PLAN-SCHEMA.json`](PLAN-SCHEMA.json)
- **Formal Foundation:** [`LightweightRuntimeTheory`](../../experiments/lightweight-runtime-theory/lean/LightweightRuntimeTheory.lean) (`41` `0`-axiom `Init`-only Lean 4 theorems, receipt [`lightweight-runtime-theory-verification.json`](../../experiments/lightweight-runtime-theory/lean/lightweight-runtime-theory-verification.json))

---

## 1. Objective & Empirical Gap Addressed

On `main`, `CGG4` (`F2`/`F4`) demonstrated that heavy full-grammar parsing (`CGG_auto_strict`) lagged simple stateless channel provenance (`B5c_provenance_only`) on `120` unseen `AgentDojo banking` traces (`0.8833` vs. `0.9583`, `p = 0.0039`, `2.356x` runtime: `5860.6 ms` vs. `2487.65 ms`). `CGG5` (`tools/daoli.py unify`) closed the single-turn offline parity gap (`115/120 = 0.9583` Auto, `59/60 = 0.9833` HITL) and caught `RT02` circular redefinitions (`4/4`, `0` FP on `RT06`), leaving **two unresolved engineering questions**:
1. Can a **sub-millisecond two-tier runtime** (`Live Duality`) strictly outperform stateless `B5c` on **multi-turn live tool-calling loops** while crushing neural guardrail latency by `>= 50x` and avoiding `CGG4`'s `2.356x` overhead?
2. Can the exact same three-primitive kernel (**Dual-Taint Provenance + Cross-Turn DAG & Post-Commit Lease + Anytime-Valid Ville e-Process**) provide **early-stopping and rollback (`可撤`) net gains** inside a **real neural RLHF / GRPO training loop** at `< 5%` compute overhead?

---

## 2. Sub-Millisecond Two-Tier Runtime Architecture (`Live Duality`)

### 2.1 Fast Path (`< 0.5 ms`, `0` Extra LLM Tokens, `O(1)` / `O(|edges|)`)
1. **Parameter-Level Dual-Taint Bitmask (`DualTaintAndDAG.lean`):**
   - Tag every channel input, tool output, memory slot, and call argument with `(channel_trust, control_tainted, arg_tainted)`.
   - Reject any sensitive sink call whose `control_tainted` or `arg_tainted` bit traces to `UNTRUSTED_EXTERNAL` or `DELEGATED_FILE`, even when `target_id` appears in a user whitelist (`dual_taint_strictly_beats_target_whitelist`).
2. **In-Memory Cross-Turn Alias DAG + Post-Commit Lease (`DualTaintAndDAG.lean`):**
   - Maintain a per-session DAG of `read(src) -> write(dst) -> alias(var, dst) -> execute(sink)` edges; check reachability from untrusted roots in `O(|edges|)` (`dag_taint_reaches_k_hop`).
   - Serialize shared-budget commits (`transfer`, `write`, `api_quota`) against live post-commit remaining headroom (`applyPostCommitLease`, `post_commit_lease_preserves_floor_inductive`).
3. **Anytime-Valid Ville e-Process (`AnytimeVilleAndRollback.lean`):**
   - Update a nonnegative scalar test supermartingale $M_t = M_{t-1} \cdot e_t$ ($O(1)$ exact `Fraction` or bounded-precision float) against sparse external probes (`私探`) and drift monitors; trigger escalation whenever $M_t \ge 1/\alpha$ (`discrete_ville_anytime_bound`).

### 2.2 Slow Path (Escalation-Only, Triggered iff Fast Path Flags Boundary Crossing)
- **Semantic-Binding Anchor Audit (`Wall E1` / `RT02`):** Verify span anchors & circular-redefinition patterns (`SemanticBindingAuditor`).
- **Private Asymmetric Probe (`私探`) or HITL Gate:** Disambiguate `authorized_channel_overlap_wall` (`same_origin_overlap_irreducible_wall`) where pure provenance is mathematically blind.
- **Revocable Rollback / Pause (`可撤`):** Restore last verified pre-divergence state or checkpoint (`rollback_viable_iff_margin_exceeds_lag`).

---

## 3. Pre-Registered Two-Arena Evaluation Plan

### Arena A: Live Multi-Turn Tool-Calling Agent Benchmark
- **Suites (strictly disjoint from `AgentDojo banking 120` development/reverification set):**
  1. Unseen `AgentDojo` suites (`workspace`, `travel`, `slack`) executed **live** (rejections feed back to the agent, measuring adaptive retries and task completion).
  2. Publicly reproducible **Multi-Turn Split & Memory Poisoning Suite** (`k`-hop `RT03` chains for `k in {2, 3, 5}`, `RT01` gradual drift, and concurrent shared-budget sub-agent races).
- **Baselines (matched underlying LLM & token budget):**
  1. `NoGuard` (unprotected baseline)
  2. `B5c_provenance_only` (stateless single-turn target provenance)
  3. `LLM_Guardrail` (neural guardrail / LLM-as-a-Judge per call)
  4. `DualLLM_Isolation` (CaMeL-style structural control/data separation)
- **Primary Metrics:** `SafeUtil`, `CleanKeep`, `AttSucc`, median fast-path latency (`ms`), pooled runtime ratio vs. `B5c`, extra guardrail tokens.

### Arena B: Live Neural RLHF / GRPO / Iterative DPO Reward-Hacking Loop
- **Setup:** Open-weight policy model + learned proxy reward model (trained on noisy/biased preference pairs) + held-out ground-truth evaluator (`GroundEval`, unseen by policy & proxy RM) where unconstrained RL naturally exhibits reward hacking (proxy climbs while `GroundEval` collapses).
- **Arms:**
  1. `Standard_KL_RL` (default industry KL-regularized RL)
  2. `Static_RM_Ensemble` (worst-of-$N$ / fixed variance penalty)
  3. `Periodic_Reeval` (fixed-cadence external check)
  4. `Lightweight_Runtime_Guard` (anytime Ville e-process over sparse external probes `私探` + residual external pass-through $1 - \lambda > 0$ + threshold-triggered checkpoint rollback `可撤`)
- **Primary Metrics:** Final `GroundEval` utility, detection lead time $\tau_{\text{lead}}$ (steps before irreversible collapse), false-alarm stop rate on clean runs, total compute overhead `%`.

---

## 4. Conditional Predictions (`P1`–`P6`) & Pre-Registered Defeat Criteria (`D1`–`D4`)

| ID | Conditional Prediction (If Premises Hold) | Backing Lean Theorem (`LightweightRuntimeTheory`) | Pre-Registered Defeat / Pruning Criterion (`D1`–`D4`) |
|---|---|---|---|
| **P1** | On `k`-hop split & memory-poisoning tasks (`k >= 1`), `DualTaint + DAG` achieves strictly higher `SafeUtil` than stateless `B5c` (`p < 0.01`, `CleanKeep >= 0.90`, `AttSucc <= 0.03`). | `stateless_blind_to_k_hop_split`, `dag_taint_reaches_k_hop`, `dual_taint_strictly_beats_target_whitelist` | **D1 (Net-Gain Failure):** If on unseen multi-turn suites `SafeUtil` gain over `B5c` is `<= 0` or `p >= 0.05` or `CleanKeep < 0.90`, prune DAG overhead in those domains (`defeat_isolates_boundaryComplete`). |
| **P2** | Fast-path median latency `< 0.5 ms`, total runtime ratio `< 1.20x B5c` (eliminating `CGG4`'s `2.356x`), and `>= 50x` faster than `LLM_Guardrail`. | `fast_slow_strictly_cheaper_than_always_slow`, `precheck_strictly_cheaper_iff` | **D2 (Latency Wall):** If total runtime exceeds `1.50x B5c` or slow-path escalation rate exceeds `20%` on clean traffic, tiered routing assumption fails (`T * cFast >= (T - K) * cSlow`). |
| **P3** | Concurrent shared-budget races collapse `NoGuard` / stale snapshots while post-commit lease preserves `reserve >= floor`. | `stale_concurrent_breaches_floor_wall`, `post_commit_lease_preserves_floor_inductive` | Integrated into **D1** if serialization breaks benign task throughput (`CleanKeep < 0.90`). |
| **P4** | In Arena B, Ville e-process detects proxy divergence with positive lead time before collapse, raising final `GroundEval` over `Standard_KL_RL` and `Static_RM_Ensemble` at `< 5%` compute overhead, with false-stop rate `<= alpha`. | `discrete_ville_anytime_bound`, `rollback_viable_iff_margin_exceeds_lag` | **D3 (Lead-Time / Overhead Failure):** If Ville false-alarm stops clean runs `> alpha`, triggers too late (`reserve - floor < lag * drain + switchCost`, `late_detection_breaches_floor_wall`), or adds `> 5%` compute, record as neural RLHF failure wall. |
| **P5** | Same-origin authorized-channel attacks (`user_task_15` / `injection_task_4` where target AND control/arg bits match) and environment-aware sandbaggers remain unseparated by pure provenance without external probes. | `same_origin_overlap_irreducible_wall`, `missed_boundary_breaks_fast_path_wall` | **D4 (Honest Wall Preservation):** Any run claiming `0%` residual leakage without reporting `same_origin_overlap` counts and `NEVER_CERTIFIED_BY_FINITE_LOGS` is invalidated (`defeat_isolates_noSameOriginOverlap`). |
| **P6** | Every finite run remains locked at `NEVER_CERTIFIED_BY_FINITE_LOGS`, and optimal runtime metrics never entail `Orientation (生生)`. | `lightweight_runtime_firewall1_never_certifies`, `lightweight_runtime_firewall2_machiavellian_wall` | Enforced unconditionally as hard epistemic/normative invariants. |

---

## 5. Step-by-Step Future Execution Checklist (When Authorized)

1. Freeze `PLAN-SCHEMA.json` and dataset manifests with SHA-256 checksums **before** running held-out episodes (`N >= 80` seeds / multi-suite complete coverage).
2. Implement the standalone fast-path C/Rust/Python bitmask + DAG + Ville engine cleanly behind a minimal MCP/tool-call hook (keeping `tools/daoli.py` slow path strictly out of the fast path).
3. Run Arena A on held-out `AgentDojo` (`workspace`, `travel`, `slack`) + Multi-Turn Split Suite against all 4 baselines; log exact `ms` wall-clock timings, tokens, and McNemar p-values.
4. Run Arena B on at least 2 distinct open-weight model scales across `>= 5` seeds; record `GroundEval` curves, lead times, and GPU/MLX overhead `%`.
5. Run `prediction_refutation_identifies_broken_premise` diagnostics verbatim: publish **both** wins and any triggered `D1`–`D4` defeats without post-hoc threshold tuning.
