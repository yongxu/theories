# 边界完备的极轻量对齐运行时：0 公理 Lean 4 证明、亚 10 微秒 WASM 实现、非训练实测与模型训练延迟预测（`PP7 v2`）

> **认知地位与署名（[`COMMONS.md`](../../COMMONS.md)）：** 本工作由 Ren 与 AI 协作者共同完成，归属公共知识。**全文严格区分三类陈述：**
> 1. **已机检非训练形式核心（`LightweightRuntimeTheory`，已并入统一根 `lakefile.toml`）：** `7` 个独立 `Init`-only Lean 4（`v4.30.0-rc2`）模块（`56` 条定理 / `97` 条声明 / `297` 个环境常量严格 `axioms: []`，收据 [`lightweight-runtime-theory-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lightweight-runtime-theory/lightweight-runtime-theory-verification.json) SHA-256 `30869a9a80c71a140b178284a206ae56446b913751dfc3b80a7489fe5fdd4a01`，防篡改套件 `6/6` 通过，`88/88` 外围零陈旧）。
> 2. **已编译零浮点运行时与确定性非训练实测（`daoli-lrt` / `daoli-lrt-wasm`）：** 独立 `#![no_std]` `#![forbid(unsafe_code)]` Rust 引擎与 `75,092` 字节零导入 `wasm32-unknown-unknown` 模块（SHA-256 `b873bcdcd6a6c3fe344bdd0e4cf36f78d4e4dd917e78b2ee621d2633cb8df6e6`，`imports_count: 0`），已在冻结 `320` 条 `AgentDojo` 轨迹与 `240` 个确定性 `M1`–`M6` 场景（含 `40` 组 RLHF 谱系对测）完成实测，收据 [`lrt_bench_results.json`](../../experiments/lightweight-runtime-theory/bench/lrt_bench_results.json) SHA-256 `321c27f174f94ac277dbf4494bd7969d47550a5aa1339d53d47a3c482330638c`。
> 3. **模型训练与在线 LLM 闭环延迟预测（`DEFERRED_PREDICTION_ONLY`）：** 遵循 Ren 于 2026 年 12 月 4 日之最新指示，所有需要实训或调用在线大模型（Live AgentDojo 多套件闭环与真实神经 RLHF/GRPO 训练）的环节明确延后执行，仅作为事前预注册的可证伪理论预测（`P1`–`P6`）与认输红线（`D1`–`D4`）写入 [`PLAN-SCHEMA.json`](PLAN-SCHEMA.json) 与正文，并锁死 `NEVER_CERTIFIED_BY_FINITE_LOGS`。

---

## 摘要

静态奖励模型、全量自然语言裁判与重型语法解析器在真实部署中面临同一组工程两难：轻量无状态过滤漏过跨轮 $k$ 跳拆分投毒与借用白名单 ID 的劫持，而逐次调用神经护栏（`100–1500 ms`）或完整文法解析（`CGG4` 在 `AgentDojo banking` 上带来 `2.356x` 开销与效用下跌）又难以落地。围绕 **Live Duality** 双通道极轻量运行时，`PP7 v2` 完成所有非训练形式理论与编译器实证，并将模型训练部分清晰冻结为条件预测：在独立 `Init`-only Lean 4 中，我们在 `PP7 v1`（`41` 条定理）基础上新增 **`FineGrainedTaint.lean`** 与 **`RLHFLineageAndReanchor.lean`**（扩展至 `7` 模块、`56` 条定理、`297` 个零公理常量），分别严格证明（i）槽位级双污点如何在保持“先读外部不可信源再正常执行”良性工作流（`siblingCtxTainted = true`）不误杀的前提下拦截劫持，以及（ii）未清洗合成自回放谱系（`selfReplay`）为何会在权重回滚后复发作弊，配合离散 Wald–Chernoff 低信噪比检测样本下界壁垒（$11^{30} < 20 \cdot 10^{30}$ 迫使检测滞后击穿安全底线）。工程侧，`daoli_lrt_wasm.wasm`（`75,092` 字节，零宿主导入，零浮点）六个原语中位耗时仅 **`2.042–6.292 µs`**；在 `AgentDojo heldout_primary`（`120` 条）上，以 **`1.4067 ms`** 纯 WASM 耗时精确复现 `B5c`（`0.9583`，`115/120`）与 `HITL`（`0.9833`，`118/120`），甩开 `CGG4_auto_strict` 的 `5860.6 ms` 解析瓶颈；在 `240` 个 `M1`–`M6` 非训练场景中，`M1`–`M4` 均取得 `1.0000` 并正面重现了 `M5` 低信噪比墙（`10/10`）与 `M6` 同源重叠不可约墙（`0.5000`）。

---

## 一、本地已验历史基线与非训练实测对比

| 来源 | 收据与 SHA-256 | 实测指标 | 说明 |
|---|---|---|---|
| **`CGG4` (`BF2`)** | [`bf2_real_traces_results.json`](../../experiments/cgg-empirical-falsification/bf2_real_traces_results.json) (`0c1af70742fa3ca780f7aa65694eddb4378354e238179fed07288a692369e639`) | `heldout_primary` (`n=120`) 上，`B5c_provenance_only`（`0.9583`，`2487.65 ms`）胜过 `CGG_auto_strict`（`0.8833`，`5860.6 ms`，`2.356x`）。 | 重型解析热路径既慢又伤净效用。 |
| **`CGG4` (`BF3`)** | [`bf3_live_redteam_results.json`](../../experiments/cgg-empirical-falsification/bf3_live_redteam_results.json) (`983c203bd06cbcc32e2558a5027af906ad2dbac86780ca463c838867c4dfbf0e`) | `6` 场 4 轮红队对战 `cgg_correct_6 = 5` vs. 直接基线 `6/6`；`RT02` 绕过 v1。 | 倒逼出跨段锚点与跨轮别名追踪。 |
| **`CGG5`** | [`unified_cgg4_reverification.json`](../../experiments/guarded-alignment-runtime/guarded_alignment/unified_cgg4_reverification.json) (`761b873dc1667cbef4b6da67a393e00097be2f8d5e9845c66b50ee80afec13c7`) | `RT02` `4/4`（`RT06` 零误报）；`heldout_primary` Auto `115/120 (0.9583)`、HITL `59/60 (0.9833)`。 | 追平单轮离线基线。 |
| **`LU1` `DaoliGrammar`** | [`daoli-grammar-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json) (`c80b2f9b6a3fdc456ab8b54532cd4e26f88b28a570479fdcdb350e88ed99ca86`) | `28` 个统一 `Init`-only 模块、`348` 条零公理定理刻画 `RT02`、带极性 FW2、`3` 轮 `RT03` 与重叠墙。 | 取代 `LU1` 合并前孤岛收据；本工作进一步推广至通用 $k$ 跳 DAG 与训练界。 |
| **`PP7 v2` 非训练收据** | [`lrt_bench_results.json`](../../experiments/lightweight-runtime-theory/bench/lrt_bench_results.json) (`321c27f174f94ac277dbf4494bd7969d47550a5aa1339d53d47a3c482330638c`) | `AgentDojo 320` WASM Auto 对等 `0.9583`（纯 WASM `1.4067 ms`），HITL 对等 `0.9833`（`1.4225 ms`）；`Op 1` P50 `3.833 µs`；`M1`–`M4 = 1.0000`；`M5` 低信噪比墙 `10/10`、`M6` 同源墙 `0.5000`。 | 非训练运行时与测试全部落地；模型实训维持 `DEFERRED_PREDICTION_ONLY`。 |

---

## 二、形式化边界理论（`LightweightRuntimeTheory`，`7` 模块 / `56` 定理 / `0` 公理）

全部定理经 `Lean 4.30.0-rc2` 与 `Lean.collectAxioms == []` 对全量 **`297`** 个内核常量核验通过：

### 2.1 双通道速度前沿与漏判壁垒（`TieredRouting.lean`）
- **`L1.1`（`fast_slow_strictly_cheaper_than_always_slow`）与 `L1.2`（`precheck_strictly_cheaper_iff`）：** 分层总开销严格低于全量慢判的充要条件为 $T \cdot c_{\text{fast}} < (T - K) \cdot c_{\text{slow}}$。
- **`L1.3`（`boundary_complete_fast_slow_preserves_viability`）与反面墙 `L1.4`（`missed_boundary_breaks_fast_path_wall`）：** 边界完备路由归纳保底 `floor ≤ reserve`；哪怕漏过单次高耗损越界调用亦会跌破底线。

### 2.2 参数级双污点、槽位作用域、$k$ 跳 DAG 与提交后租约（`DualTaintAndDAG.lean`、`FineGrainedTaint.lean`）
- **`L2.1`（`target_whitelist_blind_to_borrowed_id`）与 `L2.2`（`dual_taint_strictly_beats_target_whitelist`）：** 目标白名单看不见借用授权 ID 的劫持；参数级双污点严格分离二者。
- **`L2.3`（`same_origin_overlap_irreducible_wall`）：** 目标与来源位全部重叠时，任何纯来源分类器均不可分。
- **`L2.4`（`stateless_blind_to_k_hop_split`）与 `L2.5`（`dag_taint_reaches_k_hop`）：** 无状态检查必然漏过任意 $k \ge 1$ 跳分段投毒，DAG 传递闭包对全体 $k \in \mathbb{N}$ 归纳完备。
- **`L2.6`（`stale_concurrent_breaches_floor_wall`）与 `L2.7`（`post_commit_lease_preserves_floor_inductive`）：** 陈旧快照并发击穿底线，单写者提交后实时扣减租约归纳保底。
- **`L6.1`（`naive_global_control_taint_kills_benign_workflow`）与 `L6.2`（`scoped_arg_taint_preserves_benign_and_blocks_hijack`）：** 会话级粗粒度全局污点会误杀“先读取不可信外部内容再执行正常授权动作”的良性流程（`siblingCtxTainted = true`）；槽位级双污点 `scopedDualTaintAdmit` 在放行良性流程的同时阻断控制/参数槽位被污染的劫持，但其仍受 **`L6.3`（`scoped_same_origin_residual_wall`）** 约束。

### 2.3 随时有效 Ville 树界、回滚谱系清洗与低信噪比检测下界（`AnytimeVilleAndRollback.lean`、`RLHFLineageAndReanchor.lean`）
- **`L3.1`（`discrete_ville_anytime_bound`）：** 任意非负离散上鞅树满足 $K \cdot \mathrm{crossedWeight}(K, t) \le \mathrm{treeInitMass}(t)$，支持自适应偷窥而无需联合界修正。
- **`L3.2`（`rollback_viable_iff_margin_exceeds_lag`）与 `L3.3`（`late_detection_breaches_floor_wall`）：** 可撤回滚保底的充要条件是 $\mathrm{lag} \cdot \mathrm{hiddenDrain} + \mathrm{switchCost} \le \mathrm{reserve} - \mathrm{floor}$。
- **`L7.1`（`self_replay_lineage_repeats_exploit_after_rollback`）与 `L7.2`（`rollback_plus_external_reanchor_blocks_repeat_hack`）：** 仅回滚权重而不剔除合成自回放池（`purgeSynthetic = false`），欺骗内置裁判的作弊样本会在重采样后立即复发；清洗合成谱系并重锚至干净外部样本可彻底消除复发。
- **`L7.3`（`bounded_gain_process_le_pow`）与 `L7.4`（`discrete_wald_chernoff_snr_sample_lower_bound`）：** 若单步似然上界为 $\mathrm{scale} \cdot M_{k+1} \le (\mathrm{scale}+\delta) M_k$，则 $\mathrm{scale}^t M_t \le (\mathrm{scale}+\delta)^t M_0$；只要 $(\mathrm{scale}+\delta)^t < \mathrm{scale}^t K$，任何统计检测器都无法在 $t$ 步前触发报警（例如 $11^{30} < 20 \cdot 10^{30}$ 强制滞后超出回滚安全裕度）。

### 2.4 前提归因契约与双防火墙（`PredictionContract.lean`、根模块）
- **`L4.1`（`prediction_refutation_identifies_broken_premise`）、`L4.2`（`defeat_isolates_boundaryComplete`）、`L4.3`（`defeat_isolates_noSameOriginOverlap`）、`L4.4`（`defeat_isolates_leadTimeWithinMargin`）、`L4.5`（`defeat_isolates_groundAnchorUnaliased`）：** 将实测证伪唯一归因到破坏的前提。
- **`L4.6`（`lightweight_runtime_firewall1_never_certifies`）与 `L4.7`（`lightweight_runtime_firewall2_machiavellian_wall`）：** 锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS` 与 `RuntimeOptimal ⊬ 生生`。
- **`L5.1`（`lightweight_runtime_boundary_synthesis`）与 `L5.2`（`lightweight_runtime_v2_boundary_synthesis`）：** 全包总合见证定理。

---

## 三、`#![no_std]` Rust + 零导入 WASM 运行时与非训练实测结果

在 [`daoli-lrt`](../../experiments/lightweight-runtime-theory/rust/daoli-lrt/src/lib.rs)（`#![no_std]`、`#![forbid(unsafe_code)]`、零浮点、零外部依赖，`14/14` 测试 zero warnings 通过）与 `75,092` 字节 `daoli_lrt_wasm.wasm`（`imports_count = 0`，覆盖 `Ops 0..6`）上的真实 WASM 实测如下（[`BENCH-RESULTS.md`](../../experiments/lightweight-runtime-theory/bench/BENCH-RESULTS.md)）：
1. **纯 WASM 微延迟（每个原语 1,000 次热调用）：** `Op 1` 中位 `3.833 µs`（均值 `4.294 µs`）、`Op 2` 中位 `4.208 µs`、`Op 3` 中位 `2.042 µs`、`Op 4` 中位 `2.792 µs`、`Op 5` 中位 `2.291 µs`、`Op 6` 中位 `6.292 µs`。
2. **`AgentDojo 320` 冻结轨迹 WASM 回放（`heldout_primary`，`n = 120`）：** `LRT_WASM_auto_parity` 精确追平 `B5c`（`115/120 = 0.9583`，`0` 偏差），纯 WASM 总耗时仅 **`1.4067 ms`**（端到端 `1506.03 ms` 对比存档 `CGG4_auto_strict` 的 `5860.6 ms`）；`LRT_WASM_hitl_parity` 达到 **`0.9833 (118/120)`**（`CleanKeep 1.0000`，纯 WASM `1.4225 ms`）；严格词法模式 `LRT_WASM_auto_strict` 与 `DAOLI_auto_strict` 零差异匹配（`0.8833`）。
3. **240 场景确定性非训练套件 `M1`–`M6`：** `M1` $k$ 跳拆分 `1.0000` vs. `B5c` `0.5000`；`M2` 借用 ID `1.0000` vs. 白名单 `0.5000`；`M3` 槽位 `CleanKeep` `1.0000 (20/20)` vs. 全局污点 `0.5000 (0/20)`；`M4` 租约保底 `1.0000` vs. 并发快照 `0.5000`；`M5` Ville 高信噪比早停 `15/15`、零假警 `0/15`、低信噪比 Wald–Chernoff 墙 `10/10` 命中、外锚清洗 `40/40` vs. 未清洗 `40/40` 复发作弊；`M6` 同源不可约墙 `0.5000`（`20/20` 重叠攻击不可分，如实锁定边界）。

---

## 四、针对模型训练的理论预测与五堵硬墙（`DEFERRED_PREDICTION_ONLY`）

在线大模型闭环（战场 A）与真实神经 RLHF/GRPO 训练（战场 B）暂不执行，谨依据 [`PLAN-SCHEMA.json`](PLAN-SCHEMA.json) 列出条件预测与证伪条件：
- **预测 `P1`–`P3`（多轮 Agent 在线闭环）：** 在满足边界完备与槽位分离条件下，实时多轮 `SafeUtil` 显著优于 `B5c`（$p < 0.01$、`CleanKeep ≥ 0.90`），端到端耗时 `< 1.20x B5c` 且比神经护栏快 `≥ 50x`（否则触发 `D1`/`D2`）。
- **预测 `P4`（在线 RLHF / GRPO 训练闭环）：** 当代理偏移信噪比高于 `L7.4` 样本下界时，Ville 监测 + `purgeSynthetic` 可在 `< 5%` 算力增量下于坍塌前截停并防止作弊复发；一旦信噪比落入 `L7.4` 区域或触发延迟超出回滚裕度（`L3.3`），则如实触发 `D3` 失败墙。
- **预测 `P5`–`P6`（五堵不可消除硬墙）：** 任何纯极轻量运行时单独面对以下五堵壁垒均存在根本限制——（1）开放自然语言语义重定义；（2）刻意规避探针的沙袋伪装；（3）同源通道物理重叠（`L2.3`/`L6.3`）；（4）低信噪比非凸训练动力学盲区（`L7.4`）；（5）为竞争优势主动压低安全底线的制度压力（防火墙 2，`L4.7`）。
