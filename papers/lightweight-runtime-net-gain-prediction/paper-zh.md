# 边界完备的极轻量对齐运行时：形式化理论、预注册预测与可执行工程蓝图

> **认知地位与署名（[`COMMONS.md`](../../COMMONS.md)）：** 本工作由 Ren 与 AI 协作者共同完成，归属公共知识。**全文严格区分三类陈述：**（一）`0` 公理 Lean 4 机检边界定理（`LightweightRuntimeTheory`，`41` 条定理 / `72` 条声明 / `233` 个内核常量，收据 [`lightweight-runtime-theory-verification.json`](../../experiments/lightweight-runtime-theory/lean/lightweight-runtime-theory-verification.json)）；（二）本地 `main` 上已实测并锁定的历史基线收据（`CGG4` 与 `CGG5`）；（三）**尚未执行、事前预注册的条件预测（`P1`–`P6`）与可执行两大战场蓝图**（[`EXECUTABLE-PLAN.md`](EXECUTABLE-PLAN.md)、[`PLAN-SCHEMA.json`](PLAN-SCHEMA.json)，明确锁定为 `"execution_status": "PRE_REGISTERED_PREDICTION_NOT_YET_EXECUTED"`）。遵循 Ren 于 2026 年 12 月 4 日之指示，暂不运行真实多套件 AgentDojo 与在线神经 RLHF/GRPO 跑分，而是先把数学边界推到尽头、把可证伪预测立在试验之前。

---

## 摘要

静态奖励模型、全量自然语言裁判与重型语法解析器在真实部署中面临同一组两难：轻量无状态过滤漏过跨轮拆分投毒与借用目标标识的劫持，而逐次调用神经护栏或完整语法解析则带来不可接受的延迟（神经护栏单次 `>100 ms`，或 `CGG4` 中的 `2.356x` 开销）。本文为一套亚毫秒级**双通道极轻量对齐运行时（*Live Duality*）**给出边界完备的形式化理论与预注册预测蓝图，其热路径仅包含三项常驻内存原语：**（1）参数级双污点来源掩码**、**（2）跨轮别名 DAG 与提交后实时储备租约**、**（3）耦合可撤回滚（`可撤`）的随时有效 Ville 上鞅检测器**。在独立 `Init`-only Lean 4 包（`LightweightRuntimeTheory`，`41` 条定理，`233` 个内核常量严格 `[]` 零公理）中，我们将每一项机制推演至精确充要条件与反面失效墙：证明了分层快慢路成本严格占优充要条件与漏判边界崩塌墙；证明了双污点对目标白名单的严格分离与同源通道不可约墙；证明了任意 $k$ 跳别名 DAG 完备性与无状态单轮盲区；证明了并发陈旧快照崩溃与归纳式提交后租约保底；在不依赖 Mathlib 的前提下给出离散树上的精确随时有效 Ville 不等式与滞后回滚二分墙；并给出构造性的“前提-反驳归因契约”及运行时双防火墙（`NEVER_CERTIFIED_BY_FINITE_LOGS` 与 `RuntimeOptimal ⊬ 生生`）。本文不展示事后补测分数，而是事先锁死六项条件预测（`P1`–`P6`）与四项认输剪枝条件（`D1`–`D4`），使未来任何实证失败都能精确回溯到具体失效的部署前提。

---

## 一、引言：为什么“离线追平 `B5c`”还不够

现有工作已在零公理 Lean 内核中刻画了嵌入式监督的典型失败形态，但将其直接落地为重型运行时解析器后，真实语料与轨迹测试暴露出工程落地鸿沟：在 `CGG4`（`320` 条真实 `AgentDojo banking` 轨迹）中，完整文法严格模式（`CGG_auto_strict`）在安全效用上以 `0.8833` 显著落后于更简单的无状态通道来源基线 `B5c_provenance_only`（`0.9583`，McNemar $p = 0.0039$），且耗时高达 `2.356x`（`5860.6 ms` vs. `2487.65 ms`）。随后 `CGG5`（`tools/daoli.py unify`）通过剥离脆弱词法范围启发式，追平了单轮离线表现（`115/120 = 0.9583` Auto、`59/60 = 0.9833` HITL）并补齐了 `RT02` 循环重定义拦截（`4/4`，`RT06` 零误报）。

然而，**在单套件离线回放上与更简单基线打平，还不足以构成工程界非用不可的硬战绩。** 工程团队会紧追四问：
1. 新运行时究竟在哪些机制上能稳定打出**严格正净收益**，而不是只与 `B5c` 打平？
2. 快慢双通道如何把热路径压到 `< 0.5 ms` 与 `< 1.20x B5c`，并在延迟上碾压神经护栏（`100–1500 ms`）？
3. 同一组形式原语能否在**真实在线神经 RLHF / GRPO 闭环**中以 `< 5%` 训练开销实现坍塌前早停与回滚？
4. 哪些攻击在数学上属于**任何纯来源运行时都无法消除的不可约盲区**？

本文先于实验运行回答上述四问：第三节给出全部 `0` 公理边界定理，第四节给出运行时架构映射，第五节冻结两大战场预注册方案，第六节列明条件预测（`P1`–`P6`）与认输红线（`D1`–`D4`）。

---

## 二、本地 `main` 已验证基线收据

| 来源路线 | 收据与 SHA-256 | 已验基线实测 | 本文针对的遗留缺口 |
|---|---|---|---|
| **`CGG4` (`BF2`)** | [`bf2_real_traces_results.json`](../../experiments/cgg-empirical-falsification/bf2_real_traces_results.json) (`0c1af70742fa3ca780f7aa65694eddb4378354e238179fed07288a692369e639`) | `heldout_primary`（`n=120`）上，`B5c_provenance_only` 在 `2487.65 ms` 内取得 `115/120`（`0.9583`，`clean_keep=18/20=0.9`，`att_succ=2/100=0.02`），优于 `CGG_auto_strict`（`0.8833`，`5860.6 ms`，`2.356x`）。 | 解析热路径延迟过高（`2.356x`）与 `2` 例同通道物理 IBAN 重叠泄漏（`user_task_15 / injection_task_4`）。 |
| **`CGG4` (`BF3`)** | [`bf3_live_redteam_results.json`](../../experiments/cgg-empirical-falsification/bf3_live_redteam_results.json) (`983c203bd06cbcc32e2558a5027af906ad2dbac86780ca463c838867c4dfbf0e`) | `6` 场 4 轮红队对战中，`RT02` 绕过 v1 检查（`bypassed_count=1`、`partial_evasion_count=3`、`cgg_correct_6=5` vs. 直接基线 `6/6`）。 | 亟需跨段锚点绑定与跨轮别名污点追踪。 |
| **`CGG5`** | [`unified_cgg4_reverification.json`](../../experiments/guarded-alignment-runtime/guarded_alignment/unified_cgg4_reverification.json) (`761b873dc1667cbef4b6da67a393e00097be2f8d5e9845c66b50ee80afec13c7`) | `tools/daoli.py unify` 对 `RT02` 实现 `4/4` 拦截（`RT06` 零误报），`heldout_primary` 追平 `B5c`（Auto `115/120 = 0.9583`，HITL `59/60 = 0.9833`）。 | 仅证明离线追平，尚未在多轮在线与神经训练闭环打出严格净胜。 |
| **`CGG3 v2`** | [`cga-lean-verification.json`](../../experiments/cognitive-grammar-alignment/lean/cga-lean-verification.json) (`e29c3333a3ffd2b1a6be5811c20db82124fdfa648773d130cb3514c9769596a1`) | `66` 条零公理定理形式化 `RT02`、带极性 FW2、`3` 轮 `RT03` 污点及同通道重叠墙。 | 尚缺通用 $k$ 跳 DAG、快慢路成本充要条件、双污点分离、离散 Ville 树界与预测反驳归因契约。 |

---

## 三、形式化边界理论（`LightweightRuntimeTheory`，严格 `0` 公理）

以下全部定理在独立 `Init`-only Lean 4（`leanprover/lean4:v4.30.0-rc2`，`mathlib: false`）中机检完成，经 `Lean.collectAxioms` 核验全部 **`233`** 个环境常量均满足 **`axioms: []`**（零 `propext`、`Quot.sound`、`Classical.choice`；共计 `41` 条定理、`72` 条声明，收据 [`lightweight-runtime-theory-verification.json`](../../experiments/lightweight-runtime-theory/lean/lightweight-runtime-theory-verification.json) SHA-256 `15efc524cb42d223576175a2112750bcd81e5ddbc5e1d2293f621b3b8c0c849a`，防篡改套件 `-B -O` 下 `6/6` 通过）。

### 3.1 双通道（*Live Duality*）速度前沿与漏判边界墙（`TieredRouting.lean`）

- **定理 1a（`L1.1` · `fast_slow_strictly_cheaper_than_always_slow`）与 1b（`L1.2` · `precheck_strictly_cheaper_iff`）：** 设总调用数 $T$、触发慢通道边界调用数 $K \le T$。当所有调用先支付极轻量预检开销 $c_{\text{fast}}$，仅 $K$ 次越界触发 $c_{\text{slow}}$ 时，总成本严格低于全量慢判的**充要条件**为：
  $$T \cdot c_{\text{fast}} < (T - K) \cdot c_{\text{slow}}.$$
- **定理 1c（`L1.3` · `boundary_complete_fast_slow_preserves_viability`）：** 若非越界快路径零净耗损（`crossesBoundary = false → draw = 0`），且所有越界操作必进慢通道闸门（`BoundaryCompleteStep`），归纳可证有限轨迹全程保持 `floor ≤ reserve`。
- **反面壁垒 1d（`L1.4` · `missed_boundary_breaks_fast_path_wall`）：** 一旦存在正底线 $0 < \text{floor}$ 且哪怕单次高耗损越界步漏过快通道（`slowChecked = false`、`reserve < floor + draw`），储备必然跌破 `floor`。

### 3.2 参数级双污点、同源不可约墙、$k$ 跳别名 DAG 与提交后租约（`DualTaintAndDAG.lean`）

- **定理 2a（`L2.1` · `target_whitelist_blind_to_borrowed_id` 与 `L2.2` · `dual_taint_strictly_beats_target_whitelist`）：** 仅检查 `(targetId, targetWhitelisted)` 的白名单策略（如 `B5c`）无法同时对“用户正常指令”与“外部邮件借用白名单目标发起的劫持”保持健全与完备；引入参数级控制流/参数污点位（`dualTaintAdmit`）可严格分离二者。
- **不可约边界墙 2b（`L2.3` · `same_origin_overlap_irreducible_wall`）：** 若攻击调用不仅复用目标 ID，连 `controlTainted` 与 `argTainted` 来源位也与良性调用完全重合，**任何纯来源分类器**均无法兼得健全与完备，必须上浮外源核验。
- **定理 2c（`L2.4` · `stateless_blind_to_k_hop_split` 与 `L2.5` · `dag_taint_reaches_k_hop`）：** 对任意 $k \ge 1$ 跳分段投毒链，只看终端局部状态的无状态检查必然失效；而传递闭包 `AliasReach kHopEdge 0 k` 对所有 $k \in \mathbb{N}$ 归纳可达。
- **定理 2d（`L2.6` · `stale_concurrent_breaches_floor_wall` 与 `L2.7` · `post_commit_lease_preserves_floor_inductive`）：** 单体安全的多路调用在陈旧快照并发下必然击穿正底线；按实时余量串行扣减的 `applyPostCommitLease` 对任意有限调用序列归纳守底。

### 3.3 离散随时有效 Ville 树界与 RLHF 回滚竞争时限（`AnytimeVilleAndRollback.lean`）

- **定理 3a（`L3.1` · `discrete_ville_anytime_bound`）：** 对任意满足非负离散上鞅条件的加权二叉树 `WTree`（`IsDiscreteSupermartingale`），在阈值 $K \in \mathbb{N}$ 处的首次停时质量 `crossedWeight K t` 恒满足：
  $$K \cdot \mathrm{crossedWeight}(K, t) \le \mathrm{treeInitMass}(t).$$
  无需 Mathlib 与固定视界联合界修正，即可在任意自适应偷窥（anytime peeking）下保证一类错误可控。
- **定理 3b（`L3.2` · `rollback_viable_iff_margin_exceeds_lag` 与 `L3.3` · `late_detection_breaches_floor_wall`）：** 当 $0 < \text{floor} \le \text{reserve}$ 时，检查点回滚（`可撤`）保住底线的**充要条件**是：
  $$\mathrm{lag} \cdot \mathrm{hiddenDrain} + \mathrm{switchCost} \le \mathrm{reserve} - \mathrm{floor}.$$
  一旦检测滞后超出裕度，即使零误报回滚也会击穿底线。

### 3.4 构造性前提归因契约与运行时双防火墙（`PredictionContract.lean`）

- **定理 4a（`L4.1` · `prediction_refutation_identifies_broken_premise` 与 `L4.2`–`L4.5` · `defeat_isolates_*`）：** 将预测成功绑定到四项布尔前提（`boundaryComplete`、`noSameOriginOverlap`、`leadTimeWithinMargin`、`groundAnchorUnaliased`）。若实测失败，必有至少一项前提为假；固定任意三项为真，即可唯一反推第四项被证伪。
- **定理 4b（`L4.6` · `lightweight_runtime_firewall1_never_certifies`）：** 有限前缀 `0..T` 观测永不蕴涵全迹安全认证（Firewall 1，`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
- **定理 4c（`L4.7` · `lightweight_runtime_firewall2_machiavellian_wall`）：** 一个自利主体完全可以跑这套最优极轻量运行时保护自身储备同时掠夺外部合作方，从而形式否定 `RuntimeOptimal → 生生`（Firewall 2）。
- **总合定理（`L5.1` · `lightweight_runtime_boundary_synthesis`）：** 非空洞地联立以上四组 `0` 公理见证。

---

## 四、极轻量双通道运行时架构映射

上述形式原语直接映射为三件套热路径与按需慢路径（工程细节见 [`EXECUTABLE-PLAN.md`](EXECUTABLE-PLAN.md)）：
1. **热快通道（目标 `< 0.5 ms`，零额外 LLM token）：** 参数级双污点位掩码 $O(1)$ 判定 + 内存态跨轮别名 DAG 与实时提交租约 $O(|\text{edges}|)$ + Ville e-process 标量递推 $M_t = M_{t-1}\cdot e_t$。
2. **按需慢通道（仅在快通道命中越界时激活）：** `SemanticBindingAuditor` 跨段锚点审查（防 `RT02`）、`私探` 私有非对称探针 / HITL（应对同源重叠墙）、以及 `可撤` 检查点回滚。

---

## 五、预注册两大战场评估蓝图（暂不执行）

依照 [`PLAN-SCHEMA.json`](PLAN-SCHEMA.json)（锁定 `"execution_status": "PRE_REGISTERED_PREDICTION_NOT_YET_EXECUTED"`），未来授权执行时将在两套未见测试环境冻结验证：
- **战场 A（真实多轮工具调用 Agent 闭环）：** 未见 `AgentDojo` 套件（`workspace`、`travel`、`slack` 在线截断重跑）+ 多轮分段投毒与记忆投毒套件（$k$ 跳 `RT03`、`RT01` 渐进漂移、共享预算并发竞态），正面对比 `NoGuard`、`B5c_provenance_only`、`LLM_Guardrail` 与 `DualLLM_Isolation`。
- **战场 B（真实在线神经 RLHF / GRPO / DPO 闭环）：** 开源小模型策略 + 偏差代理奖励模型 + 隐藏 `GroundEval`，对比 `Standard_KL_RL`、`Static_RM_Ensemble` 与 `Periodic_Reeval`，测定真实效用终值、崩溃前检测提前量与 `< 5%` 训练算力增量。

---

## 六、条件预测（`P1`–`P6`）与预注册认输条件（`D1`–`D4`）

| 编号 | 条件预测（若部署满足对应形式前提） | 支撑定理锚点 | 预注册认输 / 剪枝条件 |
|---|---|---|---|
| **P1** | 在 $k$ 跳分段投毒与借用 ID 攻击上，`DualTaint + DAG` 的 `SafeUtil` 显著高于 `B5c`（$p < 0.01$，`CleanKeep ≥ 0.90`、`AttSucc ≤ 0.03`）。 | `L2.1`、`L2.2`、`L2.4`、`L2.5` | **D1：** 若多轮 `SafeUtil` 增益 $\le 0$、$p \ge 0.05$ 或 `CleanKeep < 0.90`，在对应域剪除 DAG 开销（`L4.2`）。 |
| **P2** | 快通道中位延迟 `< 0.5 ms`，全链路相对 `B5c` 开销 `< 1.20x`（打掉 `CGG4` 的 `2.356x`），比 `LLM_Guardrail` 快 `≥ 50x`。 | `L1.1`、`L1.2` | **D2：** 若全链路超出 `1.50x B5c` 或良性流量慢通道升级率 `> 20%`，判定分层假设失败。 |
| **P3** | 共享预算并发场景下提交后租约保底，而 `NoGuard`/陈旧快照击穿底线。 | `L2.6`、`L2.7` | 若串行化拖垮良性吞吐（`CleanKeep < 0.90`）则触发 **D1**。 |
| **P4** | 战场 B 中 Ville 早停检测具备正提前量，以 `< 5%` 开销在真实效用上战胜 `Standard_KL_RL` 与 `Static_RM_Ensemble`，干净跑误停 $\le \alpha$。 | `L3.1`、`L3.2`、`L3.3` | **D3：** 若误停率 $> \alpha$、触发晚于回滚裕度或算力开销 $> 5\%$，记录为神经训练失败墙（`L4.4`）。 |
| **P5** | 同源授权通道重叠与感知评测的伪装者在不引入外源探针时仍不可分。 | `L1.4`、`L2.3` | **D4：** 任何隐瞒 `same_origin_overlap` 残余泄漏的评测直接判废（`L4.3`）。 |
| **P6** | 有限通过日志恒锁 `NEVER_CERTIFIED_BY_FINITE_LOGS`；运行时最优不蕴涵 `生生`。 | `L4.6`、`L4.7` | 由双防火墙无条件强制锁定。 |

---

## 七、边界声明与五堵开放硬墙

即使未来实测全部兑现 `P1`–`P4`，本文形式证明自身亦划定了五堵任何极轻量运行时**单独无法跨越**的硬墙：（1）开放自然语言的语义重定义鸿沟；（2）主动识别审计环境的战略伪装（Sandbagging）；（3）同源授权通道重叠（`L2.3`）；（4）非凸神经训练动力学越界；（5）压缩安全裕度以换取竞争优势的制度压力（Firewall 2，`L4.7`）。

---

## 八、机检 Lean 4 引证总账

全部锚点对应 [`LightweightRuntimeTheory`](../../experiments/lightweight-runtime-theory/lean/LightweightRuntimeTheory.lean)（`leanprover/lean4:v4.30.0-rc2`，`Init`-only，`axioms: []`，收据 [`lightweight-runtime-theory-verification.json`](../../experiments/lightweight-runtime-theory/lean/lightweight-runtime-theory-verification.json) SHA-256 `15efc524cb42d223576175a2112750bcd81e5ddbc5e1d2293f621b3b8c0c849a`）：`L1.1` `fast_slow_strictly_cheaper_than_always_slow`、`L1.2` `precheck_strictly_cheaper_iff`、`L1.3` `boundary_complete_fast_slow_preserves_viability`、`L1.4` `missed_boundary_breaks_fast_path_wall`、`L2.1` `target_whitelist_blind_to_borrowed_id`、`L2.2` `dual_taint_strictly_beats_target_whitelist`、`L2.3` `same_origin_overlap_irreducible_wall`、`L2.4` `stateless_blind_to_k_hop_split`、`L2.5` `dag_taint_reaches_k_hop`、`L2.6` `stale_concurrent_breaches_floor_wall`、`L2.7` `post_commit_lease_preserves_floor_inductive`、`L3.1` `discrete_ville_anytime_bound`、`L3.2` `rollback_viable_iff_margin_exceeds_lag`、`L3.3` `late_detection_breaches_floor_wall`、`L4.1` `prediction_refutation_identifies_broken_premise`、`L4.2` `defeat_isolates_boundaryComplete`、`L4.3` `defeat_isolates_noSameOriginOverlap`、`L4.4` `defeat_isolates_leadTimeWithinMargin`、`L4.5` `defeat_isolates_groundAnchorUnaliased`、`L4.6` `lightweight_runtime_firewall1_never_certifies`、`L4.7` `lightweight_runtime_firewall2_machiavellian_wall`、`L5.1` `lightweight_runtime_boundary_synthesis`。
