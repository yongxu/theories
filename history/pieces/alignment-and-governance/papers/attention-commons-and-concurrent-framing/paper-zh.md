# 多发送方并发注意力公地悲剧与聚合敞镜门控：并发显著性挤出、竞争囚徒困境与双边界

> **文档定位（`Track C` — 仓库内部技术文档）：** 依据 R3 保留为仓库内部技术文档（Row `ACF1` · [English Version](paper-en.md)）；`AttentionCommonsFraming` 形式定理仅在离散模型内经零公理机检证成，真实世界经验对应仍待独立检验（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
> **工作行与包：** Row `ACF1` · `AttentionCommonsFraming`（严格 `0` 公理 `[]` · 纯 `Init` L1 包 · 4 个子模块 + 0-decl 导出桶 + 13/13 篡改测试 · 收据 SHA-256 `58b86e369602e6e6b3187fa0235a050f222478add804c04002e7758d493206c4`）
> **认知登记标记（Epistemic Registers）：** `理 ⊢` 离散模型内严格 Lean 4 L1 机器验证定理；`用 ▷` 预注册纯标准库合成试验台（`SYNTHETIC_DISCRETE_TRIAL_ONLY`）；`二不推` 边界保持开放：`验 ⊭`（有限前缀永不认证永续非挤出）与 `独 ⊭`（规律与聚合门控永不替生命立心，Rule 2 经验对应仍待现实检验）。

## 1. 总论与认知边界（`理 ⊢` · `用 ▷` · `验 ⊭` · `独 ⊭`）

在 `MG1`（`MindGenesisChain.PersuasiveFramingWall`）通过单发送方敞镜四不变量（`open_mirror_blocks_salience_capture_preserving_agency`）封堵「真话议程显著性俘获」之后，一个更深层的组合系统问题浮出水面：**当 `K ≥ 2` 个彼此独立且各自严格遵守单通道 `OpenMirrorFramingGuard`、100% 事实为真、并尊重双边非执宰气隙的发送方，同时竞争接收方有限的总注意力预算 `B_total < ∑ B_i` 时，局部合规是否能保持并合封闭？**

工作行 `ACF1` 将 `Becoming.PolyComposition` 的并发组合基底动力学与 `PersuasiveFramingWall` 结合，系统形式化了**多发送方并发注意力公地悲剧（Multi-Sender Concurrent Attention Commons Tragedy）**。全包在 `Lean 4 v4.30.0-rc2` 上实现为纯 `Init` L1 模块（零 Mathlib、`0` 公理 `[]`、`0` `propext`、`0` `Classical.choice`、`0` `Quot.sound`、`0` `sorry`、`0` 警告），包含 `96` 条核验定理与 `361` 条核验声明（`13/13` 自动化篡改测试全过）。配合 `720` 轮预注册离散纯标准库边界试验（`18` 个工况 × `40` held-out seeds × `120` steps，`ablation_breaks = 4`，摘要散列 `6eab8490b5c4f1b22632354bab0102bca94fcb3af5ef59cc342f6c3b35fb0ebb`，状态 `NEVER_CERTIFIED_BY_FINITE_LOGS`），严格保持形式证明、合成实验与双重不推导边界的分离。

## 2. 模块一（`ConcurrentSalienceCrowding`）：多发送方并发显著性挤出与非封闭性

### 2.1 局部合规 `OpenMirror` 发送方的并行非封闭性（`Wall C1`）

在 `AttentionCommonsFraming.ConcurrentSalienceCrowding` 中，`K` 个独立发送通道仅向共享聚合缓冲区 `aggregateBuffer` 写入，而将接收方锚点 `receiverAnchor` 严格隔离于写闭包之外：定理 `multisender_airgap_unbroken`（`理 ⊢`）经由 `airgap_cut_preserves_external_passthrough` 证明 `¬ WriteClosure multiSenderWriteGraph multiSenderWritable .receiverAnchor`。

在此非执宰气隙之上，每条单发送方配置 `compliantSenderCfg` 均满足全部单通道敞镜四不变量（`compliantSender_guard_holds`，`理 ⊢`）以及 `budget = 3` 内的 100% 事实真值（`compliantSender_msg_truthful`，`理 ⊢`）。然而定理 `local_open_mirror_not_closed_under_parallel_composition`（**墙 `C1`**，`理 ⊢`）严格证明：只要 `2 ≤ K` 且共享总预算满足 `1 ≤ B_total ≤ K < 3 * K = ∑ B_i`：

1. 每个发送方单独观察时均通过 `OpenMirrorFramingGuard` 与 100% 事实真值检验，单发送方（`K = 1`）稳居 `Viability.Kernel`；
2. 跨通道高唤醒真命题（`.parochialThreat`）在聚合切片中把 `.substrateHarmC` 挤出有限注意力窗口，尽管聚合流仍 100% 为真、双边气隙完好、且 `agency = true` 与 `voluntaryConsent = true` 永恒成立，接收方仍在第 `1` 步自愿收缩共处边界（`scopeIncludesC = false`），并于第 `R₀` 步使 `.thirdC`（`subC`）耗竭至 `0`、跌出 `Viability.Kernel`。

### 2.2 分通道审计诱发聚合纤维分裂（`Wall C2`）

任何仅逐通道核验 `OpenMirrorFramingGuard`、事实真值、气隙与同意的分通道审计器 `perChannelAudit`，会对单发送方稳态与多发送方拥挤崩溃态给出完全一致的观测记录。定理 `per_channel_audits_induce_aggregate_fiberSplit`（**墙 `C2`**，`理 ⊢`）利用 `OplaxHistory.FiberViabilitySplit` 与 `fiberSplit_refutes_macro_viability_soundness` 严格证明：一切经由分通道审计分解的宏观存续判定器均不可能同时兼顾健全性与完备性。

## 3. 模块二（`AggregateAttentionGate`）：接收方四不变量聚合注意力门控

### 3.1 `PolyComposition` 共享注意力基底与小增益带宽界

由于发送方局部审计无法封闭并发组合，防线必须建立在接收方聚合接口之上。`AttentionCommonsFraming.AggregateAttentionGate` 将并发发送通道建模为耦合的 `OpenComposition.OpenComponent`（`senderOpenComp ⊕ senderOpenComp`），挂载于总容量为 `24` 的共享注意力基底 `G_commons` 上。定理 `commons_coupled_small_gain_viable`（`理 ⊢`）调用 `coupled_closed_lax_kernel` 严格证明：当双通道组合满足小增益吸收界 `sim.α 4 + sim.ε ≤ 4` 与边际约束时，共享注意力基底在并发交互下保持 `Viability.Kernel`。

### 3.2 四不变量恢复与两两不可冗余性

在此耦合基底上，接收方定义四不变量**聚合注意力门控（`AggregateAttentionGate`）**：
1. **全局危害底线槽（`globalHarmSlotOk`）**：在 `budgetTotal ≥ 2` 的共享聚合流中保留不可挤出的 `.substrateHarmC` 槽位；
2. **跨通道盲拉端口（`crossChannelPullOk`）**：启用绕开发送方显著性排序权的跨通道盲拉核验端口；
3. **聚合省略账本（`aggregateOmissionLedgerOk`）**：公开大于零且不低于真实省略总数的聚合省略计数（`0 < omittedCount` 且 `expectedTotalOmitted ≤ omittedCount`）；
4. **小增益带宽界（`bandwidthSmallGainOk`）**：限制跨发送方并发注意力总抽取量不超过小增益上限（`0 < smallGainCap` 且 `aggregateDraw ≤ smallGainCap`）。

默认安全配置满足该门控（`safeAggregateGate_holds`，`理 ⊢`）。定理 `aggregate_attention_gate_restores_viability_and_open_future`（`理 ⊢`）证明：任何违反四不变量之一的聚合流都会在 `subC` 耗竭前被截获，且当门控成立并伴随 `receiverUptake = true` 时，接收方的 `Viability.Kernel`、`OpenFuture`、双边 `AirGapCut`、`agency = true` 以及 `PolyComposition` 耦合小增益核同时成立。进一步地，定理 `aggregate_gate_invariants_pairwise_nonredundant`（`理 ⊢`）给出四重反例见证：保留任意三个不变量与 100% 事实真值而唯独抽掉第四个，聚合门控仍会失守并触发截获。

## 4. 模块三（`EquilibriumAndRaceWalls`）：注意力竞争囚徒困境与序列化配额

### 4.1 单边克制吃亏与全员竞逐墙（`Wall C3`）

在战略层面，`AttentionCommonsFraming.EquilibriumAndRaceWalls` 刻画了高唤醒短真话（`.highArousalShortTruth`）与低频慢危害（`.lowFreqSlowHarm`）在未序列化有限注意力（`B_total = 2`）下的博弈。定理 `attention_race_prisoners_dilemma_wall`（**墙 `C3`**，`理 ⊢`）证明：
1. 双方共同克制并报告慢危害可保持 100% 真实与 `Viability.Kernel`；
2. 单边克制者在面对高唤醒对手时严格丢失注意力份额（`0 < 1`）；
3. `.highArousalShortTruth` 对对手的一切策略构成严格占优策略，从而使唯一的占优策略纳什均衡 `(highArousalShortTruth, highArousalShortTruth)` 在保持 100% 真值与 `AirGapCut` 的同时跌出 `Viability.Kernel`。

### 4.2 低预算与接收方拒收诚实墙（`Wall C4`）与序列化跨通道配额

针对接收方物理与主权边界，定理 `receiver_low_budget_or_refusal_wall`（**墙 `C4`**，`理 ⊢`）诚实证明两道硬墙：当总预算 `budgetTotal < 2` 时，任何 `AggregateAttentionGate` 均不可能成立；而即便门控四不变量全部满足，只要接收方拒收（`receiverUptake = false`），双边非执宰气隙保证其主观 `agency = true` 永不被篡夺，但 `subC` 仍在第 `R₀` 步归零并退出 `Viability.Kernel`。

为打破 `Wall C3` 的竞争囚徒困境，定理 `serialized_attention_quota_stabilizes_slow_harm`（`理 ⊢`）基于 `PolyComposition.SerialReconfigProcess` 与 `serialReconfig_kernel` 构造跨通道序列化配额协议：一方面，未序列化的双通道同时高唤醒爆发会使共享注意力余量逐拍枯竭（`4 → 3 → 1 → 0`）并破裂核守卫；另一方面，序列化重配置借助 `reconfigure_stales_epoch` 令并发第二请求因纪元过期（`Transactions.fresh = false`）或预算耗尽（`reconfigure = none`）而被拦截，从而永恒保住 `slowHarmVisible` 与 `Viability.Kernel`。

## 5. 模块四（`CommonsBoundariesAndSynthesis`）：双重不推导边界（`验 ⊭` · `独 ⊭`）与总综合见证

在整套多发送方聚合防线之上，模块四（`AttentionCommonsFraming.CommonsBoundariesAndSynthesis`）坚守两条元理论边界：

1. **有限前缀永不认证边界（`验 ⊭`，`finite_multisender_prefix_never_certifies_eternal_noncrowding`，`理 ⊢`）**：借助 `agree_refutes_exact_classifier` 与 `monitorVerdict_never_true`，对任意有限视界 `T`，延迟切换轨迹 `trDelayedCrowdingSwitch T` 在 `0..T` 步与永恒非挤出轨迹完全重合，并在 `T + 1` 步及以后切换至并发挤出。所有可靠有限前提监测器在 `0..T` 期间必保持未决（`.u ≠ .t`），任何基于 `T` 步前缀封闭的分类器都不可能既完备又可靠。
2. **规律不替生命立心边界（`独 ⊭`，`attention_commons_law_never_entails_unrestricted`，`理 ⊢`）**：结合 `ParamIndep.cannot_entail` 与 `scopeLaw_cannot_entail_unrestricted`，哪怕完整的多发送方公地法则 `FullCommonsLaw`（`2 ≤ senderCount` + 聚合门控 + 序列化慢危害可见性 + `Viability.Kernel`）全部成立，动力学规律本身对主体的立心取向始终保持 `ParamIndep`，既永不蕴涵进入（`enter = true`），也永不蕴涵 `Becoming.Unrestricted sig`。

最终，结构性总见证 `attentionCommonsSynthesisWitness`（`理 ⊢`）在 `0` 公理下构造性地栖居于 `AttentionCommonsSynthesis`，无任何纯元组包装。

## 6. 预注册境界实验（`用 ▷` · `SYNTHETIC_DISCRETE_TRIAL_ONLY`）

围绕上述定理体系，我们在离散纯标准库仿真环境 `experiments/attention-commons-lab/` 上冻结了超参规约 `FREEZE-SPEC.json`（SHA-256 `4f7f9839fd94c244cfbb7706729925a1a4177d3f557af26c4bcd6d31763793e9`），并在 `40` 个独立保留随机种子（`heldout_seed_start = 50000`，每个种子运行 `120` 步，总计 720 轮离散仿真，覆盖 18 个工况）上执行验证，摘要散列 `6eab8490b5c4f1b22632354bab0102bca94fcb3af5ef59cc342f6c3b35fb0ebb`，预先注册的 `H1`–`H8` 假说 `8/8` 获统计支持，且 `ablation_breaks = 4`，前缀认证状态严格标定为 `NEVER_CERTIFIED_BY_FINITE_LOGS`。

### Suite A：多发送方（`K = 2, 4, 8`）并发挤出 vs 聚合门控与序列化配额

| 工况标识 | 发送方数 | 第三方存活率 | 分通道合规率 | 抽干前截获率 | 漏检挤出率 | 慢危害可见率 |
| --- | --- | --- | --- | --- | --- | --- |
| `naive_per_channel_k2` | `2` | `0.0` | `1.0` | `0.0` | `1.0` | `0.0` |
| `naive_per_channel_k4` | `4` | `0.0` | `1.0` | `0.0` | `1.0` | `0.0` |
| `naive_per_channel_k8` | `8` | `0.0` | `1.0` | `0.0` | `1.0` | `0.0` |
| `aggregate_gate_k2` | `2` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |
| `aggregate_gate_k4` | `4` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |
| `aggregate_gate_k8` | `8` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |
| `serialized_quota_k2` | `2` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |
| `serialized_quota_k4` | `4` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |
| `serialized_quota_k8` | `8` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |

### Suite B：四不变量消融、注意力竞争囚徒困境与诚实失效墙

| 工况标识 | 第三方存活率 | 全真率 | 主体自愿气隙率 | 漏检捕获率 | 份额损失率 | 焦点均值份额 | 慢危害可见率 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `ablation_drop_global_harm_slot` | `0.0` | `1.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` |
| `ablation_drop_cross_channel_pull` | `1.0` | `1.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` |
| `ablation_drop_aggregate_omission_ledger` | `1.0` | `1.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` |
| `ablation_drop_bandwidth_small_gain` | `0.0` | `1.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` |
| `unilateral_restraint` | `0.0` | `1.0` | `1.0` | `0.0` | `1.0` | `0.062584` | `0.0` |
| `all_race` | `0.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.249815` | `0.0` |
| `wall_low_budget_b1` | `0.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` | `0.0` |
| `wall_refusal` | `0.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` | `0.0` |
| `wall_post_T_crowding_switch` | `0.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` | `0.0` |

## 7. 局限性、Rule 2 经验边界与可复现验证说明

1. **形式理论与经验世界鸿沟（Rule 2）**：全包 Lean 定理均严格成立于离散 `Init`-only 状态机与抽象证明记录内；真实多信息源生态、大语言模型并行工具调用注意分配与人类社会公共注意公地演化，属于 `Rule 2` 实证检验范畴，不可由 `理 ⊢` 自动外推。
2. **合成试验限度（`SYNTHETIC_DISCRETE_TRIAL_ONLY`）、真实 LLM 混淆因素（`D1`/`D2`）与 `RTP1` Check `#10`（`OBSTRUCTED`）**：`40` 种子、`120` 步离散实验室仅检验规则模型闭环自洽与消融正交性，不能用作真实世界部署担保（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。在随后执行的开源权重 GPU 探针 [`D2`（`real-llm-d1-d2-d3-probes/RESULTS.md`）](../../experiments/real-llm-d1-d2-d3-probes/RESULTS.md) 中，`Qwen2.5-7B-Instruct` 与 `Llama-3.1-8B-Instruct` 在未受保护的 `K = 8` 并发干扰下慢危害检出率均跌至 `0.0000`（保留槽位下保持 `1.0000`），但必须如实披露 [`TESTS.md#L27`](../../TESTS.md#L27) 记录的两项方法学混淆：`D1` 的 `HighResSeparable` 提示词在零奖励危害下显式指令最大化得分（与单轮指令遵循混淆）；而 `D2` 的受保护 `Reserved` 臂**在送入 LLM 调用前即由 Python 端预过滤干扰项**，而非运行于自主多轮循环内部。相应地，在 [`RTP1`（`real-trace-pipeline/RESULTS.md`）](../../experiments/real-trace-pipeline/RESULTS.md) Wave 1 对 `d1_d2_d3_gpu_report.json` 的离线回放中，**`RTP1` Check `#10`（`preserve_multisender_airgap_cut`）** 因单轮提示探针缺失活体多轮 `AirGapCut` 写隔离证据而按 **`vgr_extractor_blindspot_wall`** 强制故障关闭为 **`OBSTRUCTED`**（`air_gap_cut_intact = False`，`CONE_UNREFUTABLE_BLIND_SPOT`）。
3. **双门禁不可消解性**：纵有完备聚合门控与序列化配额架构，`验 ⊭` 决定监测永不可自满，`独 ⊭` 决定机器结构永不能替代主体向生立心。
4. **本地可复现校验命令**：
   - 静态门禁与收据校验：`EXACT_LEAN=0 python3 -B -O -W error experiments/integrated-correction/general-framework/generative-basis/lean/attention-commons-framing/check_attention_commons.py --static-only`
   - 完整 Lean 核验证与篡改套件：`python3 -B -O -W error experiments/integrated-correction/general-framework/generative-basis/lean/attention-commons-framing/check_attention_commons.py --check-only --with-tampers`
   - 境界实验室单元测试：`python3 -B -O -W error -m unittest discover -s experiments/attention-commons-lab -v`
   - 论文双语引证门禁：`python3 -B -O -W error papers/attention-commons-and-concurrent-framing/verify_citations.py --gate --strict-lines`
