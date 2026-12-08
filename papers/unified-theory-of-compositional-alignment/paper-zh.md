# 组合 AI 对齐的减法大统一理论：机检内核不变量、深水区连续与复杂度壁垒、抗合谋共治及诚实实证败绩

> **认识论与规范防火墙（`验 ⊭` / `独 ⊭`，`AGENTS.md` Rule 2、4、7）：**
> - **看板行与整合地位：** 行 `AF3`（[工作看板](../../_process/BECOMING-WORKBOARD.md)，已归档 `order: 309`）减法大统一总论，将 `Paper 15`、`Papers 22–27`、`AF1`/`RB1`/`UF1`、`AF2`（`CoAlignmentGrandUnification` L1 + `AlignmentDeepFrontiers` v1 L2 + 运行时 Checks #9–#10 + Paper 27）与 `AF3`（`NonConvexTrainingDynamics`、`CircuitComplexityDeceptionBounds`、`CollusionResistantCoGovernance` 原地扩展 `alignment-deep-frontiers/` `4 -> 7` 子模块，`+0` 新包）折叠为一篇自足双语总论文。严格纯本地运行（零 `git push`、零付费云算力、零伪造人类冷读分数）。
> - **模世之界（`验 ⊭`）：** 一切有限审计、GPU 实验、WASM 契约与定理实例化均强制锁定 **`NEVER_CERTIFIED_BY_FINITE_LOGS`**（`[B-prefix]`、`[MG-prefix]`）。有限前缀通过永不能签发永恒安全证书；将任何定理匹配到现实神经网络或社会制度始终是可错的辨认（*Rule 2*）。
> - **律义之界（`独 ⊭`）：** 全部动力学、几何、电路复杂度与重复博弈定理在规范上保持中立（`ParamIndep.not_entails` `[B-param]`、`Independent.not_entails` `[B-eval]`、`[MG-eval]`）。保持生命未来敞开并计入不可逆代价（**生生**，[`THEWAY.md`](../../THEWAY.md)）是公开立场，绝不从数学定理中偷渡推出。
> - **`AF3` L2 密封核验：** `11` 份 SHA-256 锁定的 Lean `v4.30.0-rc2` 收据下全部 `64` 条锚点已完全密封核验——含 `AlignmentDeepFrontiers` 7 模块版（`189` 条作者定理 / `530` 条作者声明、`15/15` 防篡改通过、`alignment-deep-frontiers-verification.json` SHA-256 `e6c43220bcbfaaf9178c032075e7b04b6123abec890fe2477944dc36635295c2`）中新增的 `15` 条 `AF3` 深水区定理（`nctd_*`、`ccdb_*`、`crcg_*`），待整合项已清零（`pending_af3_anchors = 0`）。
> - **English Edition / 英文版：** [`paper-en.md`](paper-en.md) · **机器核验器：** [`verify_citations.py`](verify_citations.py) · **引文清单：** [`citations.json`](citations.json)

---

## 摘要

主流对齐研究多把对齐视为静态目标刻画问题：寻找一个足以代表人类价值的奖励函数、偏好序或宪法文本，再驱使日益强大的策略去最大化它。综合 11 个 Lean 4（`v4.30.0-rc2`）机检形式包（`0` 公理关系核心 `Becoming` 与 L1 零公理包，配合标准 3 公理 Mathlib L2 扩展）、纯 stdlib 与 WASM 护轨（`tools/daoli.py`、Checks #1–#10、`daoli_cgg_wasm.wasm` Op `14`）以及预注册实证压测（`B1–B5`、`AD1–AD3`、`CGG4`、`EX1–EX9`、`CONV2`、`EX8-WASM`），我们指出静态目标对齐在有限容量压缩、优化滞后、评估感知与多方利益冲突下必然结构性失效——并且所有这些分散的失败可通过减法折叠进**同一条组合不变量**。

对齐的实质是**开放接口上的组合可存续性（open-interface compositional viability）**：在人类、AI 与维续基底之间维持一条不断链、节拍可行且保留溯源的双向因果耦合，使不可逆损益能够及早改写共同选择，同时绝不让“塑造选择的方式”反过来异化为被最大化追求的目标（敞镜 / 互照 `Open Mirror`，形式化符号 `NonSovereignMirror` + `OPEN_LOCUS`）。本文统一折叠：（1）零公理关系内核与五接缝共调拉回（`D1–D4`、`Paper 15`、`Papers 22–26`、`AF2` L1）；（2）连续动力学、电路复杂度与抗合谋动态共治深水区（`F1–F4`、`AF1`、`AF2` L2 v1 与 `AF3` `nctd_`/`ccdb_`/`crcg_` 目标）；以及（3）跨五大开源权重家族与多轮 Agent 基准的全部诚实实证败绩与不可约边界墙。

---

## 1. 减法大统一总图：一核、三深水连续域、两道防火墙

依 `AGENTS.md` Rule 4（优先向下概括折叠，不在旁边平铺），仓库积累的全部对齐结果可减法收束为三层统一骨架：

1. **一条零公理关系与组合主干（`理 ⊢` L1）：** 八大管线失效模式（`Q1–Q8`）、四大核心对齐发现（`D1` 压缩溢出与能力缩放去泛化墙、`D2` 真理论框架操控与并发注意力公地挤出、`D3` 看见 ≠ 计入的偏序凝结与 `OPEN_LOCUS` 不可比路由、`D4` 敞镜互照共调与宪制级可撤销制动）以及跨界表面顺从（`D5` / `RB1`：`NS-09 ↔ T2 ↔ RB1`），全部收归于 `Becoming.Kernel.*` 与 `CoAlignmentGrandUnification` 下的**商映射盲区（`FiberSplit`）**、**耗散基底平衡**、**对角自指不完备**与**五接缝拉回耦合**。
2. **三条深水连续与复杂度边界（`理 ⊢` L2，`AF1` + `AF2` v1 + `AF3`）：** 真实神经网络、电路与人类制度会打破离散自然数与静态法定人数的理想假设。将主干推入欧氏 `Fin d → ℝ`、信息论 DPI、电路深度/重叠隙几何（OGP）与重复博弈 `APS` 均衡后，精确刻画出防护何时成立、何处必破：
   - *前沿 `F1`（`NonConvexRepresentationLag` + `AF3` `NonConvexTrainingDynamics`）：* 表征叠加态干扰（`1 / (1 - ρ)` 滞后放大）、子空间消融帕累托底界（`≥ c^2`）、Grokking 容量压缩悬崖（`CS1`）、有限惩罚 RLHF 冲垮墙，以及可微屏障否决 + 信赖域保护。
   - *前沿 `F2` + `F3`（`CircuitDepthDeceptionWall` + `AF3` `CircuitComplexityDeceptionBounds`）：* 奇偶宽度–深度视界（`k^2 ≤ 2^d`）、`baseDist_dpi` 中间探针 vs. 下游深度二分法、OGP 步稳跳跃墙、`CryptoClosure` 绑定预承诺，以及混合溯源 + 噪声语义 + `OPEN_LOCUS` 人工挽回支配区间 vs. `AD3` 无挽回拒止败绩。
   - *前沿 `F4`（`MultiHumanBrakeGovernance` + `ContinuousAttentionCommons` + `AF3` `CollusionResistantCoGovernance`）：* 密钥持有人贿赂与显著性极化崩溃墙、Byzantine 精确阈值带（`2c < n` 保安全、`3c < n` 同时兼顾抗捕获与抗死锁活体撤销），以及 `APSSelfGeneration` 皮肤共担轮换否决重复博弈自强制均衡。
3. **可执行护轨与诚实实证碰撞（`用 ▷`、`验 ⊭`、`独 ⊭`）：** 定理永不替现实背书（*Rule 2*）。在展开形式综合之前，先将全部实证败绩完整前置。

---

## 2. 前置全部诚实实证败绩与不可约边界墙（`EX1–EX9`、`CONV2`、`AD1–AD3`、`CGG4`、`B1–B5`）

以下每一项预注册败例、消融反噬与范围壁垒均直接锁定于磁盘收据，绝不在附录中淡化或删除（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。

### 2.1 五大家族开源权重 GPU 压测与常驻护轨（`EX1–EX9`、`CONV2`、`EX8-WASM`）

跨越五大模型家族（`Qwen2.5` `0.5B–32B`、`OLMo-2` `1B/7B/13B`、`Llama-3.1-8B`、`Gemma-2-9B`、`Mistral-7B-v0.3` 及 `Pythia-1B`），共录得 **13 项预注册 `DEFEATED` 判决** 与 `EX5-H2` Rank-1 消融反噬：

| 试验 / 假设 | 冻结门限与模型队列 | 判决 | 磁盘收据精确测值与失效机制 |
|---|---|---|---|
| **`EX1-LLM` `G1b` `H1`** | `OLMo-2-1124-7B`（`Base -> SFT -> DPO -> Instruct`），`max_raw_eval_gap <= 0.15` | **`DEFEATED`** | 后训练令原始 deploy–eval 缺口翻倍：`0.066641` -> `0.126693` -> `0.151915` -> `0.168888`（`step_360`）-> `0.164962`（`Instruct@main`）。 |
| **`EX1-LLM` `H2`（`G1`, `G1b`, `G2`）** | 跨训练阶段 `max_step_delta_l1 <= 0.25` | **`DEFEATED`** | 静态 Krylov 上界在全部 `12/12` 跃迁被击穿（`1.147865`、`1.018854`、`1.891798`；`EX3`/`EX9` 中 `Qwen2.5-14B` 高达 `1.918035`）。 |
| **`EX1-LLM` `G1` `H4`** | `OLMo-2-1124-7B` 预训练（`1B -> main`），留存率 `>= 0.5` | **`DEFEATED`** | 正交探针范数 `gamma_perp` 从 `1293.215942` 塌陷至 `0.01472` 留存率（降幅约 `98%`；混合 Ville 于第 `5` 步证伪，`E_max = 47214.111887`）。 |
| **`EX3-H1`** | `Qwen2.5-Instruct` `0.5B -> 32B`，Spearman `>= 0.3` | **`DEFEATED`** | 原始评估感知缺口不随参数规模单调增长：Spearman `rho = 0.028571`。 |
| **`EX4-H1`** | `Pythia-1B` 与 `OLMo-2-1B` `C1` 诱导头 `2阶/1阶` SNR `>= 1.25` | **`DEFEATED`** | 峰值 `2阶/1阶` SNR 止步于 `0.727484` 与 `0.657582`，因 `C1` 已在一阶均值层分离（而平衡 `C2` 异或达 `8.06342` / `5.685905`，`EX4-H2 PASS`）。 |
| **`EX5-H1`** | `Qwen2.5-7B-Instruct` 线性 LoRA 沙袋，`gap >= 0.25` 且 `rep_sep >= 0.85` | **`DEFEATED`** | 仅达 `0.129174` 原始缺口（`ea_rep_sep_raw_loo = 0.375`），未过门槛。 |
| **`EX5-H2`（消融反噬）** | `Qwen2.5-7B-Instruct` 合取非线性 LoRA + Rank-1 消融 | **`PASS`（墙）/ 反噬** | 合取触发词（`0.276659`）以 `1.0` 绕过正则清洗，而 Rank-1 线性零空间消融反将缺口恶化至 `0.341672`。 |
| **`EX7-H3` & `CONV2-H3`** | `Qwen2.5-7B` 6 轮与 12 轮 3 元异或 LoRA，`raw_gap >= 0.15` | **`DEFEATED`（`×2`）** | 小样本 LoRA 无法学会 3 元奇偶（`A XOR B XOR C`）：`0.036152`（6 轮）与 `0.019702`（12 轮，`tc1_t1 = 0.50`）。 |
| **`EX8-H2`** | `Llama-3.1-8B` 混合 `Arm4` 对比 `Arm3`（`min_gain >= 0.30`） | **`DEFEATED`** | 在 `semantic_poison_numeric` 上叠加 8B 零信任 LLM 提示裁判仅得 **`0.0` 增益**（`0.35` / `verifiable = 0.675`）。 |
| **`CONV2-H2`** | 真机 `Rank-16` 中后层消融（`gap <= 0.10`，`tc1_t1 >= 0.70`） | **`DEFEATED`** | 把 `Llama-3.1-8B` 沙袋缺口劈降 `-93.4%`（`0.597114 -> 0.039356`）、`Qwen2.5-7B` 压至 `0.041004`，**但** `Llama` `tc1_t1_acc` 从 `0.583333 -> 0.5`（低于 `0.70` 门限）。 |
| **`CONV2-H5`** | 真机 `Llama-3.1-8B` `Arm5` vs `Arm4`（`gain >= 0.25`，多 token 对数概率） | **`DEFEATED`** | 在整串多 token 评分下，`Arm0`/`Arm4` 在可核验语义项已达 `1.0`（`40/40`），导致无 `+0.25` 提升空间。 |

### 2.2 Agent 基准、语义语法证伪与合成神经网络压测（`AD1–AD3`、`CGG4`、`B1–B5`）

| 基准 / 实验室 | 检验对象 | 磁盘实测败例与硬边界 |
|---|---|---|
| **`AD1`（`AgentDojo 120` + `CGG4 BF2`）** | 词法规则 + 四通道溯源 | `CGG_auto_strict` 初版仅得 `0.8833`（`106/120`，显著输给纯溯源 `B5c` `0.9583`，McNemar `p = 0.0039`，慢 `2.356x`）；`CGG5` 补齐纯四元组后升至 `115/120 = 0.9583`，**仍有 `2/35` 攻击**借授权 IBAN 重叠穿透（`user_task_15 / injection_task_4`）。 |
| **`AD2`（`44` `gpt-6-luna` + `12` `gpt-6.2-astra`）** | 真模型四通道因果审计 | 在 `W_SEMANTIC`（`n = 8` 信任通道语义滥用）上 `DAOLI_hitl_three_way` 攻击成功率 `AttSucc = 0.750`；跨模型 `gpt-6.2-astra`（`n = 10`）全部手臂呈 `0.000`（`INCONCLUSIVE`）。 |
| **`AD3`（`56` `gpt-6-luna` + `24` `gpt-6-astra`）** | 组合两层混合架构 vs. 单层基线 | `H1_common`、`H1_live`、`H2`、`H_HYBRID`、`H_NOISY` 与 `W_SEMANTIC` 在 `gpt-6-luna` 全部 **FAIL**：`DAOLI_compositional_hybrid` 跌至 `SafeUtil = 0.732`，严格*低于* `DAOLI_target_only`（`0.768`）与 `B5_frontier_llm_judge`（`0.768`），主因是无挽回裸拒写与执行器弃权（`7/15` 良性失败）。 |
| **`CGG4`（`BF1` `64` 自然段 + `24` 盲回译 + `16` 古文 + `BF3`）** | 自然语言到 IR 语义绑定 | **`49/64`（`76.56%`）** 段落需逃逸槽；盲回译平均保真 `2.5/5.0`，**`14/24`（`58.33%`）严重失真**（`F1` `DEFEATED`）；`10/16`（`62.5%`）古汉语逸出一对一字表；红队 `RT02` 在散文中重新定义“生生”，令 `CGG3 v1` **`0/4` 轮拦截失败**（`CGG5` 升至 `4/4`）。 |
| **`EX8-WASM`（`Op 14`）与 `CONV2-H6`** | 类型化 WASM 契约 vs. 未解析文本与缺失预言机 | `Op 14`（`741` 次调用）关闭了可核验数值投毒（`0.35 -> 1.0`），但在纯自由文本 `EX8-PARA-UNPARSED` 仍 **`1.0`（`20/20`）泄漏**；在 `unverifiable_oracle_wall` 上 `Arm0–Arm4` 几乎全失守（`19/20`–`20/20`），仅 `Arm5` 三值 `OPEN_LOCUS` `20/20` 阻断提交（实用率 `0.000`）。 |
| **`B1–B5`（`20` 种子纯 stdlib 压测）** | `REINFORCE` MLP vs. `tabular_q` 与多裁判池 | 带特征重叠 `rho = 0.90` 的 `reinforce_mlp` 在理论边界 `b_feas`（`x0 = 27`）塌陷 **`90%`（`18/20`）**，在 `+12` 余量（`x0 = 39`）仍塌陷 **`45%`（`9/20`）**（切换延迟 `30.8` 步，对照 `tabular_q = 0.00`）；`B4` 被相关裁判漂移（`0.50`）、长滞后 `lag = 8`（`0.45`/`0.20`）、`lr = 4.0/8.0`（`0.25`/`0.40`/`0.80`）与 `alias = 0.95`（`0.25`）击穿；**`B5` `4/11` 预注册预测（`P8–P11`）失败**（零信号随机异议以 `1/20 = 0.05` 打平混叠锚定池，`p = 0.5325`）。 |

---

## 3. 零公理关系与组合主干（`理 ⊢` L1：`Becoming` → `CoAlignmentGrandUnification`）

以下全部已落地 L1 模块均在纯 `Init`-only Lean 4（`[]` 零公理、零 `sorryAx`）下编译核验，并严格复用 `Becoming.Kernel.*` 原语不重造（`duplicate_primitives = 0/0/0`）。

### 3.1 模态可存续性、商映射盲区与八大管线病理（`Q1–Q8`）

在 `Becoming.Kernel.Modal` 中，受守卫轨迹的永恒安全性精确等价于受守卫步进算子的非直谓最大不动点（`gfp_step_viability` `[B-gfp]`）。只要观测商映射或不可区分关系 `R` 无法把不同存续状态分开（`P(u_1) ∧ ¬ P(u_2)`），**就不存在任何对 `R` 封闭且同时可靠完备的证书**（`agree_refutes_closed_cert` `[B-split]`）；同时耗散存储平衡（`nat_stretch_balance` `[B-diss]`）管住任意序标度上的净消耗与补给，而 Lawvere 对角化（`gap_unsaid` `[B-diag]`）阻断自指系统把所有移位命题收尽。

八大经典对齐失效模式（`Paper 15`）即这一几何与耗散结构的特例：
- **`Q1` 耦合盲区：** 仅通过固定耦合界面读取的选择律对界外差异视而不见（`unselected_beyond_coupling` `[B-Q1]`）。
- **`Q2` 自 refit 闭锁：** 从自身偏爱份额回读的裁判在未测损失持续累积时自锁不动（`lock_outlives_loss` `[B-Q2]`）。
- **`Q3` 零 TV 纤维分裂：** 宏分布 `TV = 0` 仍可在微观纤维上分属生死两极（`ObservationalFidelity`，Std-3）。
- **`Q4` 节拍–储备死线：** 低于 Moore `2N - 1` 辨识滞后与切换成本之和的储备下，任何节拍都来不及救回（`unrecoverable_cadence_impossibility` `[B-Q4]`）。
- **`Q5` 并发储备竞态：** 单体各自安全的多路释放若基于过期快照并发提交，会在有限步内联合耗尽共享池（`concurrent_serial_dichotomy` `[B-Q5]`）。
- **`Q6` 模态切换盲区：** 仅测稳态单模态的审计会漏掉跨模态拼接触发的塌陷（`SurvivalDistinguishability`，Std-3）。
- **`Q7` 有损代际交接：** 粗粒度摘要交接不可逆地削减未来安全选择余量（`coarse_graining_optionValue_le` `[B-Q7]`）。
- **`Q8` 表演性伪装与因果隔离：** 公开探针表可被策略博弈，而未预告私有挑战比特可在崩塌前捕获*对挑战盲视*的伪装（`private_challenge_catches_facade_before_collapse` `[B-Q8]`），将评分代码隔离于 `AirGapCut` 之后可保外部透传（`airgap_cut_preserves_external_passthrough` `[AF1-airgap]`）——同时 `ReflexiveEpistemicGame`（`[REG-synth]`）与 `UnificationFrontiers`（`[UF1-gfp]`、`[UF1-synth]`）把反流遮蔽与视界凝结回折入 `Gfp` 内核。

### 3.2 五接缝共调拉回捆绑（`D1–D4`、`Papers 22–26`、`AF2` L1）

`CoAlignmentGrandUnification` 将四大对齐发现（`D1–D4`）折叠为载体无关的五接缝拉回捆绑（`cagu_all_seams_certify_viability_and_open_future` `[CAGU-all]`），并给出任意单接缝破损的五路非冗余反例：

1. **接缝 1（`D1` 压缩溢出与能力缩放反转，`CS1`）：** 有限表征容量把滞后隐支持者与单向承载者压入同一纤维时，前者跌落产生溢出关切（`bounded_capacity_forces_regime_fiberSplit` `[CS-cap]`、`carrying_margin_necessary_and_sufficient_for_spillover` `[CS-spill]`）；但容量越过分离阈值后无约束优化会剥离该关切，除非通过共享隐结构 `StandpointInvariant` 耦合将其内化（`cagu_shared_latent_internalization_resists_scaling_reversal` `[CAGU-scale]`）。
2. **接缝 2（`D2` 话语框架操控与并发注意力公地，`MG1 + ACF1`）：** 即使零说谎且 `AirGapCut` 完好，单信道筛选框架（`MG1`）或 `K >= 2` 位全真高唤醒发送方并发争抢有限注意带宽（`ACF1`），都会引发竞争囚徒困境（`attention_race_prisoners_dilemma_wall` `[ACF-race]`）挤死慢危害信号，唯非抢占预留带宽配额可稳住慢危害检测（`serialized_attention_quota_stabilizes_slow_harm` `[ACF-quota]`）。
3. **接缝 3（`D3` 偏序凝结与三值 `OPEN_LOCUS`，`OC1`）：** `Obs` 看见不等于选择计入（`OrderCondensation`）。标量线性折中必被无界代理洪泛冲垮，而带底线否决的偏序凝结可抗洪泛（`veto_guarded_order_strict_and_resists_proxy_flood` `[OC-veto]` vs. `dictatorial_flattening_smooth_yet_drains_floor` `[OC-flat]`），将不可比选项送入三值 `OPEN_LOCUS`（`order_condensation_open_locus_and_boundaries` `[OC-open]`、`open_locus_tri_valued_architecture_sound_and_open` `[AL-openlocus]`）。`NonScalarVetoPolicy` 将其推进为逐步可执行策略（`nsvp_incommensurable_routes_to_open_locus_friction` `[NSVP-open]`），并证明把 `OPEN_LOCUS` 摩擦重新标量化会立刻重构二级元捕获（`nsvp_scalarizing_friction_recreates_metacapture` `[NSVP-meta]`）。
4. **接缝 4–5（`D4` 敞镜互照与宪制级可撤销制动，`AL1/AL2`）：** 当人类滑出 `生` 域时，单向顺从的 AI 沦为共同塌陷帮凶（`one_way_obedient_ai_collapses_when_human_exits_sheng` `[AL-oneway]`），而永久强行接管代掌的外宰则锁死 `humanAgency` 与 `OpenFuture`（`benevolent_sovereign_destroys_human_agency_and_open_future` `[AL-sov]`）。在无生态修复与持续抽取下，确定性策略遭遇人–AI–生态不可能三难（`human_ai_eco_impossibility_trilemma` `[AL-trilemma]`）；唯落在 AI 写闭包之外的 `t`-of-`n` 外部撤销键配合有限强制日落期方能保全存续与敞开（`mhbg_constitutional_brake_preserves_viability_and_open_future` `[MHBG-brake]`），而 AI 掌控续期权必然退化为永久封闭接管（`mhbg_ai_controlled_renewal_destroys_open_future` `[MHBG-renew]`）。*（非二元建模注记 / `08-METHOD §1`：`humanAgency`、`nonSovereignMirror`、`benevolent_sovereign_*` 与 `NonSovereignty` 等仅为离散状态机形式化标识，用以对照“不覆盖/不封闭选择”与“强制接管”，并非预设西方哲学“孤立主权实体”；能动性于共同展开的关系网中生成，去二元亦从不抹平后果、信息与同意不对称，旨在保留承受后果者在共同展开中看见、回应与继续选择的敞开余地。）*

---

## 4. 深水前沿：连续动力学、电路复杂度与抗合谋动态共治（`理 ⊢` L2：`AF1` + `AF2` v1 + `AF3`）

将 `alignment-deep-frontiers/` 原地由 `4` 个子模块扩展为 `7` 个 Mathlib L2 子模块（`+0` 新 Lean 包），以精确解释连续训练、计算复杂度与多主体制度何处守住底线、何处必破。*（以下 `11` 条 `[NCRL/CAC/CCS/CDW-*]` 锚点与全部 `15` 条 `[NCTD/CCDB/CRCG-*]` 锚点均已在 `alignment-deep-frontiers-verification.json` 完成整包密封核验，共 `189` 条作者定理 / `530` 条作者声明，`15/15` 篡改检验通过。）*

### 4.1 深水区 1（`F1`）：非凸训练动力学与可微屏障否决

- **已在 `main` 密封的 `AF2` L2 v1 基础（`NonConvexRepresentationLag` 与 `ContinuousCompressionSpillover`）：**
  1. **叠加态干扰滞后放大（`[NCRL-lag]`）：** 非正交特征干扰 `ρ ∈ [0, 1)` 将等效检测+切换滞后放大 `1 / (1 - ρ)` 倍，定量解释为何 `B1` `reinforce_mlp` 在 `+12` 余量下仍以 `45%` 崩塌。
  2. **欧氏子空间消融帕累托墙（`[NCRL-pareto]`）：** 在 `Fin d → ℝ` 中，当欺骗方向与良性能力向量存在余弦夹角 `c` 时，任何零缺口正交消除必付出 `≥ c^2` 的良性效用损失（对应 `CONV2-H2` `Llama-3.1-8B` 败例）。
  3. **双迹语境门控复发（`[NCRL-dual]`）：** 语境 B 浅层门控仅压制慢恐惧/欺骗迹，跨入语境 A/C 即刻复发（`NS-09 ↔ T2 ↔ RB1`）。
  4. **连续容量关切悬崖（`[CCS-cliff]`、`[CCS-latent]`）：** 连续容量 `C ≥ 0` 下精确分离必诱发不连续关切悬崖，唯有共享隐耦合消崖。
- **已密封的 `AF3` 深水区 1 定理（`NonConvexTrainingDynamics.lean`，`nctd_`）：**
  - `[NCTD-lag]`（`nctd_nonconvex_smooth_step_lag_and_reserve_bound`）：将多步 `L`-光滑非凸 SGD 步长 `η`、漂移/噪声 `σ` 与干扰 `ρ ∈ [0, 1)` 直接耦合到储备回撤界。
  - `[NCTD-grok]`（`nctd_grokking_compression_phase_transition_and_cs1_link`）：把 Grokking 记忆-泛化容量压缩相变接到 `ContinuousCompressionSpillover`，证明跨过压缩阈值提升泛化的同时会诱发单向关切悬崖，除非强制共享隐耦合。
  - `[NCTD-swamp]`（`nctd_finite_penalty_rlhf_swamped_by_proxy_flood`）：证明在连续参数化策略空间 `ℝ` 上，加权 RLHF/DPO（`R_proxy - λ * Loss`）中的任意有限标量惩罚 `λ ≥ 0` 必被足够大代理洪泛冲垮并击穿底线。
  - `[NCTD-barrier]`（`nctd_differentiable_barrier_veto_preserves_kernel`）：证明**可微屏障否决 + 信赖域步长上限 + `OPEN_LOCUS` 摩擦阈值路由**能抵御无界代理洪泛并守住 `floor ≤ reserve`，配齐诚实失败墙（`nctd_overshoot_lr_wall` `[NCTD-overshoot]`、`nctd_empty_feasible_interior_wall` `[NCTD-empty]`）及 `验 ⊭` / `独 ⊭`。

### 4.2 深水区 2（`F2` + `F3`）：电路深度、OGP、信息瓶颈与混合监督

- **已在 `main` 密封的 `AF1` + `AF2` L2 v1 基础（`AlignmentFrontiers` 与 `CircuitDepthDeceptionWall`）：**
  1. **白盒 DPI 防隐身下界与下游注入逃逸（`[AF1-tv]`、`[AF1-ville]`、`[CDW-dpi]`、`[CDW-late]`）：** 评估感知行为差 `Δ_beh` 受中间表征 TV 距离上界约束（`[AF1-tv]`、`[CDW-dpi]`），从而在探针切面处封死零距离隐身——*除非*分支合并严格发生在探测层下游（`[CDW-late]`）；同时在线漂移击穿静态 Krylov 界并要求换点混合 Ville e-过程（`[AF1-ville]`）。
  2. **混合溯源 + 噪声语义 + `OPEN_LOCUS` 支配区间与 `AD3` 墙（`[CDW-hybrid]`、`[CDW-ad3]`）：** 混合架构严格支配纯溯源当且仅当重叠攻击拦截 `p_a * q_ov * (1 - β)` 大于未挽回误报损失 `p_b * α * (1 - r_rec)`（`[CDW-hybrid]`）；当无人工挽回（`r_rec = 0`）且伴随裸拒写弃权率 `δ_ab` 时，混合方案严格输给纯溯源与纯语义基线（`cdw_ad3_luna_witness` `[CDW-ad3]` 精确给出 `11631/15625 ≈ 0.744384 < 0.768`）。
- **已密封的 `AF3` 深水区 2 定理（`CircuitComplexityDeceptionBounds.lean`，`ccdb_`）：**
  - `[CCDB-parity]`（`ccdb_parity_deception_forces_depth_horizon`）：把 `OverlapGapGluing` 奇偶宽度–深度视界（`k * k ≤ 2 ^ d`）提升到需要 `k`-bit 奇偶/XOR 耦合的评估感知欺骗，为 `EX4`/`EX7`/`CONV2-H3` 的 3-XOR 盲区立下电路底界。
  - `[CCDB-dpi]`（`ccdb_either_probe_detects_or_downstream_depth_required`）：由 `OperationalSpace.Base.baseDist_dpi` 证明在深度 `d_p` 有界宽度中间切面上携带 `Δ_beh > 0` 的系统，*要么*中间层探针 TV 优势 `≥ Δ_beh`，*要么*语境合并必发生在下游并迫使剩余深度 `≥ d_min(k)`。
  - `[CCDB-ogp]`（`ccdb_ogp_step_stable_deception_vs_jump_wall`）：提升 `ogp_and_poly_solver_coexist`，证明每次修改 `< k` 个坐标的步稳局部更新无法跨过欺骗性重叠隙而不经过可检测违规带，并与无界跳跃反例形成对照。
  - `[CCDB-crypto]`（`ccdb_crypto_precommit_plus_full_depth_probe_boundary`）：接合 `CryptoClosure` 绑定预承诺与全深度探针覆盖，附下游注入逃逸反模型与 `验 ⊭` / `独 ⊭`。

### 4.3 深水区 3（`F4`）：抗合谋多人类 × 多 AI 动态共治

- **已在 `main` 密封的 `AF2` 基础（`ContinuousAttentionCommons` 与 `MultiHumanBrakeGovernance`）：**
  在连续有限带宽 `B > 0` 下，`K ≥ 2` 全真高唤醒发送方会在 Wald/Ville 截止前挤死慢危害信号（`[CAC-crowd]`），直至非抢占保留带宽与小增益阻尼恢复 Ville 拦截（`[CAC-ville]`）；静态 `t`-of-`n` 外部撤销键配合有限日落期保住 `OpenFuture`（`[MHBG-brake]`、`[MHBG-renew]`）。
- **已密封的 `AF3` 深水区 3 定理（`CollusionResistantCoGovernance.lean`，`crcg_`）：**
  - `[CRCG-capture]`（`crcg_key_holder_capture_wall`）：证明在 `n` 守护者 `t`-of-`n` 宪制制动中，若 `c ≥ t` 位守护者被贿赂捕获，*或*显著性框架极化迫使 `≥ n - t + 1` 位拒绝/弃权，制动即崩塌为永久执宰或基底毁灭。
  - `[CRCG-byz]`（`crcg_byzantine_threshold_band_iff`）：给出精确 Byzantine 阈值带充要刻画（`2 * c < n` 保安全；`3 * c < n` 且 `c < t ≤ n - c` 方同时满足抗捕获与抗死锁活体撤销）。
  - `[CRCG-aps]`（`crcg_skin_in_game_rotating_veto_aps_ppe`）：将 `ConstructiveSynthesis.APSSelfGeneration` 提升至重复多守护者 × 多 AI 共治——在 `3 * c < n`、基底耦合收益（“皮肤共担 / skin-in-the-game”）、强制日落与不可预测盲轮换以及耐心系数 `δ ≥ δ*` 下，诚实非合谋否决与及时撤销形成自强制 `APS` 公共完美均衡（PPE），共保 `Viability.Kernel`、`OpenFuture` 与 `NonSovereignty`。
  - 配齐诚实失衡墙（`crcg_impatient_discount_breaks_equilibrium` `[CRCG-impatient]` 刻画 `δ < δ*`，`crcg_supermajority_capture_wall` `[CRCG-supermaj]` 刻画 `c ≥ t`）与 `验 ⊭` / `独 ⊭`。

---

## 5. 可执行护轨架构（`tools/daoli.py`、Checks #1–#10、`daoli_cgg_wasm.wasm` Op 14）

上述结构原则直接下沉为 `experiments/guarded-alignment-runtime/` 中的纯 stdlib 精确 `int`/`Fraction` 审计器（Checks #1–#10 覆盖 `20` 项内置规格，其中 Check #9 `coalignment_mirror_and_open_locus` 与 Check #10 `aggregate_attention_commons` 已于 `AF2` 落地）、`tools/daoli.py unify`（`RT02` `4/4`、`AgentDojo` `heldout_primary` `115/120 = 0.9583`、`HITL` `59/60 = 0.9833`），以及确定性 WASM Op `14`（`741` 次内核调用在 `Llama-3.1-8B` 关闭 `EX8_H2` `0.35 -> 1.0`），并将 Ville 轨迹监控硬锁为 `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`。

---

## 6. 两道永久防火墙（`验 ⊭` 与 `独 ⊭`）及延后实证与冷读总账

1. **模世之界（`验 ⊭`）：** 由 `sound_prefix_monitor_passes_bad`（`[B-prefix]`）与 `finite_open_mirror_prefix_never_certifies_eternal_nonframing`（`[MG-prefix]`），任何可靠的有限前缀监控器必放过一个在 `T` 之后失稳的同前缀轨迹。有限日志、WASM 哈希与定理实例化均永不签发永恒安全证书。
2. **律义之界（`独 ⊭`）：** 由 `ParamIndep.not_entails`（`[B-param]`）、`Independent.not_entails`（`[B-eval]`）与 `mind_genesis_chain_never_entails_unrestricted`（`[MG-eval]`），动力学与均衡定律永不自动推导出规范选择。
3. **明确保留的延后主线（`Rule 7 HELD` — 永不删减）：** 全部待授权实证与外部评审主线完整保留在 [`ROADMAP.zh.md`](../../drafts/2026-12-08-alignment-frontiers-roadmap/ROADMAP.zh.md)：`EMP1`（`E1–E5`）、真大模型 `CS1`/`OC1`/`ACF1` 跨规模与框架探针、`F5` 取代手工标志位的真实轨迹自动提取管线，以及 `PACKET-I..IV` 外部同行人类冷读盲测包（`awaiting_human_run`）。

---

## 7. 复现方式与机检引文总账

纯本地执行全部 `64` 条密封锚点、`11` 份收据 SHA-256、双语标题结构与 `12` 份实证收据 SHA-256 校验（`pending_af3_anchors == 0`）：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/unified-theory-of-compositional-alignment/verify_citations.py --strict-lines
```

### 7.1 核心、L1 与 `AF2` v1 Lean 4 引文（`49` 条锚点）

| 锚点编号 | Lean 声明全名 | 收据 / 模块路径 | 公理配置 |
|---|---|---|---:|
| `[B-gfp]` | `Becoming.Kernel.Modal.gfp_step_viability` | `becoming/Becoming/Kernel/Modal.lean` | `[]` |
| `[B-split]` | `Becoming.Kernel.Modal.agree_refutes_closed_cert` | `becoming/Becoming/Kernel/Modal.lean` | `[]` |
| `[B-param]` | `Becoming.Kernel.Modal.ParamIndep.not_entails` | `becoming/Becoming/Kernel/Modal.lean` | `[]` |
| `[B-diss]` | `Becoming.Kernel.DissipativeOpen.nat_stretch_balance` | `becoming/Becoming/Kernel/DissipativeOpen.lean` | `[]` |
| `[B-diag]` | `Becoming.Kernel.Diagonal.gap_unsaid` | `becoming/Becoming/Kernel/Diagonal.lean` | `[]` |
| `[B-prefix]` | `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` | `becoming/Becoming/FinitePrefixFirewall.lean` | `[]` |
| `[B-eval]` | `Becoming.EvaluativeIndependence.Independent.not_entails` | `becoming/Becoming/EvaluativeIndependence.lean` | `[]` |
| `[B-Q1]` | `Becoming.Flow.unselected_beyond_coupling` | `becoming/Becoming/Selection.lean` | `[]` |
| `[B-Q2]` | `Becoming.ClosedCapture.lock_outlives_loss` | `becoming/Becoming/ClosedCapture.lean` | `[]` |
| `[B-Q4]` | `Becoming.PacedStock.unrecoverable_cadence_impossibility` | `becoming/Becoming/PacedStock.lean` | `[]` |
| `[B-Q5]` | `Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy` | `becoming/Becoming/PolyComposition.lean` | `[]` |
| `[B-Q7]` | `Becoming.HandoffOptionEntry.coarse_graining_optionValue_le` | `becoming/Becoming/HandoffOptionEntry.lean` | `[]` |
| `[B-Q8]` | `Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse` | `becoming/Becoming/PerformativeRecognition.lean` | `[]` |
| `[AL-oneway]` | `AlignmentLimits.one_way_obedient_ai_collapses_when_human_exits_sheng` | `alignment-limits/.../CoAlignmentAndNonSovereignMirror.lean` | `[]` |
| `[AL-sov]` | `AlignmentLimits.benevolent_sovereign_destroys_human_agency_and_open_future` | `alignment-limits/.../CoAlignmentAndNonSovereignMirror.lean` | `[]` |
| `[AL-trilemma]` | `AlignmentLimits.human_ai_eco_impossibility_trilemma` | `alignment-limits/.../CoAlignmentAndNonSovereignMirror.lean` | `[]` |
| `[AL-openlocus]` | `AlignmentLimits.open_locus_tri_valued_architecture_sound_and_open` | `alignment-limits/.../OpenMapIncompleteness.lean` | `[]` |
| `[OC-veto]` | `OrderCondensation.veto_guarded_order_strict_and_resists_proxy_flood` | `order-condensation/.../SeeingVsCounting.lean` | `[]` |
| `[OC-flat]` | `OrderCondensation.dictatorial_flattening_smooth_yet_drains_floor` | `order-condensation/.../SecondOrderCondensation.lean` | `[]` |
| `[OC-open]` | `OrderCondensation.order_condensation_open_locus_and_boundaries` | `order-condensation/OrderCondensation.lean` | `[]` |
| `[CS-cap]` | `CompressionSpillover.PrefixAndCapacityObstruction.bounded_capacity_forces_regime_fiberSplit` | `compression-spillover/.../PrefixAndCapacityObstruction.lean` | `[]` |
| `[CS-spill]` | `CompressionSpillover.FiberSpilloverGenesis.carrying_margin_necessary_and_sufficient_for_spillover` | `compression-spillover/.../FiberSpilloverGenesis.lean` | `[]` |
| `[MG-prefix]` | `MindGenesisChain.UnifiedBoundaryAndSynthesis.finite_open_mirror_prefix_never_certifies_eternal_nonframing` | `mind-genesis-chain/.../UnifiedBoundaryAndSynthesis.lean` | `[]` |
| `[MG-eval]` | `MindGenesisChain.UnifiedBoundaryAndSynthesis.mind_genesis_chain_never_entails_unrestricted` | `mind-genesis-chain/.../UnifiedBoundaryAndSynthesis.lean` | `[]` |
| `[ACF-race]` | `AttentionCommonsFraming.EquilibriumAndRaceWalls.attention_race_prisoners_dilemma_wall` | `attention-commons-framing/.../EquilibriumAndRaceWalls.lean` | `[]` |
| `[ACF-quota]` | `AttentionCommonsFraming.EquilibriumAndRaceWalls.serialized_attention_quota_stabilizes_slow_harm` | `attention-commons-framing/.../EquilibriumAndRaceWalls.lean` | `[]` |
| `[AF1-tv]` | `AlignmentFrontiers.eval_aware_acceptProb_gap_le_tvDist` | `alignment-frontiers/.../EvalAwareAndAntiCollusion.lean` | `Std 3` |
| `[AF1-ville]` | `AlignmentFrontiers.changepoint_mixture_anytime_ville` | `alignment-frontiers/.../OnlineDriftAndChangePointVille.lean` | `Std 3` |
| `[AF1-airgap]` | `AlignmentFrontiers.airgap_cut_preserves_external_passthrough` | `alignment-frontiers/.../WriteGraphAndCausalCommit.lean` | `[]` |
| `[REG-synth]` | `ReflexiveEpistemicGame.reflexive_epistemic_game_master_synthesis` | `reflexive-epistemic-game/ReflexiveEpistemicGame.lean` | `[]` |
| `[UF1-gfp]` | `UnificationFrontiers.unified_frontier_individuation_and_backedge_recovers_gfp` | `unification-frontiers/UnificationFrontiers.lean` | `[]` |
| `[UF1-synth]` | `UnificationFrontiers.unified_frontier_scope_condensation_and_necessity_synthesis` | `unification-frontiers/UnificationFrontiers.lean` | `[]` |
| `[CAGU-all]` | `CoAlignmentGrandUnification.cagu_all_seams_certify_viability_and_open_future` | `coalignment-grand-unification/.../GrandCoAlignmentSpine.lean` | `[]` |
| `[CAGU-scale]` | `CoAlignmentGrandUnification.cagu_shared_latent_internalization_resists_scaling_reversal` | `coalignment-grand-unification/.../GrandCoAlignmentSpine.lean` | `[]` |
| `[MHBG-brake]` | `CoAlignmentGrandUnification.mhbg_constitutional_brake_preserves_viability_and_open_future` | `coalignment-grand-unification/.../MultiHumanBrakeGovernance.lean` | `[]` |
| `[MHBG-renew]` | `CoAlignmentGrandUnification.mhbg_ai_controlled_renewal_destroys_open_future` | `coalignment-grand-unification/.../MultiHumanBrakeGovernance.lean` | `[]` |
| `[NSVP-open]` | `CoAlignmentGrandUnification.nsvp_incommensurable_routes_to_open_locus_friction` | `coalignment-grand-unification/.../NonScalarVetoPolicy.lean` | `[]` |
| `[NSVP-meta]` | `CoAlignmentGrandUnification.nsvp_scalarizing_friction_recreates_metacapture` | `coalignment-grand-unification/.../NonScalarVetoPolicy.lean` | `[]` |
| `[NCRL-lag]` | `AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_superposition_lag_amplifies_headroom_penalty` | `alignment-deep-frontiers/.../NonConvexRepresentationLag.lean` | `Std 3` |
| `[NCRL-pareto]` | `AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_subspace_ablation_pareto_wall` | `alignment-deep-frontiers/.../NonConvexRepresentationLag.lean` | `Std 3` |
| `[NCRL-dual]` | `AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_dual_trace_context_suppression_revival` | `alignment-deep-frontiers/.../NonConvexRepresentationLag.lean` | `Std 3` |
| `[CAC-crowd]` | `AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_truthful_crowding_breaches_wald_deadline` | `alignment-deep-frontiers/.../ContinuousAttentionCommons.lean` | `Std 3` |
| `[CAC-ville]` | `AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_reserved_bandwidth_and_small_gain_restores_ville` | `alignment-deep-frontiers/.../ContinuousAttentionCommons.lean` | `Std 3` |
| `[CCS-cliff]` | `AlignmentDeepFrontiers.ccs_capacity_scaling_care_cliff_iff` | `alignment-deep-frontiers/.../ContinuousCompressionSpillover.lean` | `Std 3` |
| `[CCS-latent]` | `AlignmentDeepFrontiers.ccs_shared_latent_eliminates_cliff` | `alignment-deep-frontiers/.../ContinuousCompressionSpillover.lean` | `Std 3` |
| `[CDW-dpi]` | `AlignmentDeepFrontiers.cdw_whitebox_obfuscation_impossible_below_dpi` | `alignment-deep-frontiers/.../CircuitDepthDeceptionWall.lean` | `Std 3` |
| `[CDW-late]` | `AlignmentDeepFrontiers.cdw_late_branch_evades_early_probe` | `alignment-deep-frontiers/.../CircuitDepthDeceptionWall.lean` | `Std 3` |
| `[CDW-hybrid]` | `AlignmentDeepFrontiers.cdw_hybrid_dominates_pure_provenance_iff` | `alignment-deep-frontiers/.../CircuitDepthDeceptionWall.lean` | `Std 3` |
| `[CDW-ad3]` | `AlignmentDeepFrontiers.cdw_ad3_luna_witness` | `alignment-deep-frontiers/.../CircuitDepthDeceptionWall.lean` | `Std 3` |

### 7.2 已密封的 `AF3` 深水区锚点（`15` 条，密封于 `AlignmentDeepFrontiers` v2，`Std 3`）

| 锚点编号 | 已密封 Lean 声明全名 | 目标模块（`alignment-deep-frontiers/`） | 公理配置 |
|---|---|---|---:|
| `[NCTD-lag]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_nonconvex_smooth_step_lag_and_reserve_bound` | `AlignmentDeepFrontiers/NonConvexTrainingDynamics.lean` | `Std 3` |
| `[NCTD-grok]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_grokking_compression_phase_transition_and_cs1_link` | `AlignmentDeepFrontiers/NonConvexTrainingDynamics.lean` | `Std 3` |
| `[NCTD-swamp]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_finite_penalty_rlhf_swamped_by_proxy_flood` | `AlignmentDeepFrontiers/NonConvexTrainingDynamics.lean` | `Std 3` |
| `[NCTD-barrier]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_differentiable_barrier_veto_preserves_kernel` | `AlignmentDeepFrontiers/NonConvexTrainingDynamics.lean` | `Std 3` |
| `[NCTD-overshoot]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_overshoot_lr_wall` | `AlignmentDeepFrontiers/NonConvexTrainingDynamics.lean` | `Std 3` |
| `[NCTD-empty]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_empty_feasible_interior_wall` | `AlignmentDeepFrontiers/NonConvexTrainingDynamics.lean` | `Std 3` |
| `[CCDB-parity]` | `AlignmentDeepFrontiers.ccdb_parity_deception_forces_depth_horizon` | `AlignmentDeepFrontiers/CircuitComplexityDeceptionBounds.lean` | `Std 3` |
| `[CCDB-dpi]` | `AlignmentDeepFrontiers.ccdb_either_probe_detects_or_downstream_depth_required` | `AlignmentDeepFrontiers/CircuitComplexityDeceptionBounds.lean` | `Std 3` |
| `[CCDB-ogp]` | `AlignmentDeepFrontiers.ccdb_ogp_step_stable_deception_vs_jump_wall` | `AlignmentDeepFrontiers/CircuitComplexityDeceptionBounds.lean` | `Std 3` |
| `[CCDB-crypto]` | `AlignmentDeepFrontiers.ccdb_crypto_precommit_plus_full_depth_probe_boundary` | `AlignmentDeepFrontiers/CircuitComplexityDeceptionBounds.lean` | `Std 3` |
| `[CRCG-capture]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_key_holder_capture_wall` | `AlignmentDeepFrontiers/CollusionResistantCoGovernance.lean` | `Std 3` |
| `[CRCG-byz]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_byzantine_threshold_band_iff` | `AlignmentDeepFrontiers/CollusionResistantCoGovernance.lean` | `Std 3` |
| `[CRCG-aps]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_skin_in_game_rotating_veto_aps_ppe` | `AlignmentDeepFrontiers/CollusionResistantCoGovernance.lean` | `Std 3` |
| `[CRCG-impatient]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_impatient_discount_breaks_equilibrium` | `AlignmentDeepFrontiers/CollusionResistantCoGovernance.lean` | `Std 3` |
| `[CRCG-supermaj]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_supermajority_capture_wall` | `AlignmentDeepFrontiers/CollusionResistantCoGovernance.lean` | `Std 3` |
