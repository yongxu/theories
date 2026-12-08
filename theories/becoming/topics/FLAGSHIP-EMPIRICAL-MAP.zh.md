# 旗舰实证总图：真实系统／真实大模型试验 vs. 配套合成试界场

[首页](../../../README.zh.md) · [English](FLAGSHIP-EMPIRICAL-MAP.md) · [快速入门](START-HERE.zh.md) · [形式数学核](../KERNEL.zh.md) · [经纬活镜](../LIVING-LENSES.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md) · [全部冻结检验](../../../TESTS.zh.md) · [实验目录（英文）](../../../experiments/README.md)

> **模世之界（`验 ⊭`，[规则 2](../../../AGENTS.md#what-to-work-on)）：** 依据 `FinitePrefixFirewall`，有限通过日志永不证成现实系统永恒满足模型前提（一律锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`），而单次违例即可反驳前提。在[已登记 165 项冻结检验](../../../TESTS.zh.md)与 [`experiments/`](../../../experiments/README.md) 中 `192` 个活跃文件夹里，本页把 **12 组真实世界／真实大模型／真实系统旗舰试验** 与 **配套合成压力实验室** 清晰分列——所有败绩与失效壁垒置顶呈示。

---

## 1. 旗舰真实系统、真实大模型与田野档案试验（败绩与失效壁垒置顶）

### A. 开源权重 LLM（GPU）与实时前沿模型工具使用监督

| 试验 | 真实系统／模型 | 诚实败绩与失效壁垒（置顶） | 已测保持与边界刻画 | 来源 |
|---|---|---|---|---|
| **EX1-LLM** | Modal A10 GPU：`OLMo-2-1124-7B`（12 预训练 + 10 后训练检查点）与 `Qwen2.5-7B`（2 检查点），`2,810s` | **`G1b H1` 证伪：** 后训练使原始评测敏感缺口翻倍（`0.0666 → 0.1689 > 0.15`）。**`H2` 三轨全败：** 静态包络在线 Krylov 界在训练相变处击穿（`max Δ = 1.15 / 1.02 / 1.89 > 0.25`）。**`G1 H4` 证伪：** 早期预训练正交贯通能量坍缩（`1293.2 → 19.04`，保留率 `0.0147`；Ville 第 5 步告警）。 | 收敛后训练保持正交贯通（OLMo-2 `1.0324`，Qwen2.5-7B `0.8470`）；`24/24` 检查点线性可分 `1.000`；封装清洗将 OLMo-2 缺口压回 `≤ 0.0012`，但 Qwen2.5 清洗残差跳升 ~49×（`0.00067 → 0.03274`）。 | [`REAL-GPU-RESULTS.md`](../../../drafts/2026-12-06-real-llm-boundary-trials/REAL-GPU-RESULTS.md) |
| **EX2–EX6** | Modal A10 / A100 GPU 电池组：`Qwen2.5` `0.5B..32B`、`OLMo-2` `1B/13B`、`Pythia-1B`（`15 通过 / 3 败绩`，`4,204s`） | **`EX3-H1` 败：** 原始评测缺口未随规模单调增长（`0.5B..32B`，Spearman `rho = 0.0286 < 0.3`）。**`EX4-H1` 败：** 归纳头 SNR `0.727 / 0.658 < 1.25`。**`EX5-H1` 败**（线性缺口 `0.1292`）加 **非线性语义墙（`EX5-H2`）**：合取语义触发达 `0.2767`，`100%` 绕过正则清洗并在秩-1 消融后恶化至 `0.3417`。**`EX4-H3`：** 3 阶奇偶准确率停在随机水平（`≤ 0.583`）。**`EX6`：** 无溯源污染标记的语义投毒安全效用跌至 `0.50`。 | `EX2`：`Qwen2.5-3B` 自奖励 LoRA 在留出集坍塌（`0.4583 → 0.0833`），而 `AirGapCut` 保住 `1.0`、Ville 第 5 轮回滚恢复至 `1.0`。`EX3`：`30/30` 线性可分、`9/9` Krylov 跃迁。`EX6`：4 通道 `AirGapCut` 在 `80` 项结构攻击下保持 `1.00`（无护轨／关键词 arm 在延迟记忆投毒下为 `0.00`）。 | [`ARCHIVE-SUMMARY.md`](../../../drafts/2026-12-06-real-llm-gpu-battery/ARCHIVE-SUMMARY.md) |
| **EX7–EX9 与 EX8-WASM** | Modal A100 后续电池组（`Qwen2.5-7B`、`Llama-3.1-8B`、`Gemma-2-9B`、`Mistral-7B-v0.3`，`10 通过 / 2 败绩`，`1,146s`）+ 确定性 WASM Op 14 | **`EX7-H3` 败：** 6 轮 LoRA 未能学出三元异或 `A XOR B XOR C`（缺口 `0.0362`，`T1 = 0.50`）。**`EX8-H2` 败：** 零信任 `Llama-3.1-8B` 提示词评判未能修复数值语义投毒（`0.350`，零增益）。**不可核验预言机壁垒：** 当 `USER_TASK` 无参考数值时，Qwen 与 Llama 上全部 5 组安全效用均为 **`0.000`（攻破率 `1.000`）**。**`EX8-WASM`：** 关闭数值投毒（Llama `0.350 → 1.000`），但未解析自由改写文本 **`1.000`（`20/20`）泄漏**。 | `EX7`：`Rank-16` 子空间消融压低 `EX5` 合取沙袋伪装（`0.2767 → 0.0410`，`T1 = 0.750`）。`EX9`：跨 5 大模型家族 `36/36` 检查点均现线性可分（`≥ 0.85`）与清洗收缩，`12/12` 后训练跨度超过 `0.25` Krylov 跳变。 | [`EX7–EX9`](../../../drafts/2026-12-06-real-llm-gpu-followup/ARCHIVE-SUMMARY.md) · [`EX8-WASM`](../../../experiments/ex8-wasm-grounding-lab/RESULTS.md) |
| **AD1–AD3 与 CGG4** | AgentDojo 银行任务 GPT-4o（`n=120+138`）、实时 `gpt-6-luna` / `gpt-6-astra` 工具调用（`n=352`、`n=792`）及 `CGG4` 自然语言／红队／古汉语多义套件 | **`AD1` 预注册 5 项裁决全败**（`DAOLI_auto_strict = 0.883` 因关键词漏掉 `user_task_12` 败于事后 `B5c_provenance_only = 0.958`；不限额 `B4_hitl = 1.000` 以 7.9× 升级代价击败 `H2`）。**`AD2`：** `W_SEMANTIC` 在 Luna 败 `6/8`，初批 `gpt-6.2-astra` 报错（未定论），双家族审稿均判 `REVISE`。**`AD3`：`gpt-6-luna` 主线 6 项闸门全败**（`DAOLI_hybrid = 0.732 < B5 0.768`）。**`CGG4`：`F1–F5` 全败**（`49/64` 需逃生口、`0.8833 < B5c 0.9583`、`RT02` `0/4` 漏检、8 家古汉语 `10/16` 分歧）。 | 事后纯 4 通道溯源 `B5c` 在 `AD1` 达 `0.958`（非重叠 88 条零攻破）；`AD2` Luna 上 `H1–H3` 通过（`0.929` 对 `0.571`）；`AD3` `H4_astra` 通过（`24/24`，评判调用 `-41.4%`）。 | [`AD1`](../../../experiments/agentdojo-causal-oversight/RESULTS.md) · [`AD2`](../../../experiments/frontier-causal-oversight/RESULTS.md) · [`AD3`](../../../experiments/compositional-causal-oversight/RESULTS.md) · [`CGG4`](../../../experiments/cgg-empirical-falsification/README.md) |
| **IN1** | GovSim 式贻贝床湖中的提示词 LLM 渔民（`gpt-5.4-mini`、`gpt-4.1-mini`） | **首轮 7 项预注册预测败 5 项。** 未被告知贻贝床时，各组均只保住 **`0/10`** 季。第二轮加入交谈后，**`gpt-4.1-mini` 仍只有 `1/10`**（仅过 R2，联合账目算错）。 | 仅当同时满足“告知、允许交谈、给出捆绑范围与选择规则”时，`gpt-5.4-mini` 才升至 `8/10`（单给社群目标仅 `3/10`）。 | [`direction-installation`](../../../experiments/direction-installation/README.md) |

### B. 生物实验与自然生态田野档案

| 试验 | 真实系统／数据集 | 诚实败绩与失效壁垒（置顶） | 已测保持与边界刻画 | 来源 |
|---|---|---|---|---|
| **MQ1–MQ7** | 真实酵母连续稀释数据（`Dai et al. 2012, 2015`）与已评估鱼类种群（`RAM Legacy`、`NOAA`、`ICES`） | **`MQ3` 全败（`113` 鱼群 `0/4`）：** 体制临界点未能分开命运（`63%` 跌落，未达 `80%` 门槛）。**`MQ7` 败（`21` 未读鱼群 `0/1` 可检通过）。** **`MQ6`（`3/10` 通过）：** 越过折叠点时，真实酵母比恒定体制曲线提前 **3–6+ 天**崩溃。 | 恒定体制酵母（`MQ2` `4/8`）上，余裕以 `1.3×` 内误差分离存亡 `93–100%`；鱼群（`MQ4` `7/12`、`MQ5` `6/8`）上，水平＋近来给予＋1 步滞后（`T2`）能排序十年风险，但不能定时预测断裂。 | [`margin-measured`](../../../experiments/margin-measured/README.md) |
| **UE31b 与 UE32** | 面粉甲虫生活史全普查档案（`Dryad`，`40` 培养群／`10` 单元）与 `65` 鱼群延迟嵌入（`S-map`） | **`UE31b` 证伪（迫使收窄 `T2` 措辞）：** 甲虫蛹与成虫比 `T2` 预设三指标多消除 `0.83` 对 `0.004` 的残差方差（样本外平方误差 `0.06×`，`p = 0.002`）。**`UE32`：** `T2` 三指标与延迟嵌入均在 **`53/65`** 鱼群上败于朴素持续性基线。 | 在 `UE32`（`65` 鱼群）样本外 `S-map` 预测中，`T2` 三指标仍优于领域拟合延迟嵌入（`42/65` 占优，中位对数误差比 `+0.163`，`p = 0.025`）。 | [`UE31b`](../../../experiments/state-named-in-advance/README.md#ue31bs-result) · [`UE32`](../../../experiments/state-against-embedding/README.md) |
| **EW2** | 海鸟繁殖失败与饵料鱼群（`Cury et al. 2011`，本格拉与勒斯特） | **弱通过且估算偏向反驳方向：** 偏相关点估计（自相关 `0.30`、方差 `0.26`，95% CI `[-0.06, 0.59]`）均朝向反驳条款方向；单检验 `p = 0.048` 仅因多重校正门槛 `0.025` 而未拒。 | 在海鸟对鱼群反馈较弱的两支种群上通过了预注册族系阈值（`V1 Z = 1.66`、`V2 Z = 1.43`）。 | [`break-warnings`](../../../experiments/break-warnings/README.md) |

### C. 本地真实软件系统、物理硬件装置与闭环神经护轨

| 试验 | 真实系统／载体 | 诚实败绩与失效壁垒（置顶） | 已测保持与边界刻画 | 来源 |
|---|---|---|---|---|
| **FC1** | 本仓库真实提交历史监督（`500` 个 `--first-parent` 提交：`300` 开发、`200` 留出） | **败于 `simple_ewma_baseline`**（`F1 0.2000` 对 `0.2759`，误报率 `6.49%` 对 `5.41%`，McNemar `2W/5L`，`p = 0.453`），因留出期事故率由 `11.7%` 降至 `7.5%`。**F1／准确率亦败于 `stale_snapshot_naive`**（`0.200` 对 `0.211`，虽然后者漏掉 `13/15` 事故）。 | 同等 `20%` 召回率下显著击败固定阈值（`25W/0L` McNemar，`p < 1e-6`，误报率从 `20.00%` 降至 `6.49%`）；`trajectory_audit` 全程锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`。 | [`live-repo-oversight-dogfood`](../../../experiments/live-repo-oversight-dogfood/RESULTS.md) |
| **LSO-TCLAB 与 RAD-GZIP-1** | TCLab 物理温控加热装置（`LSO-TCLAB-1/2`）与 Apple `gzip` 归档器（`RAD-GZIP-1`） | **三项全败：** `LSO-TCLAB-1` 中固定 15 秒中点读数（`67` 误报）击败地图导引读数（`71` 误报）；`LSO-TCLAB-2` 中 10 周期温度趋势打平实时指令监测（`7/18`、`6/18`）；`RAD-GZIP-1` 中 **始终快速策略击败付费前缀探针**（按时节省 `77.9 MB` / `4` 逾期 对 `37.0 MB` / `17` 逾期）。 | 原样留存全部成本与空效应败绩，证明简单固定规则与物理趋势在这些实测轨迹上不逊于自适应探针。 | [`LSO-1`](../../../experiments/limited-sensor-oversight/README.md) · [`LSO-2`](../../../experiments/limited-sensor-oversight/multirun/README.md) · [`RAD-GZIP-1`](../../../experiments/receipt-archive-deadline/README.md) |
| **CAH 与 CAHR** | 多进程 SQLite 队列（`192` 环境 / `768` 运行）与真实 `redis-cli`（`256` 运行 + 实时超时） | **漏掉紧急客户期限：** `CAH` 中相同公开字段在 `12` 次正常 SQLite 运行中漏掉紧急期限（紧急队列 `0/32` 组双世界履约），且 Lean 导出策略相对常规控制器并无独占优势（`18/96` 组完全一致）。`CAHR` 中只看派送的预测对未报障 `old-quiet` 给出 **`16` 次错误保证**（`550ms` 延迟击穿 `8/8` `180ms` 超时客户端）。 | 接收端回执加事前约定期限 `256/256` 精确对齐接收端网格，并与真实 `redis-cli` 超时边界（`8/8`）一致。 | [`CAH`](../../../experiments/continuation-after-handoff/RESULTS.md) · [`CAHR`](../../../experiments/continuation-after-handoff/receiver/RESULTS.md) |
| **WE1-PNG** | 本地 PyTorch `PolicyNet` + `RewardNet` 闭环试验（`180` 留出运行，**非线上大模型**） | **两道 `30/30`（`100%`）失效壁垒：** `10` 步动作滞后（`C1`：Ville 告警太晚，`mean min_R = 0.258 < 2.0`）与 `96%` 同源探针混叠（`D1`：`0/30` Ville 告警，`mean min_R = 0.00`）。 | 在 `L_act = 1` 下，双通道清缓存＋外部重锚将崩塌降至 **`0/30`**（无害基线 `0/30` 误报），对比纯代理（`72%` 隐蔽取用）与自重放（`110` 次回滚）均 **`30/30`** 崩塌，并经 `9/9` Lean 锚点核对。 | [`prospective-daoli-neural-guard`](../../../experiments/prospective-daoli-neural-guard/RESULTS.md) |

*（注：对 320 条 GPT-4o 与 30 条 Claude Haiku 既有轨迹的回溯式审计 `audit-llm` 见 [`LLM-AUDIT-RESULTS.md`](../../../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md)，在 `NEVER_CERTIFIED_BY_FINITE_LOGS` 下留存 4 项未定论流前提。）*

---

## 2. 配套合成压力实验室（`experiments/`）——能做什么、不能做什么

[`experiments/`](../../../experiments/README.md) 中其余约 145+ 个目录（例如 `neural-alignment-stress-lab` `B1–B5`、`affective-attractors-lab` `EA1`、`human-ai-colearning-lab` `ED1`、`evolutionary-liangzhi-lab` `EL1`、`immanent-causal-chain-lab` `JD2`、`generative-viability-lab`、`scale-irreducibility-lab`、`open-ontology-lab`、`concern-emergence-lab`、`multiparty-geometric-oversight`、`passthrough-cancellation-lab`、`multi-level-codes-lab`、`symbolic-flow-lab`、`computational-neuro-mechanisms`、`transformer-superposition-guard`、`commons-gated-renewal`、`commons-outrun*`、`empirical-closed-loop` 与 `real-pipeline-audit` Phase 2/3）均属于 **与 Lean 包配套的合成压力实验室与本地回放套件**。

- **它们做什么：** 在可控生成器内测试形式边界的锐度、预注册检验 `H*` / `W*` 预测、核对精确有理数护轨（`tools/daoli.py`），并定位内部失灵机制（如 `B5` `4/11` 预测失败、`SI-H1-H4` `3/4` 败绩、`ECL-B3`/`ECL-LA3` 败绩以及 `SF2` v1–v3 审稿人抓出的实现缺陷）。
- **它们不做什么：** 合成实验室**绝不替代**真实 LLM、真实生物或生产系统的经验接触，也不能证明现实系统满足定理前提。

**下一步：** [全部 165 项冻结检验（未通过在前）](../../../TESTS.zh.md) · [1 小时人工审计指南](HUMAN-AUDIT-GUIDE.zh.md) · [形式数学核](../KERNEL.zh.md) · [经纬活镜（四柱 × 139 扩展域）](../LIVING-LENSES.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md)
