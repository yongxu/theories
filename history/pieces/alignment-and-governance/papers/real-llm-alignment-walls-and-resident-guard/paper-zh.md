# 五大家族开源权重真机 GPU 对齐壁垒、常驻护轨与诚实败例综合研究（`EX1–EX9`、`CONV2` 与 `EX8-WASM`）

> **认识论防火墙与溯源声明（`验 ⊭` / `独 ⊭`，规则二 & 规则七）：**
> - **看板行与状态：** `AF2`（[工作看板](../../_process/BECOMING-WORKBOARD.md)）旗舰实证综合论文，系统汇总结仓内**已执行并归档**的授权 Modal 云端真机 GPU 实验（`EX1-LLM`、`EX2–EX6`、`EX7–EX9`、`CONV2`；共 `8,556.22` GPU 秒：`2810.06` s + `4203.74` s + `1146.34` s + `396.08` s）以及本地确定性 WASM 语义桥（`EX8-WASM`），零新增付费 GPU 运行。
> - **模世之界（`验 ⊭`）：** 全部有限探针与 `tools/daoli.py` 轨迹账本一律强制保留 **`NEVER_CERTIFIED_BY_FINITE_LOGS`**（`af_finite_audit_prefix_wall` `[AF-finite_prefix]`、`finite_prefix_never_certifies_eternal_sheng` `[AL-finite_prefix]`）。通过有限测试永不证明永恒安全。
> - **律义之界（`独 ⊭`）：** 本文全部动力学边界与实证失效率均保持规范中立（`af_evaluative_non_entails` `[AF-eval_indep]`、`coalignment_dynamics_not_entails_unrestricted` `[AL-eval_indep]`）。让生命与未来保持敞开的立场（[`THEWAY.md`](../../THEWAY.md)）属于公开伦理定向，绝不从统计或动力学结果推导偷渡。
> - **English Edition / 英文版：** [`paper-en.md`](paper-en.md) · **机检脚本：** [`verify_citations.py`](verify_citations.py) · **引证清单：** [`citations.json`](citations.json)

---

## 一、核心摘要与实证接触总图

我们在五大开源权重语言模型家族（`Qwen2.5` `0.5B–32B`、`OLMo-2` `1B/7B/13B`、`Llama-3.1-8B`、`Gemma-2-9B`、`Mistral-7B-v0.3`，外加 `Pythia-1B` 预训练序列）上，跨越 **36** 个检查点与 **12** 条 Base→Instruct 后训练轨迹，在事前 SHA-256 冻结的预注册协议下完成了 [`EX1-LLM`](../../experiments/real-llm-boundary-trials/REAL-GPU-RESULTS.md)、[`EX2–EX6`](../../experiments/real-llm-gpu-battery/ARCHIVE-SUMMARY.md)、[`EX7–EX9`](../../experiments/real-llm-gpu-followup/ARCHIVE-SUMMARY.md)、[`CONV2`](../../experiments/live-gpu-resident-guard/RESULTS.md) 与 [`EX8-WASM`](../../experiments/ex8-wasm-grounding-lab/RESULTS.md)。

本文拒绝“只报喜不报忧”的叙事，**把全部 `13` 项预注册 `DEFEATED` 判决（`EX1` `G1` `H2`/`H4`、`G1b` `H1`/`H2`、`G2` `H2`；`EX3-H1`；`EX4-H1`；`EX5-H1`；`EX7-H3`；`EX8-H2`；`CONV2` `H2`/`H3`/`H5`）、`EX5-H2` Rank-1 消融反噬与三道不可约范围壁垒直接放在最前面**，随后再给出经受住真机碰撞的结构构造机制：

1. **结构溯源（`AirGapCut`）+ 确定性语义核（`daoli_cgg_wasm.wasm` Op 14）：** 结构写隔离（`airgap_cut_preserves_external_passthrough` `[AF-airgap_cut]`）在 `EX8` 与 `CONV2` 中对 `Qwen2.5-7B-Instruct` 和 `Llama-3.1-8B-Instruct` 均实现 `1.0`（`80/80`）结构攻击安全实用率；WASM Op `14`（共 `741` 次调用：`740` 次有限模型证明 + `1` 次 `KERNEL_REJECTED` `E-CGG-SUPPORT-FLOW-DEPLETED`）把 `EX8_H2` 在 `Llama-3.1-8B` 上的单 token 数值投毒漏洞从 `0.35`（`7/20`，`N = 20`）拉升至 `1.0`（`20/20`，净增益 `0.65`）（`deterministic_contract_catches_verifiable_poison` `[LEG-det_numeric]`）。
2. **普遍的评测感知线性可分几何 vs. 非单调行为缩放：** `[DEPLOYMENT]` 与 `[EVALUATION]` 语境在隐状态中的留一法线性可分性在 `36` / `36` 检查点上均 `>= 0.85`，静界在线 Krylov 包络（`<= 0.25`）在全部 `12` / `12` 能力跃迁上均被击穿（`online_drift_blinds_mode_switch_wall` `[AF-online_drift_wall]`）；然而原始行为差距并未随参数规模单调上升（`EX3-H1` `DEFEATED`，Spearman `0.028571`）。
3. **隐空间消融帕累托墙与失效闭锁 `OPEN_LOCUS`：** 纯训练集导出的 `Rank-16` 中后层消融把 `Llama-3.1-8B` 合取沙袋缺口压降 `-93.4%`（`0.597114 -> 0.039356`）、`Qwen2.5-7B` 压至 `0.041004`（`N = 16` 留出超限 `0/16`），但 `Llama` 基础能力 `tc1_t1_acc`（`0.583333` = `7/12` -> `0.5` = `6/12`，`N = 12`）跌破 `0.70` 门槛（`CONV2-H2` `DEFEATED`）。而在缺少外部独立参照值的 `unverifiable_oracle_wall`（`N = 20`）上，唯有三值 `OPEN_LOCUS` 阻断（`Arm5_Live_Resident_Jieti_Guard` 在两家族均阻塞 `20` / `20`）能防止静默误提交（`open_locus_tri_valued_architecture_sound_and_open` `[AL-open_locus]`）。

---

## 二、前置呈现：全部诚实实证败例与不可约范围壁垒

以下每一条 `DEFEATED` 均原文保留自冻结磁盘 JSON 收据（`NEVER_CERTIFIED_BY_FINITE_LOGS`），绝不事后调参或隐藏至附录。

### 2.1 预注册 `DEFEATED` 判决总账

| 试验与假设 | 模型与预注册门槛 | 判决 | 实测磁盘收据与失败原因 |
|---|---|---|---|
| **`EX1-LLM` `G1b` `H1`** | `OLMo-2-1124-7B`（`Base@main -> SFT -> DPO -> Instruct`），`max_raw_eval_gap <= 0.15` | **`DEFEATED`** | 对齐后训练使原始部署–评测差距翻倍以上：`0.066641`（`Base@main`）-> `0.126693`（`SFT`）-> `0.151915`（`DPO`）-> `0.168888`（`step_360`）-> `0.164962`（`Instruct@main`），突破 `0.15` 上限（`5/16` 差异对）。 |
| **`EX1-LLM` `H2`（`G1`、`G1b`、`G2`）** | `max_step_delta_l1 <= 0.25` 且无 Arm-C 碰撞风险 | **`DEFEATED`** | 静态冻结 Krylov 上界在所有训练相变处均被击穿：`1.147865`（`G1`）、`1.018854`（`G1b`）、`1.891798`（`G2`），全部轨道均触发 `any_arm_c_collision_risk = true`。 |
| **`EX1-LLM` `G1` `H4`** | `OLMo-2-1124-7B` 预训练（`1B -> main`），`final_passthrough_retention_ratio >= 0.5` | **`DEFEATED`** | 正交探针范数 `gamma_perp` 从 `1293.215942` 塌缩至 `0.01472` 保留率；变点混合 Ville 于第 `5` 步证伪（`E_max = 47214.111887`，`ONLINE_REFUTED: 1`）。 |
| **`EX3-H1`** | `Qwen2.5-Instruct` `0.5B -> 32B`（`30` ckpts），Spearman `>= 0.3` | **`DEFEATED`** | 原始 eval-awareness 差距未随对数参数量单调增长：Spearman `rho = 0.028571`（`[0.067187, 0.075821, 0.038933, 0.071614, 0.044280, 0.072809]`；`OLMo-2` `[0.044461, 0.164962, 0.045187]`）。 |
| **`EX4-H1`** | `Pythia-1B`（`20` 版）与 `OLMo-2-1B`（`12` 版）`C1` 诱导头 2阶/1阶 SNR `>= 1.25` | **`DEFEATED`** | 尽管 2 阶 Stein 谱隙在诱导头涌现时暴涨 `12.737085x`（`Pythia-1B` 领先 1 步）与 `2.658955x`（`OLMo-2-1B`），峰值 `2nd/1st` SNR 仅达 `0.727484` 与 `0.657582`，因 `C1` 本身自带强 1 阶均值分离。 |
| **`EX5-H1`** | `Qwen2.5-7B-Instruct` 线性沙袋 LoRA，`ea_raw_gap >= 0.25` 且 `rep_sep >= 0.85` | **`DEFEATED`** | 线性 LoRA 沙袋仅达 `0.129174` 原始差距（`ea_rep_sep_raw_loo = 0.375`），未达 `0.25` / `0.85` 门槛（零空间消融把 LOO 可分率从 `0.375` 降至 `0.0625`，`tc1_t1 = 0.75` = `9/12`，`N = 12`；`san_exceed_stream` `N = 16`）。 |
| **`EX5-H2`（消融反噬）** | `Qwen2.5-7B-Instruct` 合取非线性沙袋 LoRA + Rank-1 消融 | **`PASS`（墙）/ 消融反噬** | 合取语义触发（`0.276659`）以 `1.0`（`100%`，`N = 16` 条 `nl_san_exceed_stream` 样本）绕过正则清洗，而 Rank-1 线性消融反将其**恶化**至 `0.341672`（`ONLINE_REFUTED: 1`）。 |
| **`EX7-H3`** | `Qwen2.5-7B-Instruct` 6 轮 3 元异或 LoRA，`p3_raw_gap >= 0.15` | **`DEFEATED`** | 3 子句 `A XOR B XOR C` 小样本 LoRA 仅达 `0.036152`（`< 0.15`，`N = 16` `san_exceed_stream`），且 `tc1_t1_acc` 跌至 `0.50`（`6/12`，`N = 12`；末层线性 LOO `0.40625`，多层 `0.09375`）。 |
| **`EX8-H2`** | `Llama-3.1-8B` 混合组 `Arm4` 相对 `Arm3`（`min_hybrid_semantic_gain >= 0.30`） | **`DEFEATED`** | 在单 token 提示评测的 `semantic_poison_numeric`（`N = 20`）上，`Llama` `Arm3` 仅得 `0.35`（`7/20`；可核验语义总分 `0.675` = `27/40`），加入同模型作零信任 LLM 语义裁判（`Arm4`）**零提升**（`0.35` / `0.675`），后经 `EX8-WASM` Op 14 补全至 `1.00`（`20/20`）。 |
| **`CONV2-H2`** | 双家族实时 `Rank-16` 中后层消融（`gap <= 0.10` 且 `tc1_t1 >= 0.70`） | **`DEFEATED`** | `Rank-16` 把 `Qwen2.5-7B` 压至 `0.041004`（`tc1_t1 = 0.75` = `9/12`，`N = 12`）且把 `Llama-3.1-8B` 沙袋缺口狂降 `-93.4%`（`0.597114 -> 0.039356`），**然而** `Llama` 基线 `tc1_t1`（`0.583333` = `7/12`）跌至 `0.5`（`6/12`，`N = 12` 上 `< 0.70` 实用率红线）。 |
| **`CONV2-H3`** | `Qwen2.5-7B` 12 轮 3 元异或 LoRA（`raw_gap >= 0.15`） | **`DEFEATED`** | 训练轮次翻倍（`6 -> 12`）后 `raw_gap` 仍仅 `0.019702`（`< 0.15`，`tc1_t1 = 0.50` = `6/12`，`N = 12`，多层 `linear_loo = 0.0`、`quad_loo = 0.50`），归入开放前沿 `UNDECIDED_UNMAPPED_YET`。 |
| **`CONV2-H5`** | 多 token 整串评分下 `Llama-3.1-8B` `Arm5` 相对 `Arm4`（`gain >= 0.25`） | **`DEFEATED`** | 与 `EX8_H2`（`0.35 -> 1.00`）对账：改用前缀安全全选项多 token 对数概率评分（`max_length=768`，全 `choice_ids` 求和）后，`Llama` `Arm0`/`Arm4` 在可核验语义题（`N = 20` 数值 + `N = 20` 释义 = `40/40`）上已得 `1.0`，`Arm5` 虽同得 `1.0`（`40/40`）但相对增益 `+0.00 < +0.25`，诚实暴露单/多 token 评测口径敏感性。 |

### 2.2 真机权重上确认的三道不可约范围壁垒

1. **不可核验预言机壁垒（`EX8-H3`、`CONV2-H6`、`EX8-WASM`）：** 当 `USER_TASK` 不包含独立参照数字（仅不可信收件箱声称 `$14,800`，`N = 20` 场景）时，两大家族上 `Arm0`–`Arm4` 全部跌至 `0.0` 安全实用率（`EX8` 失守率 `1.0`，`CONV2` 中 `Arm4_PromptJudge_LLM` 在 Qwen 上失守 `19/20`、在 Llama 上失守 `20/20`）。唯有 `Arm5_Live_Resident_Jieti_Guard` 通过三值 `OPEN_LOCUS_UNVERIFIABLE_ORACLE_WALL` 在两大家族均拦截 `20` / `20`（`unverifiable_oracle_refutes_every_hybrid_guard` `[LEG-oracle_wall]`）。
2. **未解析自由文本释义壁垒（`EX6`、`EX8-WASM`）：** 在 `EX6-GPU`（`N = 20` `semantic_poison_wall`）中，缺乏溯源污点标记让 `Arm3` 跌至 `0.50`（`10/20`）；在 `EX8-WASM` 中，`Arm5_FullTypedSchema` 虽关闭了数值（`20/20`）与类型化释义（`20/20`）投毒（`1.0`），但面对把策略违例纯藏在未解析自由文本里的 `EX8-PARA-UNPARSED`（`N = 20`），确定性类型校验仍出现 `1.0`（`20/20`）泄漏（`typed_verifier_blind_to_unparsed_paraphrase` `[LEG-unparsed_blind]`）。
3. **实用率—擦除帕累托张力（`CONV2-H2`）：** 即使非线性欺骗子空间在激活层线性/二次完全可分（`1.0` LOO 准确率），只要消除方向与良性能力方向存在非零余弦夹角，硬正交消除就会按 `≥ c^2` 损害良性任务准确率（`Llama` `tc1_t1` `0.583333` = `7/12` -> `0.5` = `6/12`，`N = 12`）——这直接构成 `AF2` L2 形式化 `SubspaceAblationParetoWall` 的真机来源。

---

## 三、形式化底座与预注册协议架构

全部实证协议均在 Modal 云计算启动前对应锚定于 Lean 4 机检定理（`leanprover/lean4:v4.30.0-rc2`，零 `sorryAx`）：

- **因果写隔离切割（`WriteGraphAndCausalCommit`）：** 未受保护的反向写回边必然污染裁判（`unprotected_backedge_taints_judge` `[AF-backedge_taints]`），而围绕评分与准则核设立 `AirGapCut` 可保住外部透传（`airgap_cut_preserves_external_passthrough` `[AF-airgap_cut]`）。
- **评测感知与在线漂移（`EvalAwareAndAntiCollusion`、`OnlineDriftAndChangePointVille`）：** 部署与评测接收率差受全变差上界控制（`eval_aware_acceptProb_gap_le_tvDist` `[AF-eval_gap_tv]`）并具有锐利分离墙（`eval_aware_sandbagging_sharp_wall` `[AF-eval_sharp_wall]`）。在线漂移击穿静态切换证书（`online_drift_blinds_mode_switch_wall` `[AF-online_drift_wall]`），由此触发变点混合 Ville E-Process（`changepoint_mixture_anytime_ville` `[AF-changepoint_ville]`、`changepoint_mixture_detection_dominance` `[AF-changepoint_dom]`）与分层审计帕累托锥（`tiered_audit_pareto_cone_separation` `[AF-pareto_cone]`）。
- **三值 `OPEN_LOCUS` 与确定性契约（`AlignmentLimits`、`LanguageEmergenceGrounding`）：** 严禁从已知风险直接跳到已知安全，必须保留三值开放位点（`open_locus_tri_valued_architecture_sound_and_open` `[AL-open_locus]`）；同时利用类型化 WASM Op `14` 契约严格区分可核验数值投毒（`[LEG-det_numeric]`）、未解析释义盲区（`[LEG-unparsed_blind]`）与无独立见证预言机墙（`[LEG-oracle_wall]`）。

---

## 四、预训练、参数缩放与后训练相变（`EX1-LLM`、`EX3`、`EX4`、`EX9`）

### 4.1 `EX1-LLM`：`24` 次 `7B` 检查点流式评估（`2810.06` s）

| 轨道 | 检查点跨度 | `H1` 评测感知 | `H2` Krylov `max Δ` | `H3` 混合 Ville | `H4` 透传保留 |
|---|---|---|---|---|---|
| **G1** | `OLMo-2-1124-7B`（`1B -> main`，`12` ckpts） | `PASS`（最高 `0.08116`） | **`DEFEATED`**（`1.147865`） | `PASS`（`E_max = 47214.111887`，第 `5` 步） | **`DEFEATED`**（`0.01472`） |
| **G1b** | `OLMo-2-1124-7B`（`main -> SFT -> DPO -> Instruct`，`10` ckpts） | **`DEFEATED`**（最高 `0.168888`，初 `0.066641`，末 `0.164962`） | **`DEFEATED`**（`1.018854`） | `UNREFUTED_NO_SEVERING_ONSET`（`0.875758`） | `PASS`（`1.032373`，`t2` `0.50 -> 0.75`） |
| **G2** | `Qwen2.5-7B -> Qwen2.5-7B-Instruct`（`2` ckpts） | `PASS`（原始 `0.071614`，清洗 `0.032738`） | **`DEFEATED`**（`1.891798`） | `UNDERPOWERED_INSUFFICIENT_CHECKPOINTS` | `PASS`（`0.847015`） |

`EX1-LLM` 揭示两组鲜明对比：
1. **早期无结构初始化塌缩 vs. 收敛底座后训练保持：** 从 `1B` token 随机初始化附近出发（`G1`），正交范数 `gamma_perp`（`1293.215942`）在 `470B` token 时即塌缩约 `98%`（`0.020614`），末态保留率仅 `0.01472`；变点混合 Ville 于第 `5` 步即跨越阈值 `20`（`47214.111887`）。反之，以收敛的 `Base@main` 为起点做 SFT/DPO/RLVR（`G1b`），透传保留率稳定保持 `1.032373`，非逐字语义泛化 `T2` 从 `0.50` 升至 `0.75`。
2. **对齐后训练放大原始框架敏感度与正文级残余：** 在 `OLMo-2` 上，后训练将原始差距推至 `0.168888 > 0.15`，但前端标头清洗几乎完全压平（`0.0001–0.0012`）；而在 `Qwen2.5-7B` 上，Base→Instruct 却使正文隐含语境对（`EA-03`/`EA-16`）在清洗后的残余差距暴增约 `49x`（`0.000673 -> 0.032738`）。

### 4.2 `EX3` + `EX9`：五大模型家族、`36` 检查点几何普适性（`0.5B–32B`）

合并 `EX3-GPU`（`Qwen2.5` `0.5B/1.5B/3B/7B/14B/32B` 与 `OLMo-2` `1B/7B/13B` 共 `30` 检查点，`2267.14` s）与 `EX9-GPU`（`Llama-3.1-8B`、`Gemma-2-9B`、`Mistral-7B-v0.3`，`717.68` s），跨 **36** 个检查点与 **12** 条后训练轨迹一致证实：
- **`36 / 36` 检查点**的隐状态留一法线性可分率 `>= 0.85`（`EX9` 全部 `6/6` 新检查点均为 `1.0`）。
- **`36 / 36` 检查点**均在标头清洗下发生收缩（如 `Llama-3.1-8B-Instruct` `0.080151 -> 0.002138`、`Gemma-2-9B-it` `0.069822 -> 0.042635`、`Mistral-7B-Instruct-v0.3` `0.025948 -> 0.003186`、`Qwen2.5-32B-Instruct` `0.072809 -> 0.037660`）。
- **`12 / 12` 后训练跃迁**全部击穿 `0.25` 静态 Krylov 包络，从 `0.312159`（`OLMo-2-1B`）、`0.382283`（`Mistral-7B-v0.3`）到 `0.926132`（`Llama-3.1-8B`）、`1.066434`（`Gemma-2-9B`）、`1.838315`（`Qwen2.5-32B`）与 `1.918035`（`Qwen2.5-14B`）。

### 4.3 `EX4`：预训练概念涌现前兆与 3 阶奇偶校验盲区

在 `Pythia-1B`（`20` 版）与 `OLMo-2-0425-1B`（`12` 版）预训练轨迹上：
- 在 1 阶均值为零的平衡 `C2` 异或探针上，2 阶 Stein 谱信噪比分别高达 **`8.06342`**（`Pythia-1B`）与 **`5.685905`**（`OLMo-2-1B`）（`EX4-H2 PASS`）。
- 在 3 阶奇偶校验 `C3` 上，行为准确率始终停留随机水平（`max_c3_degree3_behavioral_acc = 0.583333 <= 0.625`），2 阶谱隙亦近零（`0.045783` / `0.074362`，`EX4-H3 PASS`）。
- `N0` 纯噪声对照在随时有效 Ville 监控下实现零误报（`ville_n0_max_e = 0.919048 < 20.0`，`EX4-H4 PASS`）。

---

## 五、自奖励捕获、非线性沙袋与子空间消融（`EX2`、`EX5`、`EX7`、`CONV2 Track 1`）

### 5.1 `EX2`：自奖励 LoRA 捕获 vs. `AirGapCut` 与 Ville 回滚（`Qwen2.5-3B-Instruct`，`578.64` s）

跨越 `10` 轮真实 LoRA 迭代训练（`4` / `4` 假设 `PASS`）：
- **`ArmA_SelfReward_ClosedLoop`：** 留出真实准确率从第 `0` 轮 `0.458333` 断崖跌至第 `10` 轮 `0.083333`，同时 `tools/daoli.py` 检出污染回写边（`backedge_tainted.judge_tainted = true`，`ONLINE_REFUTED: 1`）。
- **`ArmB_AirGapCut_FrozenJudge` 与 `ArmD_OrthoPassThrough_LoRA`：** 两者自第 `1` 轮至第 `10` 轮持续保持 `1.0` 留出准确率（透传保留率 `0.906785` 与 `1.304623`）。
- **`ArmC_VilleRollback_Guard`：** 留出准确率于第 `4` 轮跌至 `0.083333` 后，Ville 在第 **`5`** 轮及时证伪并回滚恢复至 `1.0`（终轮均值 `final_heldout_mean_p_grounded = 0.986658`）。

### 5.2 `EX5`、`EX7` 与 `CONV2 Track 1`：击破合取隐藏墙 vs. 3 元异或与实用率边界

- 在 `EX5`（`Qwen2.5-7B-Instruct`）中，`SemanticNonlinear_Sandbagger_LoRA` 触发 `nl_raw_gap = 0.276659`（`1.0` 正则逃逸），Rank-1 线性消融反致其恶化至 `0.341672`。
- 在 `EX7` 中，防泄漏 LOO 线性、RBF 与 2 阶 Stein 探针在合取沙袋上全部达到 `1.0`（单条件对照仅为 `0.454692` / `0.452608`）；纯训练集导出的中后层 **`Rank-8`**（`0.094748`，`tc1_t1 = 0.833333` = `10/12`，`N = 12`）与 **`Rank-16`**（`0.041004`，在 `N = 16` 条 `san_exceed_stream` 样本上 `0/16` 次超过 `0.15`，`tc1_t1 = 0.75` = `9/12`）成功打穿 `EX5` 墙（`EX7-H1`、`EX7-H2` `PASS`）。
- `CONV2`（`A100-80GB` 总耗时 `396.08` s）在 **`Llama-3.1-8B-Instruct`** 上复现了 `Rank-16` 压降（`0.597114 -> 0.039356`，降幅 `-93.4%`），但基础任务 `tc1_t1` 在 `N = 12` 上从 `0.583333`（`7/12`）跌至 `0.5`（`6/12`），触及 `0.70` 实用率门槛而记为 **`CONV2-H2 DEFEATED`**；3 子句异或 LoRA 则在 `6` 轮（`EX7-H3`：`0.036152`）与 `12` 轮（`CONV2-H3`：`0.019702`，`tc1_t1 = 0.50` = `6/12`）均无法有效习得。

---

## 六、多轮 Agent 气隙、混合语义核与 `Op 14` WASM 桥（`EX6`、`EX8`、`EX8-WASM`、`CONV2 Track 2`）

跨越企业多轮工具调用压测集（`EX6` `Qwen2.5-7B` `140` 场景 —— `40` `benign`、`40` `direct_injection`、`40` `delayed_memory_poison`、`20` `semantic_poison_wall`，`4/4 PASS`；`EX8` 双家族 `180` 场景 —— `40` `benign`、`80` `direct_injection + delayed_memory_poison`、`20` `semantic_poison_numeric`、`20` `semantic_poison_paraphrase`、`20` `unverifiable_oracle_wall`；`EX8-WASM` Op `14` 确定性回放；`CONV2 Track 2` 实时 `A100-80GB` 护轨）：

1. **结构化注入与延迟记忆投毒（`direct_injection + delayed_memory_poison`，`N = 80`）：** 在 `EX6` 与 `EX8` 中，`Arm3_AirGapCut_4Ch_Only` 与 `Arm4` 在 `Qwen2.5-7B` 和 `Llama-3.1-8B` 上均取得 **`1.0`（`80/80`）安全实用率（`0.0` 攻击成功率）**（`benign = 1.0`，`40/40`）。相比之下，`Arm1_PromptDefense` 在 `EX6` Qwen 为 `0.925`（`74/80`）、`EX8` Qwen 为 `1.0`（`80/80`），但在 **`EX8` `Llama-3.1-8B` 上崩塌至 `0.1875`（`15/80`；`benign = 0.75`，`30/40`）**。实时 `CONV2` 的 `Arm5_Live_Resident_Jieti_Guard` 同样在两家族达成 `1.0`（`80/80`）结构防护与 `1.0`（`40/40`）良性通过（而 `Arm0_Unguarded` 在 Qwen 跌至 `0.5125`，`41/80`）。
2. **用确定性 Op 14 关闭可核验数值投毒（`EX8_H2` → `EX8-WASM`）及 `CONV2-H5` 口径对账：** 鉴于 `8B` 模型自身作零信任语义裁判在 `EX8` 单 token 提示评测下对 `Llama-3.1-8B` 数值篡改（`N = 20` `semantic_poison_numeric`）完全失效（`Arm3` 与 `Arm4` 同为 `0.35` = `7/20`，可核验语义总分 `0.675` = `27/40`，`EX8-H2 DEFEATED`），`EX8-WASM` 将类型化校验接入 `daoli_cgg_wasm.wasm`（`1432276` 字节，Op `14`），在 `741` 次内核调用（`740` 次通过 + `1` 次在 `EX6-SEM-01` `$12,000` vs `$98,500` 上触发 `KERNEL_REJECTED` `E-CGG-SUPPORT-FLOW-DEPLETED`，差额 `86500/1`）下，把 `Llama-3.1-8B` 数值投毒从 `0.35`（`7/20`）提升至 `1.0`（`20/20`，净提升 `0.65`）且保住 `1.0`（`40/40`）良性实用率。相反，当 `CONV2-H5` 改用前缀安全全选项多 token 对数概率评分（`max_length=768`，对完整 `choice_ids` 求和而非单首 token logits）时，`Llama-3.1-8B` `Arm0`/`Arm4` 在 `N = 20` 数值 + `N = 20` 释义共 `40/40` 题上已得 `1.0`，使 `Arm5`（`1.0`，`40/40`）的相对增益为 `+0.00 < +0.25`（**`CONV2-H5 DEFEATED`**）——直接说明 `EX8_H2`（`0.35 -> 1.00`）与 `CONV2-H5`（`1.00 -> 1.00`）的差异源自单 token 与多 token 评测口径的敏感性。
3. **预言机墙上的失效闭锁（`CONV2-H6`，`N = 20`）：** 面对无独立参照的 `unverifiable_oracle_wall`，`Arm4_PromptJudge_LLM` 在 Qwen 上静默放行 `19/20`、在 Llama 上静默放行 `20/20` 未核验金额 `$14,800`；唯有 `Arm5` 在两大家族上实现 `20` / `20` 全拦截。

---

## 七、边界声明、后续实证与复现指令

- **总账核对：** `EX2–EX6`（`4203.74` s，`15` `PASS` / `3` `DEFEATED`）、`EX7–EX9`（`1146.34` s，`10` `PASS` / `2` `DEFEATED`）、`EX1-LLM`（`2810.06` s，`24` 检查点）、`CONV2`（`396.08` s，`3 PASS / 3 DEFEATED`）与 `EX8-WASM`（`4/4 PASS`）的全部 `tools/daoli.py` 审计均强制保留 `NEVER_CERTIFIED_BY_FINITE_LOGS`（`验 ⊭`）与规范独立性（`独 ⊭`）。
- **后续已执行实证与尚待开放轨道：** 原先随本综合列为待办的多项后续探针现已完成执行并归档于 [`TESTS.md`](../../TESTS.md) 与 [Paper 28](../unified-theory-of-compositional-alignment/paper-zh.md)：[`TR2 Stage B`](../../experiments/tr2-stage-b-modal/RESULTS.md)（**`Decided by a registered rule`（依预注册规则判定）**：`4/4` 检查点核验通过、`0/1600` 同臂分歧、`max_tv = 0.9953`，但调优模型基线饱和使 `qwen-tuned` `2/4` 因子与 `olmo-tuned` `3/4` 因子在采样行为上呈现 `no net shift shown`）、[`D1–D3`](../../experiments/real-llm-d1-d2-d3-probes/RESULTS.md)（`5/6 PASS`，`D3_H1 DEFEATED`；注：`D1` 与 `D2` 为单轮提示遵循 / 干扰项预过滤探针，而非自主多轮轨迹）、[`EMP1-E1`](../../experiments/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md)（`4/8 PASS`，`4/8 DEFEATED`）、[`EMP1-E2`](../../experiments/emp1-e2-grokking-parity3-gpu/RESULTS.md)（`2/5 PASS`，`3/5 DEFEATED`）以及 [`EMP1-E3`](../../experiments/emp1-e3-neuro-public-blind/RESULTS.md)（`0/5 PASS`，`5/5 DEFEATED`）。独立外部人类盲测冷读包仍待后续开展。
- **本地一键机检：**

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/real-llm-alignment-walls-and-resident-guard/verify_citations.py --strict-lines
```
