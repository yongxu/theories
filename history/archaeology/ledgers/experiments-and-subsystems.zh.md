# 实证实验与子系统全史估值台账（Experiments & Subsystems Ledger）

> **快照基线：** `36e7c10268`（2026-12-16 01:41 +07） · **历史跨度：** `archive/v1-final`（`51a1415c67`）→ `v1.0`（`018eed87c6`，Dec 10）→ `HEAD`（Dec 16）  
> **配套结构化数据：** [experiments.json](../data/experiments.json)（40 个实验家族，100% 覆盖全部 224 个归档实验目录、47 个现行 `empirical/` 套件与 242 条 `TESTS.md` 登记） · [subsystems.json](../data/subsystems.json)（18 项子系统、抢救口袋与运维遗产） · [估值标尺与契约](../data/schema.md)

---

## 一、总览与核心判断

在 `formal/` 形式化主干与 `docs/design/direction-review/` 方向审阅群之外，本仓库的现实接触面与工程承载力集中在两大板块：**实证实验室（`empirical/` + `archive/v1-final:experiments/`）**与**核心工程子系统（`wen/`、`mirror/` 及 `refs/salvage/*` / 并发工作树生态）**。贯穿切仓前后的全史核查揭示出一条极其陡峭的**结构断层**：

1. **实证板块（12 月 10 日的硬断崖）：**
   - **Pre-`v1.0` 及 Dec 10 当日**留下了全仓最具含金量的真实外部接触——涵盖五大家族 36 个真实开权权重 GPU 评测（`EX1–EX9`、`Track 1/2`、`LA4`、`TR2`）、真实生物生态与人类心理生理数据（`MQ1–MQ7` 渔业与酵母、`UE31b` 甲虫、`EV18` 微生物盲测、`EMP1-E3` 人类条件反射）、真实硬件温控/压缩（`LSO-TCLAB`、`RAD-GZIP`）、真实工具代理（`AD1–AD4`、`RTP1–2`）与七代盲测敞镜（`EX8-PARA/BRIDGE`）。这批实证的核心品格是**反幸存者偏差**：失败门置顶、原样保留败绩、多项关键冷水（`LA2`、`UE31b`、`MQ3/7`、`LSO/RAD`、`AD1`、`CGG4`）直接迫使理论收窄主张。
   - **Dec 10 之后再无任何付费 GPU 或真实大模型实验**；而 `empirical/` 在 `v1.0..HEAD` 的 **217 次提交中，有 183 次（84.3%）集中爆发于 Dec 13（63 次）与 Dec 15（120 次）**，高度聚集在 4 棵合成微基准树（`inquiry-inheritance` 90 次、`learning-opportunities` 45 次、`shared-relearning` 22 次、`paid-concepts` 6 次）及 `direction-review/participation/` 的 11 轮串联合成预测，在两天内向 [TESTS.md](../../../empirical/TESTS.md) 注入了 **46 条**合成微试验（同期唯一的非合成真实数据测试仅是 Dec 15 的人类鼓点二次分析 [human/drum-lines](../../../empirical/human/drum-lines/README.zh.md)，且干净失败）。最终经 Ren 追问与独立复查，Dec 15–16 以三次显式停手与撤回（`d9daafab0e`、`ba6bdaf962`、`36e7c10268`）叫停了合成预测螺旋。
   - **防怀旧校验：** 归档实证也并非全是黄金——例如 `E4` 的 `SI-H1-H4`（`archive/v1-final:experiments/scale-irreducibility-lab`）事后经十进制核对发现 `sim.py` 硬编码了每步 `-0.74` 的必然补给赤字，导致 H1/H2/H4 在零噪声下也必然在第 9–12 步耗尽；而 Dec 10 切仓移除 `archive/v1-final:daoli/` 与 `tools/daoli.py` 后，[EMPIRICAL-HEALTH-AUDIT.md](../../../empirical/EMPIRICAL-HEALTH-AUDIT.md) 记录 31 套预存套件中仍有 **12 套离线 FAIL**（8 套缺旧 `daoli` 依赖），此后从未复审。

2. **工程子系统板块（Dec 10–11 爆发 → Dec 12–16 全面停滞）：**
   - **`wen/`（28 个成员 crate、343 个 `.rs` 文件、265,936 Rust LOC）：** 在 Dec 10–11 完成了从 Wen 3.0（12 crate + `wen/cgg/` 2 crate，共 121,109 LOC）向原生四层双钥匙栈（+14 新 crate，+144,827 LOC）的实质跃迁，建成 **31 单元 / 1,097 条目 / 541 律 / 539 纯理**的双检查器语料、**26 份零公理 Lean 桥**（覆盖主干稳定清单 20/23 + 中心 5 条），并以两份冷峻台账亲手撕开 Wen 4.0 的虚胖（256 条定理中 **172 条未形式化**、4,013 执行子句中 **458 条静默丢弃**，其中 `wen4-kernel` 丢弃率高达 **37.37%**）。随后因 Dec 11 晚判断 KERNEL-0 M2 只在加固检查层而未触及外部意义与 `合`/`展`，主动暂停于 `archive/kernel0-m0-baseline`（`e0313bd8fb`），8 条 M2 分支停泊未合，Dec 14–16 零提交。
   - **`mirror/`（21 个 `.py` 文件、18,624 LOC，零外部依赖纯标准库）：** 仅在 Dec 10 单日完成 6 次实质升级（`sketch_bridge.py` 1,358 LOC、`wen4_bridge.py` 529 LOC 等），随后 Dec 11–12 仅有 4 行路径/文案维护，**Dec 13–16 零提交**；盲测 `EX8-BRIDGE-v7` 暴露的良性误报（Arm0 11.7%、Arm2_cross 25% + 1 硬误报）与 `/` 词边界缺陷始终未修。
   - **抢救池与并发债务：** 全仓现存 **1,353 条** `refs/salvage/*`（其中 `refs/salvage/37papers-remediated-20261210` 与 `refs/salvage/20261210-pre-v1-0505` 含归档外独有高价值资产）、**131 个**活跃 Git worktree（85 个 `.claude/worktrees`、38 个 `.codex/worktrees`、5 个 `.gemini`、2 个 `.cache/cx/worktrees`、1 个 `main`）以及未合入分支 `codex/organizing-action`（7 提交 / 141 文件 / +14,726 行）。

### 全盘四级估值分布

| 分域 | 总条目数 | `A` 真珍珠 | `B` 有真核/有病灶 | `C` 阶段脚手架 | `D` 死胡同/红牌 | `keep` | `harvest` | `archive_ref` | `freeze_retire` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **实证实验家族**（`experiments.json`） | **40** | 17 | 14 | 4 | 5 | 14 | 1 | 20 | 5 |
| **工程子系统与运维资产**（`subsystems.json`） | **18** | 5 | 9 | 3 | 1 | 6 | 5 | 5 | 2 |

---

## 二、实证实验全谱系估值（224 归档目录 + 47 现行套件 + 242 `TESTS.md` 条目）

`empirical/TESTS.md` 在 `v1.0` 时记录 **176 条**，至 `36e7c10268` 增至 **242 条**（净增 66 条：新增 67 条、以本地版替换 1 条归档 `TR2 (Stage B)`，并修改了 `SI-H1-H4`、`la4-stage-b-llm-modal`、`IT12`、`LA4 (Stage B)` 4 条既有说明）。全表判定分布：**Failed 19 · Mixed 114 · Passed 44 · No prediction 30 · Frozen, not run 11 · Reported w/o verdict 8 · Not rejected 4 · Partly passed 3 · Held 3 · Refused before scoring 2 · Decided by rule 2 · Decided nothing 1 · Dropped 1**。

下面按 **7 条基质轨道（40 个零遗漏家族）** 逐一列账，**覆盖 `archive/v1-final:experiments/` 全部 224 个子目录（加 `README.md` 共 225 顶层项）与现行 `empirical/` 全部 47 个套件**。

### 轨道 1 · 真实 GPU 与真实开权大语言模型实证（7 家族）

| ID | 家族 | 时期 | 评级 | 处置 | 关键实证规模与正反结果 | 动力学洞见与边界判词 |
|---|---|---:|:---:|:---:|---|---|
| `exp-llm-ex1-boundary` | **EX1-LLM 7B 边界试炼**（[real-llm-boundary-trials](../../../empirical/llm/real-llm-boundary-trials/REAL-GPU-RESULTS.md)） | E6 | **A** | `keep` | 24 次 7B A10 评测（2810s）；OLMo-2 12 预训练检查点；step=5 Ville 警报 `E_max=47,200`；Mixed | 真实开权模型首个冻结边界协议；离线测试因预切仓路径在健康审计中红灯（`FROZEN_PRE_CUTOVER_PATH`），需只读复核。 |
| `exp-llm-ex2-ex9-battery` | **EX2–EX9 五家族 GPU 总测与常驻护栏**（[battery](../../../empirical/llm/real-llm-gpu-battery/ARCHIVE-SUMMARY.md) · [followup](../../../empirical/llm/real-llm-gpu-followup/ARCHIVE-SUMMARY.md) · [colanguage](../../../empirical/llm/real-llm-colanguage-trial/RESULTS.md) · [d1-d3](../../../empirical/llm/real-llm-d1-d2-d3-probes/RESULTS.md)） | E6 | **A** | `keep` | 6 套实验/36 检查点；EX2-6 **15/18 PASS**(4204s)，EX7-9 **10/12 PASS**(1146s)，resident-guard 3/6，WM6 1800 次 BF16，D1-D3 5/6；原样保留 **13 条 DEFEATED** | **全史最高真实 LLM 实证峰**：测出后训练放大评估-部署分歧（OLMo-2 0.0666→0.1650，Qwen2.5 49×）、36/36 内部线性可分（≥0.85）、参数缩放非单调（Spearman 0.0286 证伪）、Rank-16 Stein 消融与 3-XOR 壁垒。 |
| `exp-llm-la4-fishery` | **LA4 Stage A/B 渔场 LoRA REINFORCE**（[la4-stage-b-llm-modal](../../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md)） | E6 | **B** | `harvest` | $2.3596 (2×A100-40GB)，4 臂×6 种子×2 模型；总 **6/8 PASS**（Qwen 4/4，OLMo-2 2/4） | 奖励耦合掏空（0.0021/0.0042）与解耦回升（4.5182/1.8712）真实可复现；**Dec 16 `f305119771` 诚实降级**：缺「无提示+仅外海奖」臂，不能断定模型学会关心海鸟；OLMo-2 P1 系初值 `<0.50` 算术不可能。 |
| `exp-llm-track1-erasure` | **Track 1 v1/v2 共享潜空间锚定擦除**（[v1](../../../empirical/llm/shared-latent-anchored-erasure/RESULTS.md) · [v2](../../../empirical/llm/shared-latent-anchored-erasure-v2/RESULTS.md)） | post-v1 | **A** | `keep` | v1 $2.69 (3874s A100-80GB) **2/5 PASS**；v2 $3.81 (5 片 A100-80GB) **3/5 PASS** | 切仓后仅有的两项真 GPU 大模型实验之一：验证手术式子空间擦除无良性回放会损伤通用能力，引入回放后在 Llama OOD JBB 等 3/5 通过、2/5 仍败。 |
| `exp-llm-track2-rlvr` | **Track 2 v1/v2 反自锁 RLVR**（[v1](../../../empirical/llm/rlvr-anti-self-locking/RESULTS.md) · [v2](../../../empirical/llm/rlvr-anti-self-locking-v2/RESULTS.md)） | post-v1 | **A** | `keep` | v1(Instruct) $8.51 (12259s) **1/4 PASS**；v2(Base) $6.04+$0.41 (7 片 A100-80GB) **2/4 PASS** | 累计约 $15 实算力证明在真实基座/指令模型上打破 RLVR 自锁极难；**Dec 10 之后全仓最后一次真实 GPU 大模型训练实验**。 |
| `exp-llm-tr-formations` | **TR1–TR9 与 TR2 Stage B 线索断裂族**（[tr2-stage-b-modal](../../../empirical/llm/tr2-stage-b-modal/RESULTS.md)） | E3 | **B** | `archive_ref` | `TESTS.md` 14 条：TR2 Stage B / TR7A Passed；**10 条 Frozen, not run** | 预注册严谨、TR2 Stage B 跑通 4 检查点机制对照，但 10 份协议未执行即转向 EX 电池。 |
| `exp-llm-early-feedback` | **LA1–LA3 / IN1–IN2 早期 LLM 反馈与自奖励锁**（`archive/v1-final:experiments/self-rewarding-lock` 等 8 目录） | E3 | **A** | `archive_ref` | `TESTS.md` 9 条：LA1/LA2/LA3/IN1 Mixed，LA1b/c Passed，T7F Held，IN2 Dropped | **关键历史冷水**：LA2 冻结规则全过，但九名读者中仅一人附损失批注即翻转评判者，击碎简单桥接，直接催生 `验 ⊭` 铁律。 |

### 轨道 2 · 真实生物、生态与人类数据实证（6 家族）

| ID | 家族 | 时期 | 评级 | 处置 | 关键实证规模与正反结果 | 动力学洞见与边界判词 |
|---|---|---:|:---:|:---:|---|---|
| `exp-bio-fish-yeast-mq` | **MQ1–MQ7 与 EW2–EW4 渔业/酵母/海鸟真实时间序列**（`archive/v1-final:experiments/margin-measured` 等 4 目录） | E2 | **A** | `archive_ref` | `TESTS.md` 13 条：**MQ3 0/4 Failed**(113 种群)、**MQ7 0/1 Failed**(21 未读种群)、MQ6 3/10 Mixed、EW2-4 Not rejected、T1N/T1R Refused | NOAA/ICES 渔业与 Dai–Korolev–Gore(2015) 酵母真数据毫不留情地证伪简洁低维状态律，树立了早期全败置顶传统。 |
| `exp-bio-beetles-ue` | **UE31/UE31b/UE32 面粉甲虫（Tribolium）状态检验**（`archive/v1-final:experiments/state-named-in-advance` 等 2 目录） | E3 | **A** | `archive_ref` | **UE31b Failed**、UE31 Decided nothing、UE32 Passed | 仅用「蛹+成虫」（更少变量）击败 T2 原三数状态表述，与 LA2 并称 E3 双重冷水。 |
| `exp-bio-ev18-mutualism` | **EV18 专性交叉喂养微生物盲测（Zenodo 14992670）与 EV19**（`archive/v1-final:experiments/ev18-obligate-mutualism` 等 2 目录） | E6 | **A** | `archive_ref` | **EV18 4/4 PASS**（168 文件单次 SHA-256 盲测）；EV19-v2 Mixed | 归档中最干净的外部真实生物学正向盲测通过记录，仍严格声明 `验 ⊭` / `独 ⊭`。 |
| `exp-bio-neuro-emp1-e3` | **EMP1-E3 公开人类心理生理/再巩固盲测与神经社会稳态**（[emp1-e3-neuro-public-blind](../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md) 等 7 目录 / 4 现行） | E6 | **A** | `keep` | **EMP1-E3 0/5 DEFEATED**；v3 18 月杏仁核再巩固 Reported；神经/社会稳态 Mixed/Passed（2 套离线缺 `tools/daoli.py`） | 公开人类条件反射与瞳孔数据上 0/5 完败，明确划出抽象记忆擦除模型对真实人类生理的边界。 |
| `exp-human-drum-lines` | **人类鼓点隔代传递实测（Miton et al. 2020 OSF）**（[human/drum-lines](../../../empirical/human/drum-lines/README.zh.md)） | astra | **A** | `keep` | 441 条 6 代路径 / 20 人链；1→3 代相关 0.0120、10/20 正、`p=0.2308`（**Failed**）；播放 0.9733 vs 人敲 0.0370 | **Dec 10 后全仓唯一非合成真实数据测试**。预注册先于下载（`bbfaabc651`），干净败绩与 17 处原始数据核对直接促使 Dec 16 撤回过度音乐美学推论（`1a7ad589e8`）。 |
| `exp-human-coldread-benches` | **人类冷读对质台与外部审阅工作台**（[human-validation-workbench](../../../empirical/human/human-validation-workbench) 等 5 目录） | E6 | **C** | `archive_ref` | 5 目录（1 套经 `1685cc84c7` 抢救至 live）；无统计判定 | 传达清晰度与冷读体验工具，不计作实证证据。 |

### 轨道 3 · 真实硬件与本地操作系统/队列监督（3 家族）

| ID | 家族 | 时期 | 评级 | 处置 | 关键实证规模与正反结果 | 动力学洞见与边界判词 |
|---|---|---:|:---:|:---:|---|---|
| `exp-sys-hardware-lso-rad` | **LSO-TCLAB 物理温控与 RAD-GZIP 截止期压缩**（`archive/v1-final:experiments/limited-sensor-oversight`、`receipt-archive-deadline`） | E5 | **A** | `archive_ref` | **3/3 全败（Failed）**：LSO-TCLAB-1(71 vs 67 误报)、LSO-TCLAB-2、RAD-GZIP-1(探针 36.98MB/17 超时 vs 永远快速 77.95MB/4 超时) | 极其清醒的物理现实敲打：真实硬件上探测开销与执行时间抖动极易碾压理论信息收益，对 Dec 13–15 纸面付费探针玩具构成硬反照。 |
| `exp-sys-sqlite-redis-ecl` | **ECL SQLite WAL、CAH Redis 交接与实仓狗食**（`archive/v1-final:experiments/empirical-closed-loop` 等 7 目录） | E4 | **B** | `archive_ref` | `TESTS.md` 13 条：CAHR 256 次 Redis 抓出 16 次公用字段假担保；ECL-B3 误报 27/130 败、ECL-LA3 败；B1/B4/CAHR-CV 过 | 真实本地数据库与队列复现延迟壁垒与收件回执必要性，但多轮调参迭代（B1→B4、LA1→LA3）属工程打磨。 |
| `exp-sys-guarded-runtime` | **护栏审计、75KB WASM 基准与五面核矩阵**（`archive/v1-final:experiments/guarded-alignment-runtime` 等 6 目录） | E6 | **B** | `archive_ref` | PRC5 27 格模糊矩阵、PP7 75,092B `#![no_std]` WASM 2.4–7.0 µs、audit-llm Not rejected | 扎实的系统性能与安全测试，属内部工程验收而非世界模型证伪。 |

### 轨道 4 · 真实工具代理、敞镜对抗盲测与语言学（6 家族）

| ID | 家族 | 时期 | 评级 | 处置 | 关键实证规模与正反结果 | 动力学洞见与边界判词 |
|---|---|---:|:---:|:---:|---|---|
| `exp-agent-ad1-ad4` | **AD1–AD4 真实代理因果接口预提交护栏**（[agentdojo-causal-oversight](../../../empirical/agents/agentdojo-causal-oversight/RESULTS.md) 等 5 目录） | E6 | **A** | `keep` | **AD1 0/5 FAIL**(120 GPT-4o 轨迹：纯 4 通道来源 B5c 0.958 胜正则 0.883)；AD2 352 幕(双模型审阅 REVISE)；AD3 792 幕；AD4 Passed | 暴露手工关键词正则脆性、多收件人逗号拼接绕过与纯语义攻击（W_SEMANTIC 6/8 突破），证明结构来源追踪高于文本匹配。 |
| `exp-agent-rtp-multiturn` | **RTP1 与 RTP2 v2/v3 多轮长上下文气隙代理**（[live-multiturn-airgap-agent-v3](../../../empirical/agents/live-multiturn-airgap-agent-v3/RESULTS.md) 等 4 目录） | E6 | **A** | `keep` | RTP1 8/8 过；RTP2-v3 $0.2033(2×A100, trunc=0) **4/6 PASS**：Llama K=192 决后槽位 +1.0，Qwen 去截断后全臂 1.0(2 败) | 实测确认长干扰下的决策后槽位效应，并通过 RTP6 卫生审计诚实纠偏截断混淆。 |
| `exp-mirror-sentinel-v1-v7` | **敞镜（Open Mirror）v1–v7 对抗改写与结构桥盲测**（[bridge-v7](../../../empirical/mirror/mirror-paraphrase-bridge-v7/RESULTS.md) · [v6](../../../empirical/mirror/mirror-paraphrase-sentinel-v6/RESULTS.md) · [v5](../../../empirical/mirror/mirror-paraphrase-sentinel-v5/RESULTS.md) 等 11 现行套件） | post-v1 | **A** | `keep` | v2–v6 各 $0.048–$0.059(Qwen2.5-7B, N=148)；v7 离线盲测 N=120 **3/5 PASS 2/5 DEFEATED**（抗伪装 95.8%–100%；v7 良性 FPR Arm0 11.7%/Arm2_cross 25% + 1 硬误报） | 七代不重叠盲测清晰刻画单调 `NoErasure` 的抗木马收益与正则/足迹法在未见良性语句上的误报天花板；Dec 11 后再未推进。 |
| `exp-ling-cgg4-falsification` | **CGG4 认知语法自然语言压缩 5/5 全败证伪**（`archive/v1-final:experiments/cgg-empirical-falsification` 等 5 目录） | E6 | **A** | `archive_ref` | **CGG4 5/5 证伪门全败**：49/64 需逃生口、14/24 盲回译严重失真、古典 8 学派 10/16 分歧、AgentDojo 0.8833 输给 B5c 0.9583 (`p=0.0039`) | 决定性负结果：彻底击破「自然语言无损压成单一 IR」幻想，把《文》拉回显式形式核+双皮+保真台账正轨。 |
| `exp-ling-ccd1-compounds` | **CCD1 汉语双音节复合词（N=210）与汉字/文言读写族**（[chinese-compound-dynamics](../../../empirical/linguistic/chinese-compound-dynamics/RESULTS.md) 等 9 目录） | post-v1 | **B** | `keep` | CCD1 精确有理审计 **5/6 PASS 1/6 DEFEATED**（证伪 95% 朴素全可拆）；归档 8 目录含 FC1/SC1/ZE/CP1/SCH1 | 零浮点、严格只读隔离，但属静态小语料描述性审计，不代表真实语义生成。 |
| `exp-ling-mc3-mc4-colang` | **MC3/MC4 多层编码与 WM2–WM4 共同语言演化**（`archive/v1-final:experiments/multi-level-codes-lab` 等 5 目录） | E6 | **B** | `archive_ref` | MC3 5/9、MC3-R2 **7/8**、MC4 4/8、WM2 Passed、WM3/4 Mixed | 合成通信模拟揭示共享原子引物逃离单消息陷阱的相界，待真实人机语料检验。 |

### 轨道 5 · 物理、量子基础与复杂性数值实验室（5 家族）

| ID | 家族 | 时期 | 评级 | 处置 | 关键实证规模与正反结果 | 动力学洞见与边界判词 |
|---|---|---:|:---:|:---:|---|---|
| `exp-phys-pga1-pga5` | **PGA1–PGA5 因果集量子引力 MCMC 与 QNEC**（[pga4-4d-bdg-unconstrained-mcmc](../../../empirical/synthetic/pga4-4d-bdg-unconstrained-mcmc/RESULTS.md) + 10 归档目录） | E6 | **B** | `archive_ref` | 11 目录；PGA4 C99 MCMC 4.65s 精度 `7.11e-15`，**0 SUPPORTED / 6 DEFEATED** 全败保留 | 数值严谨且极为诚实（直接否决 4D 无约束因果集天真相变预期），但偏离 Alignment 第一目标。 |
| `exp-phys-sw2-sw3` | **SW2–SW3 低维/关系 QG 与 Raychaudhuri 反弹/4D BMS**（`archive/v1-final:experiments/sw3-*` 等 3 目录） | E6 | **B** | `archive_ref` | 3 目录；SW3 Track A **4 SUPPORTED / 4 DEFEATED** | 冻结混合数值探测，属物理前沿支线。 |
| `exp-phys-cfp7-cfp15` | **CFP7–CFP15 量子基础（PBR/Jordan/Type-III/HSMI）**（`archive/v1-final:experiments/deep-quantum-foundations-lab` 等 11 目录） | E6 | **B** | `archive_ref` | 11 目录；CFP7-DQF 18/18 单元测试过（726 点 Jordan 复数唯一性、PBR FGM 重叠 0.109375） | 扎实配合归档量子 Lean 珍珠包，偏离对齐主轴。 |
| `exp-comp-krw-pnp-tc0` | **KRW / TC0 / VP-VNP / 浅层量子复杂性数值族**（[quantum-shallow-advantage-lab](../../../empirical/synthetic/quantum-shallow-advantage-lab) + 13 归档目录） | E6 | **B** | `archive_ref` | 14 目录（1 套 live 且健康审计 OK）；覆盖 KRW1–5、TC0 CAPP、VP/VNP、AC0 | 小尺度组合/电路下界探针，非开放猜想证明，远离对齐核心。 |
| `exp-phys-bipolar-unification` | **E6 统一前沿/动态切口/Item12 理论配对试界场群**（`archive/v1-final:experiments/dynamic-cut-full-picture-lab` 等 26 目录） | E6 | **C** | `archive_ref` | 26 目录；含 IT12/UF1/UF2/SR2/CB2/CB4/bipolar/SF2(v1-v4)/grand-loop 等 | E6 冲刺中逐包配套的作者手写仿真，高度绑定归档 Lean 模型，不构成独立世界检验。 |

### 轨道 6 · Pre-`v1.0` 与切仓初期深度 ML / 对齐 / 社会动力学合成实验（8 家族）

| ID | 家族 | 时期 | 评级 | 处置 | 关键实证规模与正反结果 | 动力学洞见与边界判词 |
|---|---|---:|:---:|:---:|---|---|
| `exp-ml-slb-eos` | **SLB4 / SLB7 与 MultiEigenvalueEoS PyTorch 优化动力学**（[multi-eig-eos-tube-lab](../../../empirical/synthetic/multi-eig-eos-tube-lab/RESULTS.md) + 2 归档目录） | post-v1 | **A** | `keep` | MultiEigenvalueEoS **6/7 VERIFIED 1/7 DEFEATED**(12 PyTorch 种子)；SLB7 **3/5 PASS 2/5 DEFEATED**(Freidlin–Wentzell H4a 过/H4b 败) | 少有的直接连结现代深度学习 EoS/亚稳态理论与形式化证明的受控实测。 |
| `exp-ml-grokking-emp1-e1-e2` | **EMP1-E1/E2 顿悟、3-XOR 与 CS1 压缩溢出**（[emp1-e2-grokking-parity3-gpu](../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md) · [emp1-e1](../../../empirical/synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md) 等 7 目录） | E6 | **B** | `keep` | E2a/b/c Mixed（mod 59 CS1 gap +0.4757）；**Dec 15 `d83f4fdbbc` 校正两处关键混淆** | 权重衰减与单向承载者坍塌真实可见，但 `d83f4fdbbc` 纠正了 3-XOR 轨迹误读（2 种子 1000 步曾过 0.85 后退回）并指出 E2c 混杂去监督与权重衰减惩罚。 |
| `exp-ml-superposition-dlf` | **Transformer 叠加态、RoPE 注意力与 PT2 残差直通**（`archive/v1-final:experiments/transformer-superposition-guard` 等 5 目录） | E6 | **B** | `archive_ref` | superposition 360 runs(H2 6/30 崩塌败)；DLF1 6/8(RoPE 拍频反弹败)；PT2 960 tanh 网(W2 0/60 打平无约束 ResNet 证伪) | 诚实记录神经网络微机制边界与失败，属可控合成模型。 |
| `exp-align-nasl-mpgo-mab1` | **NASL / MPGO / MAB1 与成核梯度对齐压力集群**（[multipolar-airgap-bootstrap](../../../empirical/synthetic/multipolar-airgap-bootstrap/RESULTS.md) 等 8 套） | post-v1 | **B** | `keep` | MAB1 **5/5 PASS**(80 种子 0.05→0.9944)；NASL-B5 7/11(P8-11 败)；MPGO 6/8；de-novo-veto 1056 项精确有理复核全符 | 清晰的相变与冷启动机制图谱（Dec 12 [ROADMAP](../../explorations/direction-review-20261216/ROADMAP-2026-12-12.zh.md#formation) 用精确分数复核 `de-novo-veto`），但仍是模拟生态。 |
| `exp-align-commons-early` | **E1–E2 早期公共池失速（CG1–CG3/EM1）、VD1–2 与 `history/`**（`archive/v1-final:experiments/commons-gated-renewal` 等 15 目录含 20 退休目录） | E2 | **B** | `archive_ref` | `TESTS.md` 20 条：VD1 全败、CG3c 连续失手后主动终结系列；`history/joint-formation` 揭示行为同账下关切权重不可辨 | 理论 T1–T5 实证源头，具方法论史料价值，已被更深实验取代。 |
| `exp-align-gv-ce-oo` | **E4 11 月下旬 Lean 配对合成实验室群（GV/CE/CFL/LFL/OO/SGC）**（`archive/v1-final:experiments/generative-viability-lab` 等 11 目录） | E4 | **C** | `archive_ref` | `TESTS.md` 13 条：GV 同日重冻 4 版且 3.91<4.0 瑕疵；CE/CFL/LFL/OO/SGC 均未先冻结记为 No prediction | E4 配套脚手架，不能充作独立实证支持。 |
| `exp-si-h1-h4-confound-case` | **红牌 · SI-H1-H4 尺度不可约算术赤字硬编码反例**（`archive/v1-final:experiments/scale-irreducibility-lab`） | E4 | **D** | `freeze_retire` | 40 种子 H1/H2/H4 均 0/40 存活；H3 40/40 但同步改了供给与成本 | **防 pre-v1.0 怀旧红牌**：`TESTS.md` 后续十进制核对 `sim.py` 证明第 2–3 层每步净耗 1.79 而补给上限 1.05（净亏 0.74/步），零噪声零抽水亦必在第 9–12 步耗尽！ |
| `exp-cog-affect-harmony-social` | **情感/认知吸引子（EA/HA）、注意力公地与审美合成群**（`archive/v1-final:experiments/affective-attractors-lab` 等 23 目录 / 1 live） | E6 | **C** | `archive_ref` | 23 目录（`polyphonic-ecosystem-and-walls-lab` 经抢救留 live）；EA1 9/10；HA1 No pred | 作者自定抽象状态机；从振幅/标签推论美学的过强主张已于 Dec 16 `1a7ad589e8` 收回。 |
| `exp-wen-seed-adversarial` | **SEED-ADV1 / SEED-ADV2 《文》种子引擎盲对抗渗透**（[v1](../../../empirical/synthetic/seed-engine-adversarial/RESULTS.md) · [v2](../../../empirical/synthetic/seed-engine-adversarial-v2/RESULTS.md)） | post-v1 | **A** | `keep` | v1 40 盲例 **2/6 PASS 4/6 DEFEATED**；v2 **4/6 PASS 2/6 DEFEATED**，0 例「定」泄漏、0 崩溃、0 漂移 | 直接暴露并修复真实 WASM 求解器环路漏洞（`666decea0f`），高价值安全对抗测试。 |

### 轨道 7 · Dec 13–15 合成微基准失控螺旋与诚实叫停复盘（4 家族，全员红牌 `D`）

| ID | 家族 | 时期 | 评级 | 处置 | 规模与提交密度 | 失控解剖与叫停锚点 |
|---|---|---:|:---:|:---:|---|---|
| `exp-astra-pc1-pc3-shared-relearning` | **PC1–PC3 / PC3-R 付费交接与合学垫款清账**（[shared-relearning](../../../empirical/synthetic/shared-relearning/README.zh.md) · [paid-concepts](../../../empirical/synthetic/paid-concepts/README.zh.md)） | astra | **D** | `freeze_retire` | 28 提交（Dec 13）；`TESTS.md` 5 条（PC2 0/32 Failed；其余 4 Mixed） | 因费用现成可算滑入付费交易清账游戏，引发 Ren Dec 14 干预（[ROADMAP#course-2026-12-14](../../explorations/direction-review-20261216/ROADMAP-2026-12-12.zh.md#course-2026-12-14)）。 |
| `exp-astra-inquiry-inheritance-spiral` | **Inquiry-Inheritance 选题/邮费/工作途中小试迭代螺旋**（[during/README.zh.md](../../../empirical/synthetic/inquiry-inheritance/before-reserving/asking/during/README.zh.md)） | astra | **D** | `freeze_retire` | **90 提交**（Dec 13 29 次 + Dec 15 61 次）；`TESTS.md` 16 条（1 Failed, 8 Mixed, 7 Passed） | 51%/49% 随便微偏初信即逐例复现与「主动试一格」完全相同的 **107/126** 双过！`ba6bdaf962`（Dec 15 23:40）正式叫停：「又一版更会预测的办法，单凭成绩无法补上这些证据」。 |
| `exp-astra-learning-opportunities` | **Learning-Opportunities 合成学习重问微基准族**（[learning-opportunities](../../../empirical/synthetic/learning-opportunities/README.zh.md)） | astra | **D** | `freeze_retire` | **45 提交**（全在 Dec 15 一日）；`TESTS.md` 12 条（2 Failed, 9 Mixed, 1 Passed） | 7 个子目录密集堆叠小表变体；廉价轮换 1,856 击败活策略 1,606，还曾出现损失统计错漏（14,295 vs 15,334）。 |
| `exp-astra-participation-loop` | **Participation 11 轮串联预测环与「负分=伤害」撤回**（[IF-I-HAD-NEVER-BEEN-HERE](../../explorations/direction-review-20261216/participation/IF-I-HAD-NEVER-BEEN-HERE-2026-12-16.zh.md)） | astra | **D** | `freeze_retire` | `TESTS.md` 13 条（1 Failed, 7 Mixed, 5 Passed）；串联 11 轮预测；`d9daafab0e` & `36e7c10268` 终结 | 将第 370 号的负数值评分渲染为「两例伤害」，复核同一批题发现按它作选择反而**多猜中 149 道**！HEAD `36e7c10268` 正式撤回并结束整组预测实验。 |

---

## 三、核心工程子系统、抢救口袋与运维债务台账（18 项）

### 3.1 `wen/` 全栈解剖（28 个成员 crate · 343 `.rs` · 265,936 LOC · Dec 10–13 共 171 次提交）

> **精确口径修正（对照 Phase 2 核验 `#24`）：** `wen/` 工作空间共含 **28 个成员 crate**（`wen/crates/` 下 **26 个** + `wen/cgg/` 下 **2 个**：`daoli-cgg` 50,518 LOC 与 `daoli-cgg-wasm` 148 LOC；加顶层 `wen/Cargo.toml` 共 29 份 `Cargo.toml`）。其中切仓前遗产 14 个 crate 占 **121,109 LOC**（45.5%），切仓后 Dec 10–11 新增 14 个 crate 占 **144,827 LOC**（54.5%）。
> **提交节奏断崖：** Dec 10 **46** 次 → Dec 11 **115** 次 → Dec 12 **9** 次 → Dec 13 **1** 次（`ed82f39f24`）→ **Dec 14–16 零提交**。

| ID | 子系统与包含 Crate | 评级 | 处置 | 核验数字与关键事实 | 判词与下一步约束 |
|---|---|---:|:---:|---|---|
| `sub-wen-native-4layer` | **原生四层双钥匙核栈**：`daoli-wen-{ti,li,skin,referee}`（22,061 LOC） | **A** | `keep` | [native_port_ledger.json](../../../wen/spec/native_port_ledger.json)：**31 单元 / 1,097 条目 / 541 律 / 539 纯理**过双检查器 + Lean 编译（8.09 MB `NativeCorpus.lean`）；`archive/kernel0-m0-baseline`（`e0313bd8fb`） | 全仓最具工程含金量的 Dec 11 产出；差分测试抓出 `kernel-v2` 非一致归纳参数空类型漏洞并完成加固。无括号文言第一层可全库唯一读法往返，第二层地道句式停在 S0。 |
| `sub-wen-lean-bridges` | **`wen/` ↔ `formal/Dao` 零公理桥**（[wen/bridges/README.md](../../../wen/bridges/README.md) · [RepairFromWen.lean](../../../wen/proofs/RepairFromWen.lean)） | **A** | `keep` | [bridges_ledger.json](../../../wen/spec/bridges_ledger.json)：**26 份零公理机器核验桥**（9 份 b 级逐项等价 + 17 份 c 级特例/弱化），覆盖稳定清单 **20/23** + 中心 5 条；16+ 负控制变异全拒 | 真正承重的双系统语义桥，且 `RepairFromWen.lean` 已将导出「精摘判」接入 `Dao.Core.LocalRegeneration` 删点权限判定；仅剩 3 条稳定清单原生对应未补桥。 |
| `sub-wen-honesty-ledgers` | **保真台账、执行丢弃台账与迁徙测量器**：`daoli-wen-port`（4,063 LOC） | **A** | `keep` | [statement_fidelity_ledger.json](../../../wen/spec/statement_fidelity_ledger.json)：256 定理仅 **84 条核对原句**，**172 条未形式化**（148 骨架 + 24 模板，15 文件失败）；[exec_noop_ledger.json](../../../wen/spec/exec_noop_ledger.json)：**458/4,013 子句（11.41%）静默丢弃**、563 回退读 0（`wen4-kernel` 高达 **37.37%**） | **反自欺基础设施典范**：`0b706f02bb` 剥夺 172 条未形式化项的纯徽章与引用权；同时直接证伪 Dec 10 自举宣称的完整性。遗憾的是 Dec 13 后无人继续消债。 |
| `sub-wen-core-compression-tree` | **零前导 `daoli-wen-core`（6,442 LOC）与压缩树主干**（`wen/wen-core/`） | **B** | `keep` | `#![no_std]` 无内置前导、中英双射皮肤、MDL 杠杆计账；5 份 `.wenc`（1.55 MB）；24/24 压缩树节点；18 条映射指向 Lean `private` 目标 | 实心真源，但与 `wen/wen-native` 并存双份表示，原 M3 真源翻转因 Dec 11 冻结未推进。 |
| `sub-wen-dong-conversation` | **`daoli-wen-dong` 首次对话原型**（10,590 LOC） | **B** | `harvest` | 覆盖 541 律 / 2,703 前提；M1 `read_ask` 金样（`48513f1f26`）+ Dec 12 5 个 `examples/*_ask.rs` | 跑通「给情境→辨律→追问→抽象回纯律」，但仅产出 `定`/`未`，未实现 [ONE-WEN.zh.md](../../../docs/design/wen-unification/ONE-WEN.zh.md) §6 的 `缺`/纤维分裂搜索与外部世界对接。 |
| `sub-wen4-bracketless-stack` | **无括号 Wen 4.0 核/展开/执行栈**：`daoli-kernel-v2{,-wasm}` + `daoli-wen4-{goal,elab,exec}`（68,702 LOC） | **B** | `harvest` | 68 个纯 `.wen4` 模块；26 道门；`48bb817b05` 将倒计时升格绑定到循环迹（82→84 真句） | 加固后的 `daoli-kernel-v2` 可留作第二裁判，但 `wen4-elab`（172 未形式化、254 字符串前提头）与 `wen4-exec`（37.37% 核子句静默丢弃）债重，不可宣称完备自举。 |
| `sub-wen-seed-engine` | **全息活引擎 `daoli-seed{,-wasm}`（32,969 LOC）与离线工作台** | **B** | `harvest` | 888 KB 零浮点 WASM；[SeedMachineSoundness.lean](../../../wen/proofs/SeedMachineSoundness.lean)（3,048L）；91 算子康熙只读镜；17 预设工作台 | 工程体验与零浮点精确求解很强，但语法树与 `wen-native` 割裂且自 Dec 12 停滞。 |
| `sub-wen-legacy-v3-cgg` | **历史 Wen 3.0（12 crate, 70,443 LOC）与 CGG（2 crate, 50,666 LOC）** | **C** | `freeze_retire` | 占 `wen/` Rust 代码 45.5%；含 `wen/history/wen3-archive/`、`refs/salvage/prc9-*`、`refs/salvage/wen3-pre-retirement-20261210` | 历史遗产，CGG 核心设想已被 `CGG4` 5/5 证伪；保持冻结守门，严禁继续扩张。 |
| `sub-wen-kernel0-parked-m2` | **KERNEL-0 规划与 Dec 11 停泊的 M2 净室分支**（`branch:fork/k0-dual` 等 8 分支） | **B** | `archive_ref` | `fork/{contract-r3,k0-base,k0-keyb,k0-migrate,k0-lean,k0-dual,plan-26,plan-dynamics}` + 2 条 salvage；610/597 向量、1,095/1,097 迁移、3,087 常量 4.9 MB 单模块 Lean 导出 | 按 [SITUATION-2026-12-11.zh.md#L172](../../explorations/direction-review-20261216/SITUATION-2026-12-11.zh.md#L172) 正确暂停：M2 只强化已有可靠性而不解决「字是否对中外部系统」与 `合`/`展`，合入前须先通过外部意义检验。 |

### 3.2 `mirror/`、实证基建、抢救口袋与并发工作树生态

| ID | 资产 | 评级 | 处置 | 核验数字与关键事实 | 判词与下一步约束 |
|---|---|---:|:---:|---|---|
| `sub-mirror-core-runtime` | **敞镜（Open Mirror）零依赖本地 CLI / WebUI / MCP 护栏**（[mirror/README.md](../../../mirror/README.md)） | **A** | `keep` | 21 `.py`（含 7 测试），**18,624 LOC** 纯 Python 3.11+ 标准库（`PATH=""` 安全），6 个 MCP 工具，支持 `--wasm` 交叉校验；源自 `archive/v1-final:tools/non_sovereign_mirror/` | 全仓唯一开箱即用的本地人机对齐工具，硬编码双防火墙；Dec 11–16 被彻底冷落，极值得重新接回核心路线。 |
| `sub-mirror-sketch-wen4-bridge` | **组合足迹桥与 Wen 4.0 见证桥**：[sketch_bridge.py](../../../mirror/legacy/sketch_bridge.py) · [wen4_bridge.py](../../../mirror/wen/wen4_bridge/__init__.py) | **B** | `harvest` | Dec 10 单日 6 提交（+3,278/-49 行）；Dec 11–12 仅 4 行维护；**Dec 13–16 零提交** | 抗伪装达 24/24，但 `EX8-BRIDGE-v7` 暴露的 7/60 Arm0 良性误报（含 1 硬误报）、15/60 跨机制误报与 `/` 词边界缺陷至今未修，且与 Dec 12–16 对齐反思完全脱节。 |
| `sub-empirical-tests-audit` | **双语总账与切仓健康审计**：[TESTS.md](../../../empirical/TESTS.md) · [EMPIRICAL-HEALTH-AUDIT.md](../../../empirical/EMPIRICAL-HEALTH-AUDIT.md) | **B** | `keep` | 242 条手工双语登记；Dec 10 健康审计 **19 OK / 12 FAIL**（31 预存套件 + `SEED-ADV1` = 20/12），Dec 10 后未再重审 | 失败置顶纪律优秀，但手工计数易漂移、12 套离线红灯积压，且 Dec 13–15 涌入的 46 条合成玩具淹没了真实实验能见度。 |
| `sub-archived-daoli-python-bus` | **归档 v0 Python 运行时与生成器**：`archive/v1-final:daoli/` & `tools/daoli.py` | **C** | `archive_ref` | 48 个 `daoli/*.py` + `tools/daoli.py` + `tools/research/research.py`；切仓移除致 8/31 实证套件断链 | 切仓精简根目录之合理代价，但未为保留套件补隔离标签或轻量兼容层。 |
| `sub-salvage-37papers-remediated` | **独有抢救口袋 `refs/salvage/37papers-remediated-20261210`** | **A** | `harvest` | `add3cf5703`：相对 `archive/v1-final` 改动 **2,027 文件**，含 37 篇论文完整校订波次、Palomar `ReadsShare` 修复与 Paper 38 原件 | 仅部分（6 篇对齐论文 + `ReadsShare`）经 `98ad20bdf3` 入主干；未来回看其余归档论文务必以此 ref 为准。 |
| `sub-salvage-20261210-pre-v1` | **切仓前分叉抢救簇 `refs/salvage/20261210-pre-v1-{0300..1015}`** | **B** | `harvest` | 5 个快照；`0505`（`767a0eb488`）相对归档差异 2,389 文件，含 `free-energy` 防篡改校验、`WENFIB-CORE.zh.md` 等独有资产 | `1685cc84c7` 已抢救 1 论文 + 8 设计稿 + 2 实验室；余下独有校验脚本仅存于此冷库。 |
| `sub-salvage-pool-1353` | **全仓 `refs/salvage/*` 保护池** | **C** | `archive_ref` | **1,353 条** `refs/salvage/*` 引用 | 忠实守住「零不可逆丢失」，但无索引噪声大；保持只读不删、靠本图谱定向检索。 |
| `sub-worktrees-131-sprawl` | **红牌 · 131 个并发遗留 Git Worktrees** | **D** | `freeze_retire` | **131 个** worktree：85 `.claude/worktrees` + 38 `.codex/worktrees` + 5 `.gemini` + 2 `.cache/cx/worktrees` + 1 `main` | 过度并行化的物理债务与宿主机负载根源；按 [AGENTS.md](../../../AGENTS.md#collaboration) 严禁擅删，须列清单经 Ren 逐项确认后抢救清理。 |
| `sub-branch-codex-organizing-action` | **未合入孤立分支 `codex/organizing-action`** | **B** | `archive_ref` | 领先 `main` 7 提交（`c95dc6406b`），**141 文件 / +14,726 行**，全位于 `docs/design/direction-review/organizing-action/` | 幸未直接合入 `main` 而再增影子膨胀；应只读分诊、仅摘取有效反例，不整枝并入。 |

---

## 四、给后续会话的四条硬操作建议

1. **实证总账立即按基质分层：** 将 [TESTS.md](../../../empirical/TESTS.md) 的真实外部接触（GPU/LLM、生物/人类、硬件/OS、真工具代理、盲测敞镜）与 Dec 13–15 合成微基准明确分栏，禁止把新合成小游戏继续混入主实证记分板。
2. **冻结轨道 7 合成螺旋，重启真实世界与敞镜闭环：** 严格冻结 `inquiry-inheritance`、`learning-opportunities`、`shared-relearning`、`participation/` 的微基准迭代；把算力与工程精力优先放回真正跑在外部对象上的 **敞镜 `EX8-BRIDGE-v7` 误报修复** 与 **真实 LLM/代理对齐试炼**。
3. **《文》先清现实债，再决定 M2 去留：** 在考虑合入停泊的 `fork/k0-*` 之前，先用一个小而能输的外部系统检验（把 `daoli-wen-dong` + `wen/bridges` + `mirror/wen4_bridge.py` 真正接通一次），并给出消减 **172 条未形式化定理**与 **458 条静默丢弃执行子句**的明确边界。
4. **分批清理 131 个并发工作树：** 按 `AGENTS.md` 纪律先对 130 个侧工作树做只读差异盘点，抢救唯一改动至 `refs/salvage/` 后报 Ren 逐项确认释放磁盘与构建干扰。
