# 見道 · 全史考古图谱与一页全景制高点（2021-05 → 2026-12-16）

> **有意冻结（2026-12-25 注，2026-12-27 更新计数）**：这份静态图谱按设计**冻结于 `36e7c10268`（`2026-12-16`）**，此后不再随现役仓库补录分期、模块或实验。现在 [`data/atlas.json`](data/atlas.json) 共 **`261`** 张卡（含红牌 `DE-01..DE-47`，共 `74` 张 D 级；`DE-34..DE-47` 与 `RET-*` 为冻结后追加的登记，下文正文的 `243` 张、`DE-01..DE-33` 与 `60` 张 D 级是追加前的口径，以 `atlas.json` 的 `summary` 为准）。**2026-12-16 之后的现役状态**不在这里，而由能自动校验的现役索引承担：[`formal/INDEX.md`](../../formal/INDEX.md)（Lean 模块，与磁盘逐一对照）、[`wen/atlas/`](../../wen/atlas/README.md)（《文》字义与律）、[`empirical/TESTS.md`](../../empirical/TESTS.md)（实证总簿）、[`docs/LOOP.md`](../../docs/LOOP.md)（对齐诚实核对账本）；现役红线规则唯一权威源为 `docs/RED-LINES.zh.md`（`RL-01..RL-10`）。

> **历史快照状态横幅（Frozen Baseline Notice）**：本考古图谱严格冻结于 **`36e7c10268`**（`2026-12-16 01:41 +07:00`）审计瞬间，下文第 1/5/6 节中以现在时描述的欠账（`CoAlignment` 刹车未修、`EX9` `* 2` 重复、`wen4-kernel`/`compiler` 3/3 失败）均指 **R1–R4 闭环之前**的快照现场。查看 **R1–R4 闭环之后**的实时现役状态与剩余敞口，请直接阅读 [**`docs/LOOP.md`（对齐闭环总账）**](../../docs/LOOP.md) 与 [**`docs/README.md`（全景八行地图）**](../../docs/README.md)。
>
> **快照与状态刷新（13dacad3d7）**：`atlas.json` 的 `snapshot_commit` 仍为 **`36e7c10268`**（审计口径不变），另设 `status_as_of = 13dacad3d7` 标明红牌**状态覆盖层**的刷新点：`DE-01..DE-33` 每张卡现有 `status`（`standing` / `narrowed` / `resolved`）；仅 `DE-06`（R1，`resolved`，收窄而非翻案）与 `DE-28`（R3，`narrowed`，`458→434`）经逐卡复核改判，其余 31 张未逐卡复核、保持 `standing`（红线仍立，不是“已证无进展”）。同时新增 5 张整合卡（`《大同未来》`、`《中华变化论》`、`theories/` 十五主题、`MEOS1`、`wen4-syntax-metaphor-ops`），故现为 **243** 张卡；下文第三、四节的分期/板块矩阵仍以 `36e7c10268` 口径叙述，凡与 `data/atlas.json` 的 `summary` 不一致处以后者为准。
>
> **统一快照基线**：`36e7c10268`（2026-12-16 01:41 +07:00；覆盖 2021-05 仓前笔记 → `archive/v1-final` `51a1415c67` → `v1.0` `018eed87c6` → 2026-12-16，共计 **`7,405`** 次一父提交 / **`15,065`** 次全图提交）。
> **并发现场尾注**：审计进行中，另一条活跃桌面会话于 2026-12-16 02:04:55 推送了 `a8d13fe604`，在 `1a7ad589e8` 撤回音乐美学过度推论仅 58 分钟后又向 `docs/design/direction-review/music/` 新增 3 份 `.lean`（实时 `main` 为 `3,532` 份 `.lean`）。本图谱全部静态统计严格锁定于一致基准 `36e7c10268`。
> **快捷入口**：[**打开离线交互图谱 (`index.html`)**](index.html) · [**阅读五重历史透镜总论**](FIVE-LENSES.zh.md) · [**查看红牌禁区与治理化石**](ledgers/dead-ends-and-retractions.zh.md) · [**查看跨模型独立审阅**](ledgers/cross-model-review.zh.md) · [**返回历史组件总入口 (`history/README.md`)**](../README.md)

---

## 一、一页全景总判：我们究竟站在哪里？

对过去五年（特别是 2026 年 9 月至 12 月 16 日）全部 Git 历史、归档代码、现役主干、实证台账、抢救分支、131 个工作树以及三大家族跨模型独立审阅（Gemini 4 Neon XHigh、GPT Astra 6.3 热分叉与冷启动、Claude Opus 5.5 高档冷启动）完成交叉核验后，全项目可以浓缩为四句不带滤镜的判断：

1. **我们手里确实握着一批经得起对抗核验的硬底牌**：
   - 两道经受住多次现实冷水与源码检验的永久认识论防火墙——**模世之界 `验 ⊭`**（[FiniteLog.lean](../../formal/Dao/Core/Kernel/FiniteLog.lean) `exactRange`）与**律义之界 `独 ⊭`**（[Boundaries.lean](../../formal/Dao/Core/Kernel/Boundaries.lean) + [THEWAY.md](../../THEWAY.md)）；
   - 一批极其诚实、失败置顶的真实外部实证——5 大家族 36 检查点真实开权 GPU 对齐壁垒（`EX1–EX9`、`Track 1/2`、`LA4`、`TR2`，旗舰 [real-llm-alignment-walls/paper-en.md](../../docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)）、真实生物与人类数据证伪（`UE31b` 甲虫、`MQ3` 113 鱼群、`EMP1-E3` 人类神经 `0/5`、[human/drum-lines](../../empirical/human/drum-lines/README.zh.md) `p=0.2308`）以及真实代理与七代敞镜盲测（`AD1–AD4`、`RTP2-v3`、`EX8-BRIDGE-v7`、`CGG4`）；
   - 一条干净的零公理主干 `formal/Dao/`（83 模块、`55,662` LOC、`2,212` 定理、`0 sorry`/`0 axiom`）、原生四层双核 `wen/` 栈（28 crates、26 座零公理 Lean 桥与两份 A 级诚实账本）、零依赖离线工具 [mirror/](../../mirror/README.md)，以及沉睡在 `archive/v1-final` 中货真价实的 Mathlib 统计学习、量子算子、洛伦兹变分与机制设计高峰。
2. **必须用「双轴标尺」看全史（Claude Opus 5.5 关键校准）**：
   - **轴一（独立数学/工程库质量轴）**与**轴二（[AGENTS.md](../../AGENTS.md) 原问推进轴：是否改变了我们对 Alignment/生生原问的判断或某人的选择）**并不重合。沿轴一，`archive/v1-final` 中的 `UmegakiDPI`、`StatisticalLearningBounds`、`PalatiniVariation`、`DaoliUCIC` 以及切仓后偏航的 [Observers.lean](../explorations/direction-review-20261216/propagation/geometry/Observers.lean) 都是硬核数学；沿轴二，排名最前的恰是诚实证伪（`EX`、`UE31b`、`MQ3`、`EMP1-E3`、`AD1`、`CGG4`）、[BrakeReview.lean](../explorations/direction-review-20261216/rework/BrakeReview.lean)、两份 `wen/` 诚实账本以及 12 月 15–16 日的四连撤回。分清这两根轴，才能同时摆脱**对旧档的错误怀旧**与**对近期工作的过度苛责**。
3. **跨三大子系统的头号系统性病灶是「发现局限，却不回灌主产物」**：
   - 冷启动 Astra 6.3 与 Opus 5.5 共同揭出同一条断层线——三个彼此独立的子系统均已查明具体硬伤，却全部停在原地：
     - **`formal/`**：[BrakeReview.lean](../explorations/direction-review-20261216/rework/BrakeReview.lean) 早已证明 [CoAlignment.lean](../../formal/Dao/Alignment/Theory/CoAlignment.lean)（L23/389/400/412/581）的「可表决撤销宪政刹车」在正门槛下永不可达，但 `formal/` 自 12 月 14 日 `f031a1b641` 起冻结至今未修；
     - **`empirical/llm/`**：冷启动 Astra 6.3 首次抓出 [_followup_common.py](../../empirical/llm/real-llm-gpu-followup/_followup_common.py) L21–23 仍指旧 `experiments/` 路径、[ex9_cross_family_scaling.py](../../empirical/llm/real-llm-gpu-followup/ex9_cross_family_scaling.py) L146/151 缺失键回退默认值且 **L184 将 6 条新观测乘以 `* 2`** 灌进 12 步审计账本（底层 36/36 原始测量完好，聚合脚本有 bug）；
     - **`wen/`**：Opus 5.5 拆穿 [statement_fidelity_ledger.json](../../wen/spec/statement_fidelity_ledger.json) 细节——84 条真核原句中有 81 条活在测试语料与 `lib`，而 **`wen4-kernel`（3/3）与 `wen4-compiler`（3/3）全败**，且 [exec_noop_ledger.json](../../wen/spec/exec_noop_ledger.json) 显示 `wen4-kernel` 静默丢弃 `37.37%`（284/760）执行子句，Dec 11 后无人清债。
   - 与此同时，12 月 14 日晚未配停机规则的反「过家家」总纲重写，叠加零摩擦影子沙盒与 6 路孤立并发（52 个 `gpt-6.3-astra` 会话、约 `7.75B` tokens、仅 3 次跨会话消息），在 30 小时内将 `docs/design/direction-review/` 催生至 **`3,275` 份影子 `.lean`**（占全仓 `.lean` 92.8%，仅 2.5% 导入 `Dao.*`）。
4. **对 12 月 10 日 `v1.0` 切仓的终审判决**：
   - **工程大胜（49,176 → 986 文件，-98.0%；3.95 GB → 33.3 MB，-99.16%）+ 检索失忆（1,050 处回溯税、前提推导链与归档峰顶退出工作记忆、Codex `memory_summary.md` 冻结于 12 月 11 日）**。三大家族模型一致反对整仓回滚；正确解法正是**保留 7 入口极简骨架，并用本图谱补齐永久的「原问 ↔ 归档/现役/红牌」双向索引**。

---

## 二、三层变焦导航地图（全套 23 份档案一键直达）

| 阅读层 | 文件（点击直接打开） | 角色与何时查阅 |
|---|---|---|
| **Layer 1 · 制高点与交互视图** | [README.zh.md](README.zh.md)（本页） | 一页全景总判、全局记分板、双轴战略落位、三张闭环回执与会话查阅规约 |
| | [FIVE-LENSES.zh.md](FIVE-LENSES.zh.md) | 沿着 Ren 的五重问题（真知/最远/连接/智慧/动态）纵贯五年全史 + 反怀旧/反苛刻校准 |
| | [index.html](index.html) | **零依赖离线交互图谱**（可直接 `file://` 打开）：总览仪表盘、十期时间线、五透镜标签、243 条资产多面筛选、红牌 `status`/`revision_note` 徽标与一键复制 `git show` 锚点；导航含 `history/branches/` 与 `SALVAGE-INDEX.json` |
| **Layer 2 · 分期编年档案** | [epochs/01-genesis-and-foundations.zh.md](epochs/01-genesis-and-foundations.zh.md) | `Pre-Repo`（2021-05 → 2026-08）+ `E1`–`E3`（2026-09-06 → 11-11）：纯核、`R24`、一根之界、`LA2`/`UE31b`（`验 ⊭`）与 11-09 伦理转向（`独 ⊭`） |
| | [epochs/02-unification-sprint-cutover.zh.md](epochs/02-unification-sprint-cutover.zh.md) | `E4`–`E6`（11-12 → 12-10 02:17）+ `v1.0 Cutover`：`L0`、`v4.30`、`-checks/` 清淤、12-01 暂停、`HC-TRAIN-1..234`、四柱、`FRZ1` 与切仓逐字节解剖 |
| | [epochs/03-post-v1-and-astra-era.zh.md](epochs/03-post-v1-and-astra-era.zh.md) | `Post-v1 Early`（12-10–11）+ `Astra Era`（12-12–16）：`wen4`/双核/26 桥、20h 静默、`gpt-6.3-astra` 7.75B 遥测、35 子目录影子林与停机撤回 |
| **Layer 3 · 分域核验台账** | [ledgers/papers-49.zh.md](ledgers/papers-49.zh.md) | 全史 **49 篇论文**（37 归档 `P01–P37` + 抢救第 38 篇 + 12 现役 `A01–A12`，覆盖 44 部独立作品）血缘与逐篇评级 |
| | [ledgers/lean-pre-v1.zh.md](ledgers/lean-pre-v1.zh.md) | `archive/v1-final` 全量 **4,664 份 `.lean` / 2.20M LOC / 139 外围包** 100% 无遗漏分区估值、6 座承重桥解剖与按需唤醒命令 |
| | [ledgers/lean-post-v1.zh.md](ledgers/lean-post-v1.zh.md) | `formal/Dao/` 全量 83 模块 + `direction-review/` 全量 35 子目录 & 根（3,275 `.lean`）四物种分级 + `formal-spine-review` + `empirical/synthetic` |
| | [ledgers/experiments-and-subsystems.zh.md](ledgers/experiments-and-subsystems.zh.md) | 224 归档实验 + 47 现役套件 + 242 `TESTS.md`（40 家族）+ `wen/` 28 crates + `mirror/` + `refs/salvage/*` + 131 工作树全账 |
| | [ledgers/dead-ends-and-retractions.zh.md](ledgers/dead-ends-and-retractions.zh.md) | **“禁止重踩”红牌登记簿**（六大类 33 条 D 级死胡同 `DE-01..DE-33`）+ `AGENTS.md` 23 次提交治理演进化石与 5 条开工红线 |
| | [ledgers/cross-model-review.zh.md](ledgers/cross-model-review.zh.md) | **三大家族跨模型审阅总账**：4 场热分叉 Astra 6.3 + 冷启动 Astra 6.3 + 独立 Claude Opus 5.5 对 6 大争议裁决与实盘抓虫回执 |
| **Layer 4 · 结构化数据与构建** | [data/schema.md](data/schema.md) · [build_atlas.py](build_atlas.py) | 统一 A/B/C/D 标尺、五重透镜、JSON 契约、`cutover_verify.py` 链接卫生规则与零依赖构建/校验脚本 |
| | [data/epochs.json](data/epochs.json) · [data/papers.json](data/papers.json) · [data/lean_pre_v1.json](data/lean_pre_v1.json) · [data/lean_post_v1.json](data/lean_post_v1.json) · [data/experiments.json](data/experiments.json) · [data/subsystems.json](data/subsystems.json) · [data/dead_ends.json](data/dead_ends.json) | 7 份分域原始结构化源数据（10 分期 + 243 资产条目，0 冲突、0 校验错误） |
| | [data/lean.json](data/lean.json) · [data/atlas.json](data/atlas.json) | 由 `build_atlas.py` 自动合并生成的全量 Lean 数据（98 项）与全景总数据（243 项 + 精确交叉统计矩阵） |

---

## 三、全史十期演化与转折一览（2021-05 → 2026-12-16）

*(精确提交数锚定于 `36e7c10268` `+07:00`；右侧 `A/B/C/D` 为 `data/atlas.json` 对应分期的已登记条目分布)*

| # | 分期 | 日期（+07:00） | 提交（首父 / 全图） | 主导模型与工作流 | 核心转折与关键遗产 | 图谱条目 (`A/B/C/D`) |
|---:|---|---|---:|---|---|---|
| 1 | `Pre-Repo` | 2021-05 → 2026-08 | 仓前语料 | Ren 笔记 → `claude.ai` → Claude Code | 2022 23 行种子 → `Meta-Attractor` → 退 `The Fork` 立 `bonfire`/`间`/`开` → Lean 4 入场 | *(见编年 01)* |
| 2 | `E1` | 2026-09-06 → 10-08 | 225 / 409 | Claude Code (`origin/claude/*`) | 单仓合流；三轮审阅由 `No Viable Winner` 改题 `No Viable Race`；立统一生成性纲领 | `0 / 0 / 4 / 1` (5) |
| 3 | `E2` | 2026-10-09 → 10-23 | 2,017 / 2,669 | Claude → 10-13 Codex 接管 + Opus/Astra | 逐出 `propext` 零公理 `Becoming`；`R24` 承认无研究级纯数学新定理 + Rule 9；测出 `50/117` 一根之界 | `2 / 3 / 1 / 0` (6) |
| 4 | `E3` | 2026-10-24 → 11-11 | 1,236 / **4,022** | Claude + Astra (32) + Opus (17) 只读审阅 | `review-packet-1..6`；`LA2` & `UE31b` 甲虫冷水 → **`验 ⊭`**；11-09 伦理转向撤回 `C` → **`独 ⊭`** | `3 / 1 / 1 / 3` (8) |
| 5 | `E4` | 2026-11-12 → 11-28 | 916 / 1,246 | Codex/Astra (47) + Opus (11) | `L0` `OpenComposition`、Lean `v4.30` 六层统一、`FOUNDATION-FREEZE-v1`、[THEWAY.md](../../THEWAY.md) 独立落地 | `1 / 3 / 1 / 1` (6) |
| 6 | `E5` | 2026-11-29 → 12-01 | 629 / 1,927 | Claude + Codex/Astra + Neon 初评 | `-checks/` 清淤（161k→39k 文件，定理名仅 -1.8%）；证明项审计；`v1-pause` 与 <24h 重启 | `3 / 0 / 0 / 1` (4) |
| 7 | `E6` | 2026-12-02 → 12-10 02:17 | 1,827 / 3,810 | Antigravity 蜂群 (`HC-TRAIN-1..234`) | **双峰并立**：四柱塌缩、`UF1/UF2`、深水 Mathlib/物理、5 家族 GPU `EX1–EX9`、`FRZ1` **与** 7 天 37 论文/合成膨胀 | `29 / 33 / 14 / 16` (**92**) |
| 8 | `Cutover` | 2026-12-10 02:17 → 02:45 | 1 / 1 | Antigravity + `cutover_verify.py` | 49,176 → 986 文件（-98.0%）、3.95 GB → 33.3 MB；工程极简胜出，却引发 1,050 处回溯税与制度失忆 | `4 / 8 / 2 / 2` (16) |
| 9 | `Post-v1 Early` | 2026-12-10 02:49 → 12-11 21:56 | 117 / 245 | Antigravity / 8 Opus + `gpt-6.2-astra` | **切仓后含金量最高 48h**：`wen` 原生双核 + 26 桥 + 双诚实账本、`SPINE-REVIEW`、`Track 1/2` → 20h 静默 | `20 / 18 / 1 / 5` (**44**) |
| 10 | `Astra Era` | 2026-12-12 → 12-16 01:41 | 437 / 736 | `gpt-6.3-astra` (52 桌面 / 7.75B tok) + `agy` Neon | 12–14 日补齐 `Dao/Core` 5 珍珠与 `BrakeReview` → 12-14 `formal/` 冻结 → 12-15 `+2,554` 影子 `.lean` → 12-16 停机与撤回 | `5 / 7 / 19 / 31` (**62**) |
| **总计** | **全史十期** | **2021-05 → 2026-12-16** | **7,405 / 15,065** | — | — | **`67 / 73 / 43 / 60` (`243`)** |

---

## 四、全域四级估值记分板（完全对齐 `data/atlas.json`）

下表精确汇总 `data/atlas.json` 全部 **243** 条核验资产条目（由 **210 条分域资产台账条目**（含 13dacad3d7 新增 5 张整合卡）+ **33 条跨时期红牌禁区总账 `DE-01..DE-33`** 构成；210 条分域资产自身分布为 `A: 67 / B: 73 / C: 43 / D: 27`）：

### 4.1 按数据板块分布

| 数据板块 | 条目数 | `A` 真珍珠 | `B` 有核有灶 | `C` 脚手架 | `D` 红牌禁区 | `keep` | `harvest` | `archive_ref` | `freeze_retire` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **49 篇论文** (`papers.json`) | 49 | 17 | 21 | 9 | 2 | 12 | 18 | 17 | 2 |
| **切仓前 Lean** (`lean_pre_v1.json`) | 36 | 15 | 12 | 5 | 4 | 4 | 17 | 11 | 4 |
| **切仓后 Lean** (`lean_post_v1.json`) | 62 | 13 | 13 | 21 | 15 | 20 | 6 | 21 | 15 |
| **实证实验族** (`experiments.json`) | 40 | 17 | 14 | 4 | 5 | 14 | 1 | 20 | 5 |
| **子系统与抢救** (`subsystems.json`) | 23 | 5 | 13 | 4 | 1 | 6 | 6 | 9 | 2 |
| **跨时期红牌登记** (`dead_ends.json`) | 33 | 0 | 0 | 0 | 33 | 0 | 0 | 0 | 33 |
| **总计 (`atlas.json`)** | **243** | **67** | **73** | **43** | **60** | **56** | **48** | **78** | **61** |

### 4.2 按所在位置与五重透镜分布

- **所在位置（`location_bucket`）**：`HEAD` **133** 条（`A:33 / B:33 / C:23 / D:44`）· `archive/v1-final` **101** 条（`A:33 / B:33 / C:19 / D:16`）· `refs/salvage` **7** 条（`A:1 / B:5 / C:1 / D:0`）· `branch` **2** 条（`B:2`）。**注意这个惊人的对称**：`HEAD` 与 `archive/v1-final` 恰好各持 **33 条 A 级资产**，而 `HEAD` 反而聚集了 **44 条 D 级红牌**（主要来自 Dec 12–16 的影子目录与合成螺旋）！
- **五重透镜覆盖（多标签）**：`truth` 真知 **117** · `wisdom` 系统智慧 **75** · `connection` 真正连接 **58** · `dynamics` 搞清动态 **54** · `farthest` 走到最远 **45**。
- **跨模型复审校准注记**：冷启动 Astra 6.3 与 Claude Opus 5.5 均建议将 [formal/Dao/](../../formal/Dao/Core.lean) 整体暂压为 **B / `keep`**（主干模块本身多属干净 A 级，但 [CoAlignment.lean](../../formal/Dao/Alignment/Theory/CoAlignment.lean) 旗舰刹车缺陷未合入修补，修复并把 `BrakeReview` 纳入 [Axioms.lean](../../formal/Dao/Test/Axioms.lean) 后即恢复整脊 A 级）；同样，[ex9_cross_family_scaling.py](../../empirical/llm/real-llm-gpu-followup/ex9_cross_family_scaling.py) 原始 36/36 测量保持 **A**，聚合脚本需按 **B / `harvest`** 修复。

---

## 五、高地战略落位：双轴视角下的四分版图

### 5.1 双轴对照（防止再把「优雅数学」与「推进原问」混为一谈）

| 评估维度 | 轴一 · 独立数学 / 工程库质量 | 轴二 · `AGENTS.md` 原问推进（改变判断或选择） | 正确定位 |
|---|---|---|---|
| **归档深水 Mathlib / 物理**（`UmegakiDPI`、`CMI`、`PalatiniVariation`、`Boxworld`、`PowersTypeIII`、`DaoliUCIC`） | **A 级高峰**（源码核验非平凡证明） | **弱连接 / 偏离对齐第一目标** | 不冒充对齐证据；保留归档引用，或择机剥离为独立数学库 / Mathlib PR 候选 |
| **真实世界实证与诚实败绩**（`EX1–EX9`、`Track 1/2`、`UE31b`、`MQ3`、`EMP1-E3`、`AD1`、`CGG4`、`drum-lines`） | **A 级实证**（预注册冻结、失败置顶） | **最高杠杆推进原问**（直接迫使理论收窄、立起 `验 ⊭`） | 项目最不可替代的硬资产；全部置顶保留并优先修好 `EX9` 聚合脚本 |
| **`formal/Dao/` 主干（83 文件）+ `BrakeReview` / `ArchiveScope`** | **干净零公理标准迁移系统理论** | **中等偏高**（精确化边界，但刹车补丁未闭环） | 优先闭环 `BrakeReview → CoAlignment`，结束「查出漏洞不回灌」 |
| **`wen/`（28 crates）与 `mirror/`（纯 stdlib）** | **强工程内核 + 两份 A 级诚实账本** | **高潜力但停滞**（内核 3/3 账本失败、丢弃 37.37%、敞镜误报未修） | 冻结新 crate，修通内核/编译器账本与敞镜误报，做一个能输的外部接口闭环 |
| **`direction-review/` 影子森林（3,275 `.lean`）** | 极度分化（`Observers` 真物理 vs `joint-redirection` 玩具循环） | **净负（失控扩张吸干 7.75B tokens）** | **立即硬冻结**，仅定向摘取极少数清澈反例与文档实引定理 |

### 5.2 四分操作版图（握紧 / 定向摘取 / 清债 / 冻结）

1. **握紧留存（`keep` · `HEAD` 核心资产）**：
   - `formal/Dao/Core/` 零公理核心（`FiniteLog`、`Boundaries`、`Unit`/`JointKernel`/`MacroUnit`/`LandedCatch`、`Continuation`/`Guarantee`/`Handoff`/`LocalDependence`/`CommonReading`）与 [Axioms.lean](../../formal/Dao/Test/Axioms.lean) 719 项零公理守卫；
   - 5 篇现役 A 级论文：`A09`（[real-llm-alignment-walls](../../docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)）、`A01`（[alignment-limits](../../docs/papers/alignment-limits-and-co-alignment/paper-en.md)）、`A03`（[compression-spillover](../../docs/papers/compression-spillover-and-scope-genesis/paper-en.md)）、`A10`（[three-open-horizons](../../docs/papers/three-open-horizons-of-intelligence/paper-en.md)）、`A04`（[how-four-pillars](../../docs/papers/how-four-pillars-emerged-from-change/paper-en.md)）；
   - 真实外部实证套件（`EX1–EX9`、`Track 1/2`、`AD1–AD4`、`RTP2-v3`、`EX8-BRIDGE-v7`、`EMP1-E3`、`human/drum-lines`）与 [EMPIRICAL-HEALTH-AUDIT.md](../../empirical/EMPIRICAL-HEALTH-AUDIT.md)；
   - `wen/` 原生双核栈、26 座零公理桥（[wen/bridges/README.md](../../wen/bridges/README.md)）、两份 A 级诚实账本（[statement_fidelity_ledger.json](../../wen/spec/statement_fidelity_ledger.json) & [exec_noop_ledger.json](../../wen/spec/exec_noop_ledger.json)）与零依赖本地 [mirror/](../../mirror/README.md)。
2. **沉睡待摘（`harvest` · 仅按需单模块定向提取，严禁整包搬运）**：
   - 紧扣对齐第一目标的最高优归档珍珠：`AlignmentDeepFrontiers`（Myerson/BBM 防贿墙、Ely–Välimäki 无信念共治）、`ConstructiveSynthesis`（APS 自生成与民间定理）、`StatisticalLearningBounds`（CMI / HRS SGD / Attention-SVM / `VCRademacher` 桥）、`UnificationFrontiers/DynamicCutCore`（`UF2` 四柱动态切口）、`FreeEnergyReals`（L1↔L2 计数实数桥）、`RecursiveSelection.lean:285-369`、论文 `P15`（五大硬墙）/ `P06`（多层级编码）/ `P19`（亚 10µs WASM 护轨）/ `P25–P26`（全真话框架操控 + 并发注意力公地），以及独有抢救区 `refs/salvage/37papers-remediated-20261210`（含修复后的 `palomar/Challenge.lean`）。
   - 切仓后影子目录中极少数清澈可摘项：[BrakeReview.lean](../explorations/direction-review-20261216/rework/BrakeReview.lean) + [RosterRevoke.lean](../explorations/direction-review-20261216/rework/RosterRevoke.lean)、[ArchiveScope.lean](../explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean)、[Evidence.lean](../explorations/direction-review-20261216/formation-of-concern/Evidence.lean)、[Succession.lean](../explorations/direction-review-20261216/participation/Succession.lean)、[GoalLanguage.lean](../explorations/direction-review-20261216/transfer-lean/GoalLanguage.lean)（以及若将来重开物理线时的 [Observers.lean](../explorations/direction-review-20261216/propagation/geometry/Observers.lean)）。
3. **停滞欠账（Stalled · 优先清零，先于任何新开研究线）**：
   - `formal/Dao/Alignment/CoAlignment.lean` 刹车漏洞未补；`EX9` 聚合脚本路径失效与 `* 2` 重复观测未修；`wen4-kernel`/`wen4-compiler` 账本 3/3 失败与 `37.37%` 执行丢弃未查；`mirror/` `EX8-BRIDGE-v7` 良性误报未修；`EMPIRICAL-HEALTH-AUDIT.md` 12 套离线红灯未复审；130 个遗留侧工作树与未合入 `branch:fork/k0-*`、`branch:codex/organizing-action` 待分诊（严禁擅删，须列清单经 Ren 逐项确认）。
4. **坚决冻结退役（`freeze_retire` · 60 条 D 级红牌 + 过时框架）**：
   - 立即冻结 `docs/design/direction-review/` 全部扩张（尤其是 `joint-redirection/`、`formed-dependence/`、`<root>` 散落 `.lean`、`renewal-conditions/`、`reading-in-time/`、`withdrawal/`、`continuation/`、`learning-renewal/`、`inquiry-inheritance/`、`music/`、`organizing-action/`、`propagation/` 935 文件偏航链）；
   - 永久停用 Dec 13–15 合成微基准螺旋（`PC1–PC3`、`inquiry-inheritance`、`learning-opportunities`、`participation/` 11 轮预测）及 `empirical/synthetic/**/*.lean`（23 份）；
   - 永久红牌归档死胡同（`DE-01..DE-33` 详见 [红牌登记簿](ledgers/dead-ends-and-retractions.zh.md)）：`SI-H1-H4` 赤字硬编码、`LoopUnificationAndNucleation:1288`、`NonPerturbative2DJTAndPageCurve`、`P09`/`EA1`（`EMP1-E3 0/5`）、`P30`/`LMM1` 57 字图谱等。

---

## 六、下一步行动：跨模型收敛的「三张有界回执」与留给 Ren 的 3 项真分歧

### 6.1 收敛建议：完成三张有界回执前，不开任何新研究线

冷启动 GPT Astra 6.3 与独立 Claude Opus 5.5 均明确反对立刻开启新一轮宏大研究或高并发 `persistent` 会话，双方不约而同收敛到同一个「先冻后闭环」检验——**用最小成本证明本仓能把「已发现的局限」真正回灌进人们依赖的主产物**：

1. **回执 1 · 闭合 `BrakeReview → CoAlignment`（检验形式主干纠错能力）**：修复 [CoAlignment.lean](../../formal/Dao/Alignment/Theory/CoAlignment.lean) L23/389/400 的「可表决撤销」过誉标题与模型空真（补齐增票转移或诚实更名重构），将 [BrakeReview.lean](../explorations/direction-review-20261216/rework/BrakeReview.lean) 核心定理落回 `formal/Dao/` 并通过 [Axioms.lean](../../formal/Dao/Test/Axioms.lean) 零公理校验。
2. **回执 2 · 零 GPU 费用修复 `EX9` 聚合与去重**：修复 [_followup_common.py](../../empirical/llm/real-llm-gpu-followup/_followup_common.py) L21–23 的旧 `experiments/` 路径，修正 [ex9_cross_family_scaling.py](../../empirical/llm/real-llm-gpu-followup/ex9_cross_family_scaling.py) L146/151 缺失键回退并删除 **L184 `* 2` 观测重复**，基于完好的 36/36 原始测量重算诚实 Ville 账本。
3. **回执 3 · 打通 `wen4-kernel`/`compiler` 账本并实测一条丢弃子句**：冻结 `wen/` 新增 crate 与表面特性，先修通 [statement_fidelity_ledger.json](../../wen/spec/statement_fidelity_ledger.json) 中 `wen4-kernel`（3/3 失败）与 `wen4-compiler`（3/3 失败）的校验故障，并端到端追查至少一条 `wen4-kernel` 丢弃子句（`37.37%`）如何改变真实可观测执行输出。

### 6.2 留给 Ren 拍板的 3 项真正跨模型分歧与最终裁定（详见 [cross-model-review.zh.md](ledgers/cross-model-review.zh.md#L184-L199)）

1. **归档前沿教科书 Mathlib 峰顶（`UmegakiDPI` / `CMI` / `PalatiniVariation`）的归属**：随冷启动 Astra 6.3 保留在本项目 A 级资产谱系内，还是随 Claude Opus 5.5 彻底剥离为独立 Mathlib 候选库、移出对齐主线叙事？
2. **`docs/design/direction-review/causal-order/`（433 文件）的处置**：随集群与冷启动 Astra 投入定向收割蒸馏为 3–5 个模块（`B` / `harvest`），还是随 Claude Opus 5.5 一律降格留档备查（`C` / `archive_ref`）、仅对主干文档实引的个别定理开白名单？
3. **硬门禁与 D/C 红线校准**：是否正式采纳「三张有界回执完成前硬冻结 `direction-review/` 扩张与高并发 `persistent` 会话」门禁？同时确认有限场景检验（如 `GoalFormationRevision.lean:433-465`）在诚实标明演示范围时归 `C`、仅在包装成一般机理时挂 `D` 红牌的统一标尺。

> **Ren 2026-12-16 全景终裁（Full-Picture Ruling）**：
> 1. **全景保持为一个活项目（不驱逐非对齐领地）**：物理/量子、学习理论、生命与生态、基础与逻辑、语言编码等探索全部留在 *Seeing the Way* 同一个全景版图之内，不拆仓、不把 Mathlib 峰顶逐出项目谱系；同时严守**反借用声望防火墙**（跨领域数学深度绝不冒充对齐证据）。
> 2. **在 `HEAD` 上以顶层 `history/` 直接可浏览历史组件 + `.ignore` 静音隔离**：本考古图谱由 `docs/archaeology/` 迁入 [`history/archaeology/`](../README.md)，并将精选 A/B 级归档组件解包至 [`history/pieces/`](../pieces/MANIFEST.json)（配合 `history/.ignore` 使日常检索默认跳过），同时保留 3.5 GB 原始过程档案安全留在 `archive/v1-final` 与 `refs/salvage/*`（见 [`history/RAW-ARCHIVE.md`](../RAW-ARCHIVE.md)）。
> 3. **对齐闭环优先（R1–R4）+ 保留情境覆盖弹性**：在全景内部先闭合四张对齐闭环回执（`L1` `CoAlignment` 刹车与 `BrakeReview`、`L2` `EX9` 零 GPU 36/36 去重重放、`L3` `wen4-kernel`/`compiler` 账本与丢弃子句实测、`L4` `Mirror → Wen → Dao` 错判注入对抗闭环，登记于 [`docs/LOOP.md`](../../docs/LOOP.md)），同时保留随真实情境与新发现灵活调整方向的余地。

---

## 七、给未来所有会话的六条查阅与维护铁律

任何新会话在 `<repo-root>` 开工之前，必须执行以下检查：

1. **先扫红牌再立题**：启动任何超过 1 天的形式化、实验或重构前，先读 [红牌登记簿](ledgers/dead-ends-and-retractions.zh.md)（`DE-01..DE-33`）与 [AGENTS.md#when-to-continue](../../AGENTS.md#when-to-continue)，确认不是红牌模式的换皮重演，且已写清**装置级停机条件**。
2. **先查图谱再造轮子**：凡涉及统计学习、量子基础、机制设计、生态/GPU 历史基线或四柱推导，先用 [`history/query.py`](../query.py)（`--all` 一次搜遍图谱、解包件、[`branches/`](../branches/README.md)、冻结探索与 [`SALVAGE-INDEX.json`](../SALVAGE-INDEX.json)；默认搜索会提示其余视图的命中数，不再静默零命中），或在 [index.html](index.html)、[data/atlas.json](data/atlas.json) 或已解包的 [`history/pieces/`](../pieces/MANIFEST.json) 中检索 `archive/v1-final` 与 `refs/salvage/37papers-remediated-20261210`，用只读查阅核对旧证与旧败绩，**绝不盲目重建，也不整包盲搬；且严禁现役代码直接依赖 `history/`**。
3. **严禁再开无门禁影子森林**：任何严肃 Lean 形式化必须明确进入 `formal/lakefile.toml` 与 [Axioms.lean](../../formal/Dao/Test/Axioms.lean) 的合并或作废路径；禁止在 `docs/` 下用临时脚本批量生成游离于门禁之外的百文件微链。
4. **实证总账严守基质分层**：真实外部接触（GPU/LLM、生物/人类、硬件、真代理、敞镜盲测）与作者自编合成微基准必须分栏记账；先跑最简零假设基线（如 `51/49` 微偏、`B5c_provenance_only`、恒定反应规则），打不过即停。
5. **严守 `cutover_verify.py` 链接卫生**：向 `history/archaeology/` 追加或修订文档时，指向归档/抢救路径一律写纯行内代码（绝不写成 Markdown 相对链接，且切记不要在三反引号围栏之外演示任何指向归档前缀的方括号加圆括号链接语法），并遵循 [schema.md](data/schema.md)。
6. **图谱数据变更后一键重算与校验**：更新 `history/archaeology/data/*.json` 后，从仓库根目录运行以下命令重生成 `data/lean.json`、`data/atlas.json` 与 `index.html` 并核验零错误：

```bash
python3 -B -O history/archaeology/build_atlas.py --strict
python3 -B -O wen/scripts/cutover_verify.py --static-only
```

---

## 八、查询、反向链接与状态刷新（`history/query.py`）

- **一条命令搜遍五视图**：`python3 -B -O history/query.py --all <词>`；默认（不带旗标）只搜图谱与解包件，但会在末尾给出 `Other views with matches: --branches (n), --salvage (n) ...`，零命中不再等于“没有”。中英别名已内建（`大同`/`大同未来`↔`datong`、`中华变化论`/`变化论`↔`zhonghua`、`kernel-0`↔`kernel0`、`MEOS1`↔`meos1`），`--domain` 同时认图谱标签与 `pieces/` 目录名。索引只覆盖路径与卡片字段。不加筛选时，查询有两个以上的词，或加了 `--text`，还会到现役和旧库的 Lean 文件及旧结论的正文里找最接近的。要逐字查找，用 `rg --no-ignore -F`。
- **红牌状态**：`query.py DE-06` 显示 `[RESOLVED by R1/L1: ...]`，`DE-28` 显示 `[NARROWED: 458→434→368 ...]`（Round 2B 刷新）；`--status standing|narrowed|resolved` 过滤；`--red-cards --numbered` 仅列 `DE-01..DE-47`（不加 `--numbered` 为全部 `74` 张 D 级）。
- **反向链接**：`query.py --refs <KEY>`（别名 `--backlinks`）由 [`docs/KEYS.toml`](../../docs/KEYS.toml)（仅命名空间，不含边）、`formal/Dao/**/*.lean` 声明与全文字面扫描现场推导，**零手写图**。
- **修订提示**：卡片的 `location` 指向 `archive/v1-final`、而本地解包副本取自另一修订（如 `refs/salvage/37papers-remediated-20261210` 的 `palomar/Challenge.lean`、P15）时，`build_atlas.py` 自动生成 `revision_note`，`query.py` 与 `index.html` 都会打印，二者不得混为一谈。
- **`history/branches/` 与 `SALVAGE-INDEX.json`**：[`branches/`](../branches/README.md) 是四条未合入分支相对 merge-base 的**差异叠层**（不是完整仓库副本）；[`SALVAGE-INDEX.json`](../SALVAGE-INDEX.json) 机读索引全部 `refs/salvage/*`。`atlas` 卡片通过 `related_paths` 指向对应叠层（`sub-wen-kernel0-parked-m2` → `kernel0-20261211`，`sub-branch-codex-organizing-action` → `organizing-action-20261216`）。
- **新增字段契约（可选）**：`status` / `resolved_by` / `status_detail` / `status_note` / `status_as_of`、`related_paths`（须存在）、显式 `history_path`；编号红牌 `DE-NN` 必须带 `status`，`resolved` 必须带 `resolved_by`，`narrowed` 必须带 `status_detail`（`build_atlas.py --strict` 强制）。
