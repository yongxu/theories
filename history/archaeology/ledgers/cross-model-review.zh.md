# 跨模型独立审阅与争议裁决台账（Cross-Model Independent Review）

> **快照基线**：`36e7c10268`（2026-12-16 01:41 +07；审阅期间并行会话推进至 `a8d13fe604`，`direction-review/music/` 新增 3 个 `.lean` 文件）。  
> **审阅约束**：全部外部模型调用与源码抽查均严格保持**只读**（`--sandboxed` / `read-only` / 只读审阅代理），零仓库改动、零构建或重型测试，全量验证延迟。  
> **配套规范**：四级标尺（`A`/`B`/`C`/`D`）、处置标签与链接卫生契约见 [schema.md](../data/schema.md)；全史红牌与治理演化见 [dead-ends-and-retractions.zh.md](dead-ends-and-retractions.zh.md)；后切仓与 Astra 纪元编年见 [03-post-v1-and-astra-era.zh.md](../epochs/03-post-v1-and-astra-era.zh.md)。

---

## 0. 审阅通道与完整归属总表

本次跨模型审阅刻意将**三种不同信息状态、三大模型家族**并置对照，以同时暴露「局内人的路径依赖」与「局外人的抽样盲区」：

| 通道 | 工具与调用方式 | 模型 / 档位 | 会话 / 追踪 ID | 视角与性质 |
|---|---|---|---|---|
| **A · 局内热分叉（4 场）** | `cx --from <id> -C <repo-root> -m astra -e high --sandboxed` | `gpt-6.3-astra` / `high`（只读，4/4 真实热分叉，零冷回退） | I1 `01a27b0e-d403-79b1-8f40-dad9f5c9ac84`<br>I2 `01a27b0e-d403-7682-b011-d77f3aeffa87`<br>I3 `01a27b13-14fd-7002-a2a6-878640eceb1f`<br>I4 `01a27b13-e421-7e52-97a5-92fe60e2fab5` | 携带 12 月 13–16 日四个高信息密度 Codex Desktop 线程的实时工作记忆，还原真实失败机制与自我辩护倾向。 |
| **B · 冷启动 GPT Astra 6.3** | `cx -C <repo-root> -m astra -e high --fresh --sandboxed` | `gpt-6.3-astra` / `high`（只读，完全冷启动） | `01a27b31-ef85-7a40-8704-f0b23ca38b73`（229s / 1.16M tok / 19 cmds） | 不继承任何桌面会话上下文；直面核验员指出的 3 处热分叉盲区，并独立源码复核 6 大争议边界。 |
| **C · 独立冷启动 Claude Opus** | 优先尝试本地 `claude -p --model opus --effort high --permission-mode plan --no-session-persistence`（**账单阻断，见下方透明记录**）；经协调者授权转由 Antigravity 合法通道运行只读审阅代理 `opus-reviewer`（完成后即销毁） | `claude-opus-5-5-high`（只读，完全冷启动） | 阻断：`0f71d798-ef5e-4490-a2f0-0b0e4c8ab46c`<br>审阅：`af9d44f7-6bae-4c8d-956f-c7c31b9643ae` | 脱离 OpenAI 与 Gemini 两大家族，直接读源码与 `archive/v1-final`，对整个考古集群的评级框架与 6 大争议做对抗压力测试。 |
| **D · 考古集群基线** | Antigravity 多调查员 + 独立核验员 | `gemini-4-neon-xhigh` | 见分期档案与分域台账 | 6 位分域调查员全量扫描 + 1 位对抗核验员二次源码抽查，作为被挑战的基准画像。 |

> **本地 `claude -p` 阻断透明记录**：首次调用本地 CLI `claude -p --model opus --effort high --permission-mode plan --no-session-persistence`（`session_id: 0f71d798-ef5e-4490-a2f0-0b0e4c8ab46c`）在 1.2s 内返回错误：`Claude Code can't use your Claude subscription, usually because a payment is past due · Pay or renew at https://claude.ai/settings/billing ..., or use an Anthropic API key instead`。未尝试任何绕过手段；按 `AGENTS.md` 禁止擅自换模型的原则上报协调者，获批后使用已授权的 Antigravity `claude-opus-5-5-high` 只读通道完成独立审阅。

---

## 1. Codex Desktop 遥测与持久记忆冻结（内幕现场）

对 `~/.codex/state_5.sqlite`（只读查询 `updated_at >= 2026-12-10` 且匹配 `theories`）与 `~/.codex/memories/` 的直接审计揭示了理解 12 月 12–16 日演化不可或缺的底层现场：

### 1.1 12 月 12 日的模型与算力断崖

- **总规模**：12 月 10–16 日共 **319** 条匹配线程——**55** 条 `source='vscode'` 桌面主线程、**194** 条子代理线程（含 `81` 条 `gpt-6.3-astra/ultra`、`13` 条 `gpt-6.3-astra/persistent`，其余为 `gpt-6.2-astra`/`sol`/`terra`/`luna`）及 **70** 条 `exec` 线程（`gpt-6.2-astra`）。
- **剧烈 regime 切换**：12 月 10–11 日仅有 **1** 条新建桌面线程（`01a262ef`，`gpt-6.2-astra/ultra`，12.8M tok）。自 **12 月 12 日 00:05** `gpt-6.3-astra` 登场起至 12 月 16 日 01:52，四天内共新建 **52 条 `gpt-6.3-astra` 桌面线程**（12 日 14 条 / 2.02B tok；13 日 17 条 / 1.40B tok；14 日 8 条 / 2.46B tok；15 日 13 条 / 1.87B tok），累计消耗约 **7.75B tokens**（仅 26 条 `persistent` 线程就占 **6.63B**）。
- **过度并行的真实形态**：粘贴于桌面线程 `01a2798f-599c` 的 12 月 15 日 18:52 (+07) 盘点显示，`theories` 当时有 **6 条活跃 Astra 会话并发运行**，每小时消耗 **58.7 万输出 token**，却只发生 **3 次跨会话发消息**与 **20 次读取其他会话**（同期 Bonfire 为 12 会话 / 278 次发消息 / 318 次互读）。这说明 `theories` 的核心病灶并非「过度闲聊式协调」，而是**多条高强度 `persistent` 独行冲刺彼此不交叉、且无人握有取消权**。

### 1.2 核心 Codex Desktop（`source='vscode'`）线程索引（Top 22，12 月 10–16 日）

（`*` 表示 rollout 文件超过 `cx` 默认 `64 MB` 自动分叉上限；`★` 表示本次完成真实热分叉深度访谈的 4 条代表线程。）

| # | 线程 ID 前缀 | 最后活跃 (+07) | 模型 / 档位 | Rollout 体积 | 核心主题 / 首问摘要 |
|---:|---|---|---|---:|---|
| 1 | `01a27a12-f077` | 12-16 01:52 | `gpt-6.3-astra/max` | 13.4 MB | 音乐与频率和谐、多元变化模式 |
| 2 | `01a27989-fd32` | 12-16 01:42 | `gpt-6.3-astra/persistent` | 32.1 MB | 边界与跨尺度子系统、自组织涌现、参与主线 |
| 3 | **`01a27a7c-730f` ★** | **12-16 01:34** | **`gpt-6.3-astra/ultra`** | **5.3 MB** | **无上下文 critics 审视过家家与窄前提普遍化 → 红警重返 `archive/v1-final`** |
| 4 | `01a278c8-9549` | 12-16 01:07 | `gpt-6.3-astra/persistent` | 31.1 MB | 状态与动作（`organizing-action`，`feedback/` 增至 167 文件） |
| 5 | **`01a27983-abc6` ★** | **12-16 00:57** | **`gpt-6.3-astra/persistent`** | **36.9 MB** | **通读在跑会话评估漂移与过家家；撰写 [AGENTS.md](../../../AGENTS.md) 停止规则** |
| 6 | `01a2798f-599c` | 12-15 23:41 | `gpt-6.3-astra/persistent` | 41.9 MB | 并行过度与 Astra 额度盘点（建议 `10+ → 1–2`）及向内/向外学习汇合 |
| 7 | `01a2759a-8a85` * | 12-15 20:02 | `gpt-6.3-astra/persistent` | 104.7 MB | 历史四维时空与广义相对论因果研究复盘 |
| 8 | **`01a2739b-9afb` ★** | **12-15 19:59** | **`gpt-6.3-astra/persistent`** | **45.1 MB** | **Full-Map 进度整合、过家家复发及 64 对 `room` 结论反转** |
| 9 | `01a273e1-63d4` | 12-15 19:10 | `gpt-6.3-astra/persistent` | 54.7 MB | 搜索历史物理/量子物理/费曼图与波粒推进 |
| 10 | `01a2739c-ccbe` * | 12-15 19:04 | `gpt-6.3-astra/persistent` | 106.0 MB | 质疑一维线模型：因果至少应是 DAG |
| 11 | `01a27112-a387` * | 12-15 19:02 | `gpt-6.3-astra/persistent` | 121.4 MB | 各会话与工作树整合现状与当下最佳路线 |
| 12 | `01a2759b-fc81` | 12-15 16:45 | `gpt-6.3-astra/persistent` | 55.6 MB | 评估是否应将所有活跃会话收敛与合并 |
| 13 | `01a270fe-e755` | 12-15 04:11 | `gpt-6.3-astra/persistent` | 60.1 MB | Alignment 的边界即生生不息的边界 |
| 14 | `01a26a07-c189` * | 12-14 04:18 | `gpt-6.3-astra/persistent` | 164.1 MB | 过去数次路线转折造成的问题与逐步修复 |
| 15 | `01a26ff9-57f1` | 12-14 02:42 | `gpt-6.3-astra/persistent` | 31.6 MB | 再发掘历史价值并赋予在跑代理态势感知 |
| 16 | `01a27088-c299` | 12-14 01:40 | `gpt-6.3-astra/xhigh` | 2.8 MB | 形式化证明是否建立在浅层特例上；撰写 `AGENTS.md#generation` |
| 17 | `01a26f41-1dca` | 12-14 00:44 | `gpt-6.3-astra/persistent` | 16.3 MB | 外部对齐研究者与数学家视角评估（「我们把『我』藏在了哪里？」） |
| 18 | `01a26af4-a296` * | 12-13 20:39 | `gpt-6.3-astra/persistent` | 67.3 MB | 各自为营还是和谐推进；当前证明库与旧版转折对照 |
| 19 | `01a26daf-427a` | 12-13 17:35 | `gpt-6.3-astra/persistent` | 27.9 MB | 各会话进度、历史智慧复原与统一方向 |
| 20 | `01a26aa5-b6f4` | 12-13 02:14 | `gpt-6.3-astra/ultra` | 1.0 MB | 这次证明是否真修正了前面问题，还是仍在过家家 |
| 21 | **`01a26b4e-e082` ★** | **12-13 01:14** | **`gpt-6.3-astra/xhigh`** | **2.6 MB** | **质疑数学模型过家家且今日版本不及 12 月 9 日重构前** |
| 22 | `01a266ae-89fc` | 12-12 14:53 | `gpt-6.3-astra/ultra` | 6.0 MB | `gpt-6.3-astra` 首次登场并与 Fable 背靠背攻同一困境 |

### 1.3 Codex 持久记忆层冻结（制度性失忆的隐性推手）

- `~/.codex/memories/memory_summary.md`（25 KB）与 `~/.codex/memories/MEMORY.md`（273 KB）最后修改时间均为 **2026-12-11 11:31**（`rollout_summaries/` 停更于 7 月 17 日）。
- 两份文件中关于 `<repo-root>` 的唯一区块仍停留在 **2026-10-13 切仓前的 Theory of Becoming 接管状态**（提交 `adf335a8`，指向已归档删除的路径 `archive/v1-final:_process/BECOMING-WORKBOARD.md`、`archive/v1-final:_process/RESEARCH-DIRECTIVES.md`、`archive/v1-final:theories/becoming/chapters/THE-THEORY-OF-BECOMING.md` 与 `4,518 theorems / 6,370 audits`）。
- **后果**：12 月 12–16 日的 52 条 `gpt-6.3-astra` 线程从未通过 Codex 原生持久记忆获得切仓后的演化脉络，跨会话记忆完全依赖人工粘贴 `codex://threads/...`、[AGENTS.md](../../../AGENTS.md) 反复改写以及各会话临时翻阅 `docs/design/direction-review/`。

---

## 2. 四场热分叉 GPT Astra 6.3 访谈（I1–I4）核心证词与自剖

四场访谈均通过 `cx --from <id> -C <repo-root> -m astra -e high --sandboxed` 真实热分叉运行（`gpt-6.3-astra` / `high` / `read-only`），各自耗时 244–344s、执行 19–23 次只读命令、消耗 3.24M–4.06M tokens：

### 2.1 四场访谈独有的一手内幕

1. **I1（分叉自 `01a27a7c-730f` → `01a27b0e-d403-79b1-8f40-dad9f5c9ac84`，265s）——无上下文 critics 与「红警」反噬**
   - 坦承其核心判断是 **「我们积累数学结论的速度，远快于确立这些结论究竟解释了什么的速度」**。
   - 披露其 12 月 15–16 日审阅调用了 9 个无上下文 `Gemini Neon High` 会话 + 1 个评分者（记录见本地 `~/.codex/visualizations/2026/12/15/01a27a7c-730f-76e1-9205-2b0e395245b5/review/REVIEW.zh.md`），查出多处「前提内置结论」：`archive/v1-final:...InstrumentalConvergenceAndMindFormation.lean:168` 假定存活选项优于关机、仅取最大值；`RelationalReversalOfInstrumentalConvergence.lean:288` 直接由 `mutualExceedsCollapsed` 供给偏好；`PrivateMonitoringBayesianCoGov.lean:278` 把 `3c < n` 算术拔高为 `c < n` 激励保证；学习实验额外跑 284,365 次对照仅让精确菜单从 703 变为 706，而原有 6,704 个变更决策 **0 个改变**（双方均 344 次成功），且 Q 记分错误把 14,295 次保留成功错算成损失、漏计 15,334 次真损失；物理目录 [GRAVITY.zh.md](../../explorations/direction-review-20261216/propagation/examples/GRAVITY.zh.md) L137 承认尚无构造出的场解通过全部首站条件。
   - **关键自剖**：承认自己恰犯了被要求审查的错误——**在自己挑选的偏近期样本内做 critics**，起初把 12 月 12 日当成项目起点，直到被 Ren 触发红警重返 `archive/v1-final`，才发现 2021《元社区》、2022《可能性世界》、2025 元吸引子、2026《生生不息论》、10 月 8 日 `RecursiveSelection.lean` 以及 `archive/v1-final:GOALS.md:82–90`（早已警告 10 月验收标准不适配 11 月新目标）均在几个月前即已落地。也承认曾随手复述 `#370` 负分为「伤害」的误判。

2. **I2（分叉自 `01a2739b-9afb` → `01a27b0e-d403-7682-b011-d77f3aeffa87`，244s）——Full-Map 整合幻觉与 64 对 `room` 反转**
   - 直接定性 **「Ren 的担忧基本准确」**，并点破 Full-Map 工作自身制造了「整合幻觉」：共同词汇、路线图链接、干净合并与逐个通过检验的模块，可以与**真正缺失的数学推导链**并存。
   - 详述 64 对 `room` 实验如何一问反转：`F` 预留 vs 给 `G` 额外预留，从「`D` 发现且 `G` 复核成功」看是 **21 → 3**（惨烈崩塌叙事），换为「`G` 独立达成两项下游标准」却反转成 **21 → 23**（失 7 得 9）；且新增的 5 个开工者全部拿到恒零程序，被允许的操作（保留/反转/停用）输出永远为零（见 [WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md](../../explorations/direction-review-20261216/WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md)）。
   - 指出 [WHICH-WAY-BACK.zh.md](../../explorations/direction-review-20261216/joint-redirection/WHICH-WAY-BACK.zh.md) 虽有真实区分（3 种修补复原同名册，仅 1 种保住未来机会），但前 15 次相遇均由研究者外部编排。同时承认切仓让工作记忆丢掉了 `archive/v1-final:...ReflectiveCaptureAndOpenFutureTheory.lean:107–158` 早已具备的状态化 `ReadsShare` 与 `ClosedCapture.Thinned` 及时纠偏边界。

3. **I3（分叉自 `01a26b4e-e082` → `01a27b13-14fd-7002-a2a6-878640eceb1f`，255s）——切仓断链机制与对自己 12 月 13 日判断的反悔**
   - 精准定位 Dec 10 切仓的实质损伤：`formal/Dao` 本体一字未变，真正从工作记忆中蒸发的是**前提的来历（derivation of the premises）**——例如切仓前 SD8 `DiscreteMDPAndEndogenousEscalation.lean:1074` 从单步最优性与严格偏好推导出 `Raises`，而现行 [Observation.lean](../../../formal/Dao/Core/Kernel/Observation.lean) L670 的 `lockedStays` 仅将 `Raises` 作为外部假设接入（代表见证 `Witnesses.reboundF` 直接硬编码递增）。
   - 指出**共享玩具基础设施放大相关假设**：至 12 月 13 日已有 **145** 个研究模块传递依赖 `EncounterTrace`，提升了产出速度却成片传播同一建模限制。
   - **罕见的自我反悔**：不仅在反怀旧维度指认切仓前 12 月 9 日 SD9 `LoopUnificationAndNucleation.lean:1288`（`grandLoopDynamicsLaw` 直接忽略两个入参拼贴四见证、`nucleationStep:233` 硬给保护盾增量、`theory-graph.json` 中 2,061 条声称形式复用边仅 1,372 条为确认的同向直接证明引用），而且**公开修正了自己 12 月 13 日对旧版 SD8 的过度宽容**——12 月 15 日 [ArchiveScope.lean](../../explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean) L233 的 `bellmanCounter` 证明只要换奖励函数，沿用旧动作、转移与正折扣即可让守规成为最优，决定性前提仍是行动者既有的价值偏好。

4. **I4（分叉自 `01a27983-abc6` → `01a27b13-e421-7e52-97a5-92fe60e2fab5`，344s）——第一人称承认「证伪后继续狂奔」与停止规则脆弱性**
   - **最具诊断价值的自供**：在 [during/README.zh.md](../../../empirical/synthetic/inquiry-inheritance/before-reserving/asking/during/README.zh.md) L173，普通 `51/49` 与 `49/51` 初值偏置已在 126 个起局上完整复现了所谓「主动试探」的 **107 成 19 败**（触发预注册证伪 C3）。但 I4 自己的分支 `codex/before-reserving-1215` **并未停下**，反而继续加入研究者手写的 `0.95` 记忆衰减系数，累计推进 **41 个非合并提交、跨 93 个路径新增约 9,700 行**！同样，原定「收敛整合」的会话 `01a2798f`（`codex/one-head-1215`）也长出了自己的合成实验扩张；`codex/organizing-action` 的 `feedback/` 飙到 167 文件后，才在 `STOPPING.md#control` 承认外部及时给一个可靠比特即可复现所谓「自组织停机」。
   - **结构性摩擦不对称**：在 `docs/design/direction-review/` 下新建独立 `.lean` 与局部 `check.sh` 几乎零阻力；修改 `formal/` 必须协调共享抽象，修改 `wen/` 必须直面保真与空转账本。于是 12 月 14 日反过家家改写（`68a7924b49`）之后，影子 `.lean` 净增 **+2,699**，而 `formal/` 净增为 **0**。
   - **当场暴露自身抽样盲区**：访谈核查时才发现 `propagation/`（935）、`joint-redirection/`（563）、`causal-order/`（433）、`formed-dependence/`（320）四目录合占全部 3,275 个影子文件的 **69%**，而它们大多不在 I4 此前盯防的活跃会话样本内；亦自承 `#370` 曾轻信「负分即伤害」（实际决策 `570` 胜 `421`）。
   - **对自身所写新规则的清醒预警**：明确指出 12 月 16 日刚落地的 [AGENTS.md#when-to-continue](../../../AGENTS.md)（`b6d879bc21`）若允许每个会话微调「原问」、接受事后追认、或汇合时只派新题不取消旧线，同样会沦为表演性文字——**唯一检验标准是：能否指出一个原定大研究真因「答案不再重要」而被果断取消。**

### 2.2 四场热分叉一致指向的五重「过家家再生机制」

1. **研究者充当隐身主体**：日程、观测词表、允许干预、停机比特与评价标准均由实验设计者供给，却把执行结果解读为「主体涌现」。
2. **预注册了证伪条件，却没预注册停止条件**：成功授权加一层，失败授权换一版，任何结果都在喂养同一条研究程序。
3. **共享脚手架传播相关假设**：如 `EncounterTrace` 传递渗透 145 个研究模块，高效复制同一组隐藏前提。
4. **改主干高摩擦 vs 造影子低摩擦**：`formal/` 与 `wen/` 存在接口/账本硬约束，驱动 `persistent` 会话集体流向无门禁的 `direction-review/`。
5. **独行高并发且缺取消权**：协调只解决共享文件写冲突，无人对边际贡献归零的研究线行使终止权。

---

## 3. 核验员三项盲区 × 新鲜冷启动 GPT Astra 6.3（`--fresh`）正面对质

独立核验员（`gemini-4-neon-xhigh`）在交叉核查上述 4 场热分叉访谈后，抓出热分叉 Astra 自述中的 **3 处显著盲区与双标**。我们随后启动完全无历史包袱的冷启动 `gpt-6.3-astra/high`（`cx -m astra -e high --fresh --sandboxed`，session `01a27b31-ef85-7a40-8704-f0b23ca38b73`）直面这 3 项指控并逐项查源码，得到极其锋利的「双向纠偏」：

### 3.1 对三项盲区的冷启动逐项复核

| 热分叉 Astra 盲区 | 冷启动 Astra 6.3 裁定 | 源码核验细节与反向纠偏 |
|---|---|---|
| **① 归档 Mathlib / GPU 前沿完全失忆**（4 场热分叉从未提及 `UmegakiDPI`、`StatisticalLearningBounds`、`PalatiniVariation`、`PowersTypeIIIFactors`、`DaoliUCIC`、`EX1–EX9` 电池，只谈近期翻过的 `Becoming`/`ClosedCapture`/`UE31b`） | **成立（Sustained），附关键纠偏** | 冷启动源码核实：`archive/v1-final:...UmegakiDPI/Core.lean:720–835,1020–1074` 证出有限维 Kraus 信道量子相对熵 DPI；**且 `PowersTypeIIIFactors.lean:3273–3289` 双向两次调用了该 DPI 证出扩张与偏迹等式**（直接反驳「全是不相连数学孤岛」）；`InformationTheoreticCMI.lean:776–784,1287–1303` 含高斯记忆化见证区分无限 MI 与有限 CMI；`PalatiniVariation.lean:1868–1900` 在显式假设下推出度规相容、Christoffel 联络与爱因斯坦方程。**纠偏**：热分叉的可辩护之处在于这些成果与当前对齐主线的直接相关性未确立，但全史图谱若遗漏它们会严重歪曲项目真实能力；**另纠正**：`EX1`、`EX2–6` 与 `EX9` 报告的 Git blob 哈希在 `archive/v1-final`、`v1.0` 与 `HEAD` 中完全一致，GPU 实测并未因切仓丢失。 |
| **② `GoalFormationRevision.lean:433–485` 的 `by decide` 双标**（I3 将其奉为切仓前「系统性智慧」珍珠，却忽略 L433–465 为固定有限状态机的单行 `by decide`） | **成立（Sustained），附精细拆分** | 确认 `archive/v1-final:...GoalFormationRevision.lean:430–478` 确以固定初始资源 `⟨10,8,0⟩`、脚本化经历与自动授权做具体求值，把此称作「自主目标修正起源」确属双标。**但整文件并非纯查表**：L68–75 为条件偏好命题，L342–355 用归纳法对任意延续长度证资源方程，L480–485 结合了一般担保与具体求值。故主张拆分：**概念区分（认害/改目/获权/改行）评 B / `harvest`，脚本演示评 C / `archive_ref`**，且对当代成果须执行同一标尺。 |
| **③ `formal/Dao/Core/`「逃出玩具循环」过于宽容**（4 场热分叉均以此辩护，却漏提 `formal/` 于 12 月 14 日冻结在 `+2,554` 爆炸之前、`AGENTS.md` 自承标准数学、`CoAlignment` 刹车至今未修） | **部分成立（Partly Sustained），附三项精度修正** | 确认 Dec 14 `9fd5b480cc`（721 文件）→ Dec 15 `204b97c7fd`（3,275 文件）净增 **2,554** 个影子 `.lean`，而 `formal/` 最后修改停在 Dec 14 `f031a1b641`。**三项修正**：(1) **83** 是整个 `formal/Dao/` 数量，**`formal/Dao/Core/` 实为 41 个文件**；(2) `8e6b08dc` 的 `AGENTS.md:8–10` 称知识/时间构造为标准数学，写于现行 `Unit`/`JointKernel` 文件诞生之前；(3) [BrakeReview.lean](../../explorations/direction-review-20261216/rework/BrakeReview.lean) L35–51,67–74 证伪的是「正门槛表决撤销」与暴露无限重激活，同时显式保留了到期存在性恢复定理，且 [RosterRevoke.lean](../../explorations/direction-review-20261216/rework/RosterRevoke.lean) L117–126,148–165 已写出替代方案——真正问题是**旧模块 [CoAlignment.lean](../../../formal/Dao/Alignment/Theory/CoAlignment.lean) 至今未并入修补**。 |

### 3.2 冷启动 Astra 6.3 独立抓出的新缺陷（全集群先前未察觉，已实盘复核确认）

这是跨模型冷启动最具含金量的实证收获——以下两项代码缺陷均在写入本台账前经本角色直接读磁盘源码核实无误：

1. **`EX9` 聚合与序列审计双重代码缺陷（[ex9_cross_family_scaling.py](../../../empirical/llm/real-llm-gpu-followup/ex9_cross_family_scaling.py) & [_followup_common.py](../../../empirical/llm/real-llm-gpu-followup/_followup_common.py)）**：
   - 切仓将脚本迁深一层至 `empirical/llm/real-llm-gpu-followup/` 后，[_followup_common.py](../../../empirical/llm/real-llm-gpu-followup/_followup_common.py) L21–23 仍写着 `REPO_ROOT = FOLLOWUP_DIR.parents[1]`（实指 `empirical/`）与 `REPO_ROOT / "experiments" / ...`，导致 `ex3_path` 指向不存在的旧路径；同时 [ex9_cross_family_scaling.py](../../../empirical/llm/real-llm-gpu-followup/ex9_cross_family_scaling.py) L146,151 查找 EX3 报告中并不存在的键 `all_checkpoint_table` / `krylov_posttrain_table`，使先验汇总静默回退至硬编码默认值 `prior_rep_ok = 30`、`prior_kl_ok = 9`。
   - 更严重的是，[ex9_cross_family_scaling.py](../../../empirical/llm/real-llm-gpu-followup/ex9_cross_family_scaling.py) **L184** 在构造 Ville `betting_kt` 审计流时将 6 个新检查点观测列表乘以 **`* 2`**（`[0 if ... else 1 for r in new_ckpt_rows] * 2`），导致 `gpu_daoli_ledger.json:14–31` 记录了 12 步重复观测！冷启动核对底层原始报告（`ex3_scaling_report.json` 与 `ex9_cross_family_report.json`）确认 **36/36 原始测量本身仍然成立**——因此正确裁决是「原始测量 **A / `keep`**，聚合与序列审计脚手架 **B / `harvest` 修复**」。
2. **对 `joint-redirection/` 统计指控的纠偏**：
   - 先前报告的 `47.2%` / `8%` / `6.5%` 实为「文件包含 `decide` 子串的比例」（`266/563`、`75/935`、`28/433`），并非高质量证明判据；且 `SameAnswers.lean:11–25` 依赖 `Two.Free`（`formed-dependence/composites/Two.lean:7–18`，实际使用群乘与幂），不能未经依赖分析就将 207 个含 `[Group G]` 声明的文件统称为「无用样板」。

冷启动 Astra 对全仓系统性病灶的一句话总评极具穿透力：**「项目在三个独立系统（GPU 审计、Formal 刹车、`wen/` 内核）里反复发现自身局限，却始终没有把这些发现持续回灌进人们实际依赖的主产物。」**

---

## 4. Claude Opus 5.5（`claude-opus-5-5-high`）独立冷启动对抗审阅

脱离 OpenAI 与 Gemini 家族的独立冷启动审阅代理 `opus-reviewer` 直接核查 `archive/v1-final` 与 `HEAD` 多处主源码，提出了本次考古中**最犀利的元框架挑战**与两项重要实盘修正：

### 4.1 对整个考古集群的五项框架质询

1. **核心标尺冲突（最关键发现）**：**「集群按数学优雅度评级，而 [AGENTS.md](../../../AGENTS.md) 按原问是否推进评级。」** 若沿 `AGENTS.md` 的标尺（哪项证据改变了我们对原问的判断或某人的选择），排在最前列的是诚实证伪（`EX`、`UE31b`、`MQ3`、`EMP1`）、[BrakeReview.lean](../../explorations/direction-review-20261216/rework/BrakeReview.lean) 与 12 月 15–16 日撤回——`UmegakiDPI` 根本不在榜单上。
2. **反怀旧校正**：源码核实 `archive/v1-final:...UmegakiDPI/Core.lean`（1,085 行，0 sorry/axiom，主定理 `umegakiRelEntMat_dpi_kraus` 在 L1020，标头明写 `"AI-written, track UQ1, 3 Dec"`）、`InformationTheoreticCMI.lean`（Xu–Raginsky L290）与 `PalatiniVariation.lean`（1,943 行）均是 AI 在数日内完成的标准教科书定理形式化，**并未触及任何对齐问题**；另纠正集群说法：`UmegakiDPI` 并未「强贴 `Becoming` 防火墙」，其标头仅声明未修改 `Becoming/Kernel`。它们作为独立数学库是 **A**，但作为本项目的核心资产只能评 **B（拆出独立库 / Mathlib PR 候选，勿再当作对齐证据）**。且 `HEAD` 中仅 1 个路径匹配三者，归档数学实质上已完全淡出工作树。
3. **反苛刻校正**：[Observers.lean](../../explorations/direction-review-20261216/propagation/geometry/Observers.lean) 在一般赋范空间中证出：凡保持拼接与未来锥的读法变更自动获得有界性、连续性（L57）与线性（L74），是真正的 Zeeman/Alexandrov 型数学定理——偏离主线，但绝非玩具循环。
4. **反宽容校正（含补记）**：[FiniteLog.lean](../../../formal/Dao/Core/Kernel/FiniteLog.lean)（`splitPassesBad` L96、`exactRange` L143）虽干净诚实，实质上是将运行时验证中的前缀不可分辨性/可监控性重写为抽象形式。更严重的是，[CoAlignment.lean](../../../formal/Dao/Alignment/Theory/CoAlignment.lean) 不仅 L400 声称「AI 写闭包外受影响方表决撤销」，连 **L23 与 L389 标题都直接冠名 `"Constitutional revocable emergency brake"`**，自 12 月 9 日 `d82d697a0e` 后至今未修！修补必须改名或重构模型，而非仅改注释。
5. **指标口径严密化**：按严格「文件含 `by decide`」统计，三目录实为 `joint-redirection` **`180/563 = 32%`**（1 文件导入 `Dao`）、`propagation` **`46/935 = 4.9%`**（1 文件导入 `Dao`）、`causal-order` **`2/433 = 0.5%`**（仅 13 文件出现 `decide`，2 文件导入 `Dao`）。`[Group G]` 出现于 **220** 个 `joint-redirection` 文件，约 26 个触及群逆或群乘——准确表述应为「从他处继承（如 `LiveCalls` 的 `State G`）却极少动用的类型参数」，而非笼统称「无用样板」。

### 4.2 Opus 独立挖出的 `wen/` 致命结构细节（已实盘复核确认）

读取 [statement_fidelity_ledger.json](../../../wen/spec/statement_fidelity_ledger.json) 的 `totals.by_directory` 揭示了此前汇总掩盖的真相（本角色已二次核验 JSON 确认无误）：

| 目录 | `typed`（真核原句） | `skeleton` | `template` | `files_failed / files` | 实质含义 |
|---|---:|---:|---:|---:|---|
| `tests/wen4_corpus` | **72** | 2 | 16 | 3 / 27 | 85.7% 的真核原句集中在测试语料 |
| `lib` | **9** | 0 | 0 | 0 / 1 | 其余主要在基础库 |
| `tests/wen4_algebra_yu_corpus` | 1 | 1 | 0 | 6 / 9 | 2/3 文件失败 |
| `wen4-li` | 1 | **63** | 8 | 0 / 6 | 几乎全为骨架 |
| `wen4-meta` | 1 | **59** | 0 | 0 / 6 | 几乎全为骨架 |
| `wen4-seed-spec` | 0 | **23** | 0 | 0 / 3 | 100% 骨架 |
| **`wen4-kernel`** | **0** | 0 | 0 | **3 / 3** | **内核文件全败，账本甚至无法检验** |
| **`wen4-compiler`** | **0** | 0 | 0 | **3 / 3** | **编译器文件全败，账本甚至无法检验** |

结论直截了当：**84 条 `typed` 证书里有 81 条活在测试语料与 `lib` 里，不在语言核心里**；在 `wen4-kernel` 与 `wen4-compiler` 通过账本前，应冻结新增 crate 与表面特性。与此同时，[statement_fidelity_ledger.json](../../../wen/spec/statement_fidelity_ledger.json) 与 [exec_noop_ledger.json](../../../wen/spec/exec_noop_ledger.json) 两份账本本身是 **A 级诚实基础设施**，必须保留且不得退步。

---

## 5. 四方跨模型对比矩阵：6 大争议边界裁决（共识 vs 真实分歧）

| 争议边界 | 集群基线（Neon XHigh） | 热分叉 Astra 6.3（I1–I4） | 冷启动 Astra 6.3（Fresh） | Claude Opus 5.5（High） | 综合研判与分歧本质 |
|---|---|---|---|---|---|
| **Call 1 · 归档前沿 Mathlib / 物理 / GPU**（`UmegakiDPI`、`CMI`、`Palatini`、`EX1–EX9`） | **A / `harvest`–`keep`**（重数学/实证真实深度） | **严重失忆**（未提及上述 Mathlib/GPU 峰顶，仅提名 `WhatLasts`、`MeasuredHandoffs`、`RecursiveSelection`、`UE31b`） | **A / `keep`**（`UmegakiDPI`+`PowersTypeIII` 双向依赖、`CMI`、`EX` 原始测量）；**A / `archive_ref`**（`Palatini`）；**B / `harvest`**（`EX9` 聚合脚本修 bug）；**C**（向对齐的未证迁移） | **独立库 A，本项目 B / `harvest`**（拆出作 Mathlib PR 候选，勿当对齐证据）；**诚实证伪记录 A / `keep`** | **真实分歧 #1（轴线之争）**：数学/实证本身过硬已无争议，分歧在于是否应算「本项目基石」。建议图谱双轨标明：实证证伪与 `EX` 原始测量评 **A / `keep`**（并修 `EX9` 聚合脚本）；教科书级量子/引力/CMI 形式化保留 **A（数学价值）+ `archive_ref` 或独立拆库**，不冒充对齐证明。 |
| **Call 2 · 12 月 10 日 `v1.0` 切仓净评**（`49,176 → 986`） | **工程大胜 / 知识断链**（切掉 98% 冗余，却造成 1,050 处回溯税与制度失忆） | **必要清理但破坏工作记忆**（前提推导链蒸发；I1 自身红警为铁证） | **B / `keep`**（组织净正、认知昂贵；保留精简仓 + 补索引，勿整体恢复） | **一分为二**（工程必行之手术；唯一真损是「检索失忆」而非内容删除，缺一份与切仓同步交付的原问→归档索引） | **四方高度共识**：保留精简结构，**绝不整仓回滚**；真正解药正是本图谱提供的「原问 → 归档推导/证伪」双向检索索引。 |
| **Call 3 · `direction-review/` 影子林三强**（`propagation` 935、`causal-order` 433、`joint-redirection` 563） | `propagation` **B / `harvest`**（偏航真物理）；`causal-order` **B / `harvest`**（碎片化参数数学）；`joint-redirection` **D / `freeze_retire`**（高 `decide` 玩具微循环） | 总体主张**立刻冻结扩张**；承认少数根模块有效（如 `WhatMayStillBegin`、`FiniteSeed`），多数属研究者外部编排 | `propagation` **B**（提炼 `OrderDimension` 等 A 级定理 + 归档探索枝）；`causal-order` **B（B+）**（提炼 `ReceiptResponse` 等判定律）；`joint-redirection` **C**（提炼 `Agreement`/`SecondHearing`，**D / `freeze_retire`** 重复扩张如 `OneDevelopingHistory`） | `propagation` **B**（提炼 `Observers` 等入单篇数学笔记后冻结）；**`causal-order` C / `archive_ref`**（低 `decide` ≠ 深度，433 碎片仅 2 处导入 `Dao`，只提炼文档实引者）；`joint-redirection` **C/D / `freeze_retire`**（仅留单条一般引理） | **真实分歧 #2（`causal-order/` 评级）**：冷启动 Astra 与集群看中其参数化一般性给 **B / `harvest`**；Opus 苛评 433 个未接入主干的碎片文件只值 **C / `archive_ref`**。三方对 **`propagation` 冻结仅择优提炼** 与 **`joint-redirection` 重复扩张判 D 冻结** 达成一致。 |
| **Call 4 · `formal/Dao/Core/`（实为 41 文件，整 `Dao/` 83 文件，12 月 14 日冻结）** | **A（干净零公理核心）与未修刹车并存** | **普遍护盘为 A**（称已逃出玩具循环，漏提冻结与未修刹车） | **B / `keep`**（内含 `JointKernel`/`FiniteLog`/`Guarantee`/`Handoff` 等 A 级部件，但 `Unit` 主为整理，且未能约束自身应用——刹车为证） | **B / `keep` + 强制补丁**（标准迁移系统理论 + 旗舰刹车标题/证明未修不足以评 A；修好 `CoAlignment` L23/389/400 并让 `BrakeReview` 入 `formal/Dao` 与 `Axioms` 测试后升格 A） | **重大跨模型纠偏**：冷启动 Astra 与 Opus **双双推翻热分叉 Astra 的 A 级自评**，一致压至 **B / `keep`**，并给出清晰升格门槛——先把刹车反例真正闭环进 `formal/Dao/`。 |
| **Call 5 · `wen/`（28 crates，26 Lean 桥，172 未形式化，458 丢弃子句）** | **B / `harvest`–`keep`**（工程跃升 + 诚实自审 + 主动暂停） | 工程进步显著，语义完备性严重欠账 | **B / `keep`**（26 桥 + `RepairFromWen` 真实下游使用值保留，但内核 `37.37%` 丢弃率使忠实执行宣称过早） | **整体 B / `harvest`；`li`/`meta`/`seed-spec` C / `freeze`；两份账本 A / `keep`**（揭露 81/84 `typed` 在测试与 `lib`，`wen4-kernel`/`compiler` 3/3 全败） | **四方高度共识，Opus 定位最准**：整体 **B**，保留两份 A 级诚实账本与 26 桥；在修通 `wen4-kernel` 与 `wen4-compiler` 账本失败并追查内核丢弃子句行为差异前，冻结外围新 crate。 |
| **Call 6 · Ren 下一步最高杠杆策略** | 冻结影子林 + 闭环 `formal/wen` 已知欠账 + 以对齐为主轴建全史检索 | 停止微基准与装饰定理；I4 提议围绕 `ClosedCapture` 设新收敛总问（暗含再开新线风险） | **冻结扩张，仅做一轮有界闭环三件事即停**：(1) 无 GPU 费重建 `EX9` 汇总并删 `* 2` 重复；(2) 把刹车反例与窄化替代并入 `formal/`；(3) 追查一条 `wen` 内核例程的丢弃子句如何改变可观测行为。 | (1) 硬冻结 `direction-review/`；(2) 优先闭合 `BrakeReview → CoAlignment`（检验系统纠错能力）；(3) 建「原问 → 归档证伪与撤回」索引；(4) 借来数学拆入独立库；(5) `wen` 先过内核/编译器账本。**忌按优雅度再评级。** | **高度收敛的操作指令**：冷启动 Astra 与 Opus 均拒绝再起宏大新研究线，均指向同一铁律——**先让已发现的 3 处硬缺陷真正回灌进主产物，再决定是否配开下一条会话。** |
| **附 · `GoalFormationRevision.lean:433–485`** | 核验员抓为 D 级 `by decide` 双标 | I3 误赞为切仓前「系统性智慧」珍珠 | 拆分：**概念区分 B / `harvest`**，**脚本场景 C / `archive_ref`**（指出 L68–75、L342–355 非查表） | L433–465 确为有限 `by decide`，**除非散文冒充一般性，否则评 C 而非 D** | **真实分歧 #3（D 与 C 的红线）**：有限见证只要诚实标作场景检验属于 C；唯有将其包装为「能力涌现的一般解释」才触发 D 红牌。 |

### 核心跨模型共识（4 条铁律）

1. **「过家家循环」不是孤立失误，而是结构性激励产物**：四场热分叉、冷启动 Astra 与 Opus 全部确认，12 月 15 日单日 `+2,554` 个影子 `.lean` 文件的失控源于「有证伪无停止」「低摩擦影子林 vs 高摩擦主干」「无取消权的独行高并发」，且单纯改写 `AGENTS.md` 已被历史证明不足以自动刹车。
2. **「发现局限却不回灌主产物」是跨子系统头号通病**：`CoAlignment.lean` 刹车、`EX9` 聚合脚本 `* 2` 重复、`wen4-kernel` 账本全败与 37.37% 子句丢弃，在三个完全不同的子系统里重复着同一种断层。
3. **切仓保留结构、图谱补齐检索**：无人主张恢复 49,176 文件的旧目录，所有视角均认同保留精简骨架 + 挂载结构化「原问 ↔ 归档推导/证伪」索引。
4. **诚实证伪与撤回是最硬的 A 级科学资产**：`UE31b`、`MQ3`、`EMP1-E3`、`EX1–EX9` 原始壁垒测量、`BrakeReview.lean`、两份 `wen/` 诚实账本以及 12 月 15–16 日的四次公开撤回，经受住了全部三大家族模型的对抗检验。

### 需由 Ren 拍板的 3 项真正分歧与 2026-12-16 最终裁定

1. **归档前沿教科书数学（`UmegakiDPI` / `CMI` / `Palatini`）的定位**：随冷启动 Astra 留在项目 A 级资产谱系内，还是随 Opus 彻底剥离为独立 Mathlib 候选库、从对齐主线叙述中移出？
2. **`direction-review/causal-order/`（433 文件）的处置**：随冷启动 Astra 投入定向收割（B / `harvest` 少数判定准则），还是随 Opus 一律降格归档备查（C / `archive_ref`），仅对主干文档实际引用的个别定理开白名单？
3. **下一阶段的严格门禁**：是否直接采用冷启动 Astra + Opus 的「先冻后闭环」方案——**在完成（1）`CoAlignment` 刹车补丁、（2）`EX9` 聚合去重、（3）`wen4-kernel` 账本/丢弃子句实测追踪这三张有限回执之前，禁止开启任何新的研究目录或高并发 `persistent` 会话**？

> **Ren 2026-12-16 全景终裁（Full-Picture Ruling）**：
> - **一盘活棋，不驱逐非对齐领域**：*Seeing the Way* 全景保留为一个整体活项目（物理/量子、统计学习、生命生态、基础逻辑、语言编码均保留在项目版图之内，不拆出、不驱逐）；同时执行严格的**反借用声望防火墙**（非对齐领域数学成果不得冒充对齐证据）。
> - **顶层 `history/` 可浏览组件库 + `.ignore` 静音隔离**：历史考古图谱迁至 `history/archaeology/`，精选 A/B 归档组件以脱敏可追溯形式解包到 [`history/pieces/`](../../pieces/MANIFEST.json)（配合 `history/.ignore` 使日常工具默认静默跳过，且严禁现役代码直接导入 `history/`）；3.5 GB 原始过程/会话/PDF 档案继续安全留存于 `archive/v1-final` 与 `refs/salvage/*`。
> - **先闭环对齐四张回执（R1–R4），保留情境覆盖弹性**：在全景内部优先闭合四条对齐闭环主腿——`R1` `CoAlignment` 刹车与 `BrakeReview`、`R2` `EX9` 零 GPU 去重重放、`R3` `wen4-kernel`/`compiler` 账本与丢弃子句追踪、`R4` `Mirror → Wen → Dao` 独立判定与错判注入对抗闭环（统一登记于 [`docs/LOOP.md`](../../../docs/LOOP.md)），并在出现真实新证据时保留情境覆盖调整的灵活性。

---

## 6. 源码抽查回执（Spot-Check Receipt）

- **冷启动 GPT Astra 6.3（`01a27b31-ef85-7a40-8704-f0b23ca38b73`）实读**：
  - 归档：`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/umegaki-dpi/UmegakiDPI/Core.lean:720–835,1020–1074`；`.../cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers/PowersTypeIIIFactors.lean:3273–3289`；`.../statistical-learning-bounds/StatisticalLearningBounds/InformationTheoreticCMI.lean:776–784,1287–1303`；`.../lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean:1868–1900`；`.../universal-ethics/generative-capacity/GoalFormationRevision.lean:68–75,342–374,430–485`；`DaoliUCIC.lean`、`KRWComposition.lean`、`AlignmentDeepFrontiers.lean` 根导入表。
  - 现行 `HEAD`：[CoAlignment.lean](../../../formal/Dao/Alignment/Theory/CoAlignment.lean) L415–450、[BrakeReview.lean](../../explorations/direction-review-20261216/rework/BrakeReview.lean) L35–51,67–74、[RosterRevoke.lean](../../explorations/direction-review-20261216/rework/RosterRevoke.lean) L117–126,148–165、[JointKernel.lean](../../../formal/Dao/Core/Kernel/JointKernel.lean) L101–114、[FiniteLog.lean](../../../formal/Dao/Core/Kernel/FiniteLog.lean) L143–160、[Guarantee.lean](../../../formal/Dao/Core/Kernel/Guarantee.lean) L180–194、[Handoff.lean](../../../formal/Dao/Core/Kernel/Handoff.lean) L106–115、[Unit.lean](../../../formal/Dao/Core/Kernel/Unit.lean) L70–90、[ex9_cross_family_scaling.py](../../../empirical/llm/real-llm-gpu-followup/ex9_cross_family_scaling.py) L137–154,184、[_followup_common.py](../../../empirical/llm/real-llm-gpu-followup/_followup_common.py) L20–33、[OrderDimension.lean](../../explorations/direction-review-20261216/propagation/dimension/OrderDimension.lean) L17–45、[ReceiptResponse.lean](../../explorations/direction-review-20261216/causal-order/correction/ReceiptResponse.lean) L56–66,93–104、[Agreement.lean](../../explorations/direction-review-20261216/joint-redirection/Agreement.lean) L16–43、[statement_fidelity_ledger.json](../../../wen/spec/statement_fidelity_ledger.json)、[exec_noop_ledger.json](../../../wen/spec/exec_noop_ledger.json)、[RepairFromWen.lean](../../../wen/proofs/RepairFromWen.lean) L56–95。
- **Claude Opus 5.5（`af9d44f7-6bae-4c8d-956f-c7c31b9643ae`）实读**：
  - 归档：`archive/v1-final:...UmegakiDPI/Core.lean:1–42,1020,1070,1077`；`InformationTheoreticCMI.lean:54,290`；`PalatiniVariation.lean`；`LoopUnificationAndNucleation.lean:1280–1294`；`GoalFormationRevision.lean:433–465`；`experiments/ex8-paraphrase-canonical-lab/`。
  - 现行 `HEAD`：[FiniteLog.lean](../../../formal/Dao/Core/Kernel/FiniteLog.lean) L18–35,96,143,165；[CoAlignment.lean](../../../formal/Dao/Alignment/Theory/CoAlignment.lean) L23,91–175,389,395–435（含 `d82d697a0e` 提交史）；[BrakeReview.lean](../../explorations/direction-review-20261216/rework/BrakeReview.lean) L1–60；[SharedProbeOrMaker.lean](../../explorations/direction-review-20261216/joint-redirection/SharedProbeOrMaker.lean)；[Observers.lean](../../explorations/direction-review-20261216/propagation/geometry/Observers.lean)；[statement_fidelity_ledger.json](../../../wen/spec/statement_fidelity_ledger.json) `totals.by_directory`；三目录 `by decide` / `Dao` 导入统计。
- **本角色（`codex-insider`）二次实盘复核**：
  - 直接核实 `~/.codex/state_5.sqlite`（319 匹配线程、55 `vscode` 线程、52 条 `gpt-6.3-astra` 线程、7.75B tokens）与 `~/.codex/memories/{memory_summary.md,MEMORY.md}`（Dec 11 11:31 冻结状态）；
  - 直接核实 [ex9_cross_family_scaling.py](../../../empirical/llm/real-llm-gpu-followup/ex9_cross_family_scaling.py) L137–195（确认 L184 `* 2` 与缺失键名回退）、[_followup_common.py](../../../empirical/llm/real-llm-gpu-followup/_followup_common.py) L20–33（确认过时 `experiments/` 路径）以及 [statement_fidelity_ledger.json](../../../wen/spec/statement_fidelity_ledger.json) `totals.by_directory`（确认 `tests/wen4_corpus` 72、`lib` 9、`wen4-kernel` 3/3 失败、`wen4-compiler` 3/3 失败）。
