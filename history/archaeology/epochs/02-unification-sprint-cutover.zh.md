# 纪元档案 02 · 统一冲刺、冻结与 12 月 10 日切仓（E4–E6 与 `v1.0` Cutover）

> **时间跨度**：2026-11-12 → 2026-12-10 02:45（+07:00）｜**对应阶段**：`E4`、`E5`、`E6`、`cutover`
> **统计基准**：`archive/v1-final`（`51a1415c67`，标签 `cfd56a1796`）→ `v1.0`（`018eed87c6`，标签 `c24bc77057`），对照快照 `36e7c10268`（2026-12-16 01:41 +07:00）
> **相关纪元与数据**：[纪元 01 · 创世与立基](01-genesis-and-foundations.zh.md) · [纪元 03 · 切仓后与 Astra 时代](03-post-v1-and-astra-era.zh.md) · [全史十阶段结构化数据](../data/epochs.json)
> **阅读纪律**：本文严格区分 **`[已核事实]`**（Git 树计数、提交哈希、源码正文与原话存档）与 **`[历史判读]`**。凡指向归档或抢救引用的路径一律以行内代码标注（如 `` `archive/v1-final:<path>` ``），不作失效相对链接，可随时用 `git show <ref>:<path>` 原样调阅。

---

## 一、本卷总览：29 天内的四重转折

在 11 月 10 日第六版评阅包（`review-packet-6`）封版与伦理转向（撤回「拓宽即善 `C`」、立起 `独 ⊭`）之后，项目进入了全史最密集、张力最剧烈的 29 天（**3,373 条主线首父提交 / 6,984 条全图提交**）。这段历史并非线性累积，而是由四段性质截然不同的运动拼接而成：

| 阶段 | 日期（+07:00） | 提交数（首父 / 全图） | 关键标签 / 锚点提交 | 核心动作与转折点 | 价值构成（A/B/C/D） |
|---|---|---:|---|---|---|
| **E4 · 开放组合与 `v4.30` 统一主干** | 11-12 → 11-28 | 916 / 1,246 | `989b55870a`（L0）、`c53aa47160`（Freeze 宪章）、`1b27f37819`（v4.30）、`1c04372a07`（THEWAY）、`f21f9dcc0c`（双核） | 插入 `L0` 开放组合（`OpenComposition`）；统一 Lean `v4.30.0-rc2` 六层工作区；立起独立规范声明 `THEWAY.md` 与 `FOUNDATION-FREEZE-v1` 契约 | **高 A + 中 B + 少 C** |
| **E5 · `-checks/` 清淤、证明项审计与 12 月 1 日暂停** | 11-29 → 12-01 | 629 / 1,927 | `b7f6c13d07`（161k→39k 清淤）、`2cb6b445c8`（`v1-pause-2026-12-01`）、`6637950c60`（`milestone-1.0-local`） | 清理 4.15 万个 `-checks/` 快照路径；撤下空壳跨层合取；以 `kernel_table.py` 启动编译证明项审计；12 月 1 日暂停 `v1` 拟跑 14 天隔离 spike，却在 **<24 小时后重启主线** | **高 A（减法与诚实自省）+ 高 C（过程归档）** |
| **E6 · Antigravity 蜂群超速冲刺（`HC-TRAIN-1..234`）** | 12-02 → 12-10 02:17 | 1,827 / 3,810 | `2268058c84`（内在因果流）、`dad8371525`（四柱）、`29c35fc1aa`（`UF1`）、`111e870661`（`UF2`）、`98f15004a0`（`PAL1`/`OM1`）、`5798685f87`..`8d0713fc4c`（`DAO1–3`）、`20198ff4cd`（`FRZ1`）、`51a1415c67`（`archive/v1-final`） | 8 天内 234 班自动化合入列车：37 篇论文、139 个外围 Lean 包、真实大模型 GPU 实测、四柱证明图塌缩、`UF1`/`UF2`、`PAL1` 挑战门面、`DAO1–3` 全新 `formal/Dao/` 与 `FRZ1` 认证封版同时爆发 | **极高 A 峰与严重 B/D 膨胀并存** |
| **`v1.0` 切仓** | 12-10 02:17 → 02:45 | 1 / 1 | `018eed87c6`（标签 `v1.0` `c24bc77057`） | `archive/v1-final` 后仅 20 分钟，49,176 文件 / 3.95 GB 骤缩为 **986 文件 / 33.3 MB（-98.0% / -99.16%）** 七入口净根，把 93.5% 独特 Lean 定理名与几乎全部历史研究封入只读标签 | **工程清洁 A / 研究断脉与失忆严重代价（净评 B）** |

---

## 二、E4（11 月 12 日 – 11 月 28 日）：开放组合 `L0`、`v4.30` 统一与立向 `THEWAY.md`

### 1. 起点与原问 `[已核事实]`
11 月 10 日放下「从动力学推伦理」后，研究重心从逐条收集定律转向：**如何把分散的边界、资源、观察与纠错机制放进同一张无二元预设的开放组合图谱里？**

### 2. 关键转折与产出 `[已核事实]`
- **非二元校准与时间转折（11-12 – 11-16）**：Ren 连续提出将「边界自身如何形成」纳入地图（`archive/v1-final:sources/15-codex-theory-conversations/2026-11-16-no-corners-the-interconnected-map.md`），同阶段形成 `TurningInTime`（`TT`）与全图 15 问审计（`FM`，11-22）。
- **11 月 23 日 `L0` 开放组合插层（`989b55870a`、`887735b795`、`77c5d56a07`）**：在审阅极小生成语法（文、合、化与开放跨距组合）后，Ren 于 11 月 23 日 23:32 拍板把「轻量开放接口组合 + 子组件替换定理」直接压缩为 `L0`（`Becoming.OpenComposition`，零公理），插在 `L1`–`L5` 之前，要求最终的 `AlignmentSpine` 原生站在开放组合之上（`archive/v1-final:sources/15-codex-theory-conversations/2026-11-23-open-composition-and-lean-wave.md`）：
  > 「我们体谅可以大，但是代码结构要对，要统一。」
- **11 月 24 日开放入场机制（`190c7e7849`）**：产出 `EncounterEntry.lean`（不查来者姓名、仅凭余量与步数接纳旧规则尚未分辨的新情形），这一构造后来在 12 月 13 日成为切仓后首个被紧急回查复用的归档核心案例（见 [CONTINUITY.zh.md](../../explorations/direction-review-20261216/CONTINUITY.zh.md#before-rebuilding)）。
- **11 月 25–27 日 `FOUNDATION-FREEZE-v1` 契约与 Lean `v4.30.0-rc2` 统一工作区**：
  - `c53aa47160`（11-25）立起 `archive/v1-final:_process/FOUNDATION-FREEZE-v1.md` 与 `-O` 安全校验器 `check_foundation_freeze.py`（105 KB），确立五项硬门槛：六缝对齐闭环（`SeamLoop.lean`）、减法手术（清除 `fun _ : Unit => True` 空壳防火墙）、开放边界与 `EndogenousDetectionRace` Part C 晋升、向下压缩纪律（Rule 9）。
  - `1b27f37819`（11-27）将分散在多套工具链上的工程统一到 **`leanprover/lean4:v4.30.0-rc2` 六层架构**（`L0-kernel`、`L1-discrete`、`L0-universal`、`L2-continuous`、`L3-operator`、`bridges-domain`、`L1-L3-constructive`，记于 `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json`）。
  - 同日 `1c04372a07` 正式落地独立的规范立场文件 [THEWAY.md](../../../THEWAY.md)（初版存档于 `archive/v1-final:_process/history/theway/THEWAY-2026-11-27.md`），将「向〔生〕而行」与形式动力学彻底解耦。
  - `f21f9dcc0c`（11-28）合入 `OpenEndedComposition`、双核（Core Kernel I + II）、`ConstructiveSynthesis` 与首批 24/24 外围包校验收据。

### 3. 阶段得失 `[历史判读]`
- **真收益**：E4 是整个仓库**工程与架构最健康的立骨期**——`Init`-only 零公理核心、六层依赖分层、`THEWAY.md` 规范隔离与 `-O` 安全审计体系都在此成型。
- **暗债**：为了保存每次 Lean 核验的历史收据，`-checks/` 运行快照目录疯狂膨胀，至 11 月 29 日合并前全仓已达 **161,501 个文件**（其中 `.lean`/`.lean.txt` 路径高达 **45,150 个**）。

---

## 三、E5（11 月 29 日 – 12 月 1 日）：清淤、真减法、12 月 1 日暂停与「<24 小时重启」

### 1. 两次目录收缩绝不能混为一谈 `[已核事实]`
据 [HISTORY.zh.md](../../explorations/direction-review-20261216/proof-recovery/HISTORY.zh.md#two) 与 Git 树逐点复核，全仓历史上有两次文件数断崖下跌，性质截然相反：

| 对比维度 | **第一次收缩：11 月 29 日清淤**（`3d1f699886` → `b7f6c13d07`） | **第二次收缩：12 月 10 日切仓**（`51a1415c67` → `018eed87c6`） |
|---|---|---|
| 全仓文件数 | 161,501 → 39,862（-75.3%） | 49,176 → 986（-98.0%） |
| `.lean` + `.lean.txt` 路径 | 45,150 → 3,545 | 4,933 → 126 |
| 去重字节版本 | 8,394 → 2,212 | 3,587 → 126 |
| 独特 `theorem`/`lemma` 名 | **39,792 → 39,082（仅 -1.8%）** | **68,979 → 4,502（骤降 -93.5%）** |
| 实质性质 | **清除重复快照**：消失的 41,615 条 Lean 路径中 **41,480 条**位于 `-checks/` 或 `/checks/` 运行日志目录（连同 4.5 万+ `.log`）；代价是 61 份 `L/deeper/` 摘要收据脱离了原始运行目录 | **实质切除活源码**：整个 `Becoming` 602 核心模块、139 个外围包、`palomar/`、35/37 篇论文与 197/225 个实验目录全部撤出工作树 |

### 2. 11 月 29–30 日：主动改判、撤下跨层合取与证明项审计 `[已核事实]`
- **11 月 29 日主动缩题**：`archive/v1-final:theories/becoming/results/records/open-concern.json`（第 730、733 行）记录了主动收窄 `OpenConcern` 论断、撤回八合一合取总命题的理由（避免把「预先把人写进下一阶段」冒充为关切的内生涌现）。
- **11 月 30 日（全仓历史单日全图提交峰值之一：1,174 条全图 / 325 条首父提交）**：
  - Ren 明确指示撤下只拼接已有定理的**跨层合取外壳**（`archive/v1-final:sources/15-codex-theory-conversations/2026-11-30-retire-the-cross-layer-conjunctions.md`），清理了一批各自重复声明的局部防火墙。
  - `TR-30B` 至 `TR-30P` 密集合入列车收敛；同时启动基于**已编译 Lean 证明项**的自动化依赖审计脚本 `kernel_table.py`（`archive/v1-final:_process/research/2026-10-05-generative-foundation-review/root-foundation/development/kernel-page-2026-11-30/kernel_table.py`），首次用机械证据发现大量零散定理自然塌缩回核心模态/耗散律，而粘合障碍（`P3`）与对角展开（`P4`）在证明图上完全孤立。

### 3. 12 月 1 日的「大转弯未遂」：`v1-pause-2026-12-01` → `milestone-1.0-local` → 次日重启 `[已核事实]`
12 月 1 日发生了全史最耐人寻味的一次方向悬崖与急回转：
1. **午间提议「空白新分支重建」**：面对 745 条记录、6 套互不统一的高层分类与持续漂移的门面文档，Ren 提出核心构想（`archive/v1-final:sources/15-codex-theory-conversations/2026-12-01-a-new-empty-branch-built-the-right-way.md`）：
   > "what if, we leave everything, start a new empty branch, start building using what's from the old branch - do it in the right way without being influenced by the legacy - and over time, move all from the current branch to the new project..."
2. **傍晚探索「超越范式的终极统一」与六方对抗刹停（18:11–18:50）**：Ren 讨论以「5 轴 + 8 情境旋钮的开放丰富动力系统」作为终极山顶（`archive/v1-final:sources/15-codex-theory-conversations/2026-12-01-beyond-paradigm-situationality-and-adversarial-check.md`）。五位 Gemini 4 Neon（XHigh）与一位 Claude Opus 5.5（High）独立评审给出**六票一致反对**：警告把该框架奉为终极山顶正是 Stratum-1 元吸引子陷阱，指出其遗漏概率/博弈/可计算性等主干，建议**暂停 `v1` 主线合入列车，在 `<spike-root>` 运行 14 天可丢弃的隔离试验**。
3. **双标签落地**：18:50:57 打出标签 **`v1-pause-2026-12-01`**（`2cb6b445c8`，42,976 文件 / 3,771.6 MB）；仅 3 小时后的 21:46:46，合入收尾分支并打出 **`milestone-1.0-local`**（`6637950c60`，42,989 文件 / 3,780.5 MB），宣布 Milestone 1.0 本地收口。
4. **为什么不到 24 小时主线就重启了？** 12 月 2 日 17:45，Antigravity 会话认领 `FS1–FS4`（`7d4e75dbc9`）；20:04–20:16，Ren 与 Antigravity 桌面端展开「内在因果流与跨尺度穿透（非二元）」突破对话（`2268058c84`，`archive/v1-final:sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md`），紧接着在 20:11 提出「重叠边界系统何时相争、何时止戈合作」（`OB1`/`OB2`，`f285587fa6`、`e5f1ceb81f`、`7db3a63ef8`），并下令：*"Let's push all the way to the end, the full completion, and make the lean there as well."* 14 天隔离 spike 的克制纪律就此让位于新一轮全速扩张。

---

## 四、E6（12 月 2 日 – 12 月 10 日 02:17）：Antigravity 蜂群超速冲刺（`HC-TRAIN-1..234`）

这是全仓产出密度最高、**真珍珠与结构膨胀同时登顶**的 8 天：**1,827 条首父提交 / 3,810 条全图提交**，12 月 6 日（508 首父）、12 月 7 日（504 首父）、12 月 9 日（323 首父）连续刷新自动化合入记录，由 `HC-TRAIN-1`（12-03 `c8b4ba473f`）一路滚到 **`HC-TRAIN-234`**（12-10 02:17 `51a1415c67`）。

### 1. 真正站得住的学术与工程高地（Tier-A 珍珠） `[已核事实]`
- **证明图减法塌缩成「四柱」（12-07，`dad8371525`）**：结合 `kernel_table.py` 编译证明项跟踪与 `living_lenses.py` 静态导入图，废除并存的 7 套顶层分类，收束为**一动四柱（`P1` 观盲、`P2` 存耗、`P3` 合阻、`P4` 展开）× 正交构造对偶（`ConstructiveSynthesis`）× 双防火墙（`验 ⊭`、`独 ⊭`）**，并证明了两个非平凡统一：（1）经典 TV / 量子迹距离数据处理不等式等价于零供给耗散（`OperationalSpace.DPIAsDissipation.dpi_is_zero_supply_dissipativity`）；（2）优化盲区、`验 ⊭`、`独 ⊭` 全是 `Becoming.Kernel.Modal.Closed.cannot_entail` 在不同纤维上的特例（详见 [how-four-pillars-emerged-from-change/paper-en.md](../../../docs/papers/how-four-pillars-emerged-from-change/paper-en.md)）。
- **逆向必要性与动态切口（12-07 – 12-08，`UF1` `29c35fc1aa`、`UF2` `111e870661` / `f9679674bf`）**：`UnificationFrontiers/RelationalNecessity.lean` 从零 `Becoming` 依赖的中性签名 `AbstractDynamics` 证出 5 条逆向必要性定理与 5 个独立性极小见证；`DynamicCutCore.lean` 形式化 `dc_MovingCut`（`域 <-> 我`），证明单个动态切口同时投射出全部四柱并守住双防火墙。
- **高密度 Mathlib 数学与物理深水区**：在 139 个外围包中，25 个物理/量子/时空包与 13 个统计学习/复杂度包产出多处经源码逐行核验的非平凡解析证明（如 `UmegakiDPI/Core.lean` 有限维 CPTP 通道 Umegaki DPI、`StatisticalLearningBounds/InformationTheoreticCMI.lean` 高斯测度下 Steinke–Zakynthinou CMI 界、`PalatiniVariation.lean` 变分推导度规相容性与非线性爱因斯坦方程、`PowersTypeIIIFactors`、`QuantumUniqueness` 227 条定理、`QuantumOnticFoundations` 145 条定理、`KRWComposition`、`DaoliUCIC`）。
- **真实开源大模型与生态/工具实证**：5 大家族开源权重模型（36 检查点、12 条后训练路径）GPU 实测（`EX1–EX9`、`CONV2`、`EWV1`、`TR2 Stage B`、`LA4 Stage B`），如实保留全部 `DEFEATED` 败绩（含 `EMP1-E3` 人类神经盲测 `0/5 DEFEATED`、`EX7 H3` 3-XOR 奇偶失败、`WE1-PNG` 滞后 `L_act=10` 与探针混叠 `30/30` 崩溃、`EX8-GPU` 自由文本 `20/20` 绕过与预言机墙 `0.000`）；另有无浮点 75 KB `daoli-lrt` WASM 引擎与 `daoli-wasm` 自编译闭环（`stage2 == stage3`）。
- **12 月 9 日 `PAL1` Palomar 极薄外部审计门面（`98f15004a0`、`aed5794cfc`）**：应 Ren 直接要求（`archive/v1-final:sources/15-codex-theory-conversations/2026-12-09-pal1-palomar-challenge-facade-and-provenance-lead.md`），建成 118 行零导入的 `palomar/Challenge.lean`（12 条母定理 + 定义等价比较器 + 2/2 篡改拒收）与古典/原创溯源矩阵 `PROVENANCE{.zh}.md`。

### 2. 同期的剧烈膨胀与暗伤 `[已核事实]`
- **7 天内暴增至 37 篇论文与 139 个外围包**：37 篇论文（`archive/v1-final:papers/CATALOG.json`，分布于 35 个论文目录，其中 `knowing-from-within/` 含 Papers 1–3）中，半数属于**仅配纯合成玩具实验、未经外部同行评审的 Tier 3 工作笔记**（Papers 7–10, 13–14, 20–26, 29–30）。
- **真实的形式前提瑕疵**：如旧版 `Becoming.RuleCapture.ReadsShare`（及初版 `palomar/Challenge.lean`）因缺少 `leR g g' →` 导致规则更新退化为无记忆；部分高层论文存在把模型前提打包为普遍结论的倾向（后于 12 月 14–15 日在 `unified-theory`、`beyond-instrumental-convergence` 中逐条收缩）；`EMP1-E3` 真实神经数据直接以 `0/5 DEFEATED` 击碎了纯合成情感/心智吸引子模型的外推想象。
- **7 套并存分类 + 234 班热点渲染摩擦**：全仓体积回升至 **49,176 文件 / 3,950.0 MB**，根目录堆出 **42 个顶层入口**，文档门面与生成索引严重过载。

### 3. 12 月 9 日终局冲刺：四股力量汇向切仓 `[已核事实]`
12 月 9 日单日内，四条决定次日凌晨切仓命运的指示与工程线同时落库：
1. **`OM1`（03:16–03:55，`5694609b71`）**：Ren 将「自然智慧、AI 对齐方案与走出工具收敛」定为不可拆分的一个整体，并校准「无执宰互镜」去二元回归，升格为 **`Open Mirror / 敞镜`** + **`LIVING-SEED`**（`一体之言`）。
2. **`AF5`（07:39，`archive/v1-final:sources/15-codex-theory-conversations/2026-12-09-af5-alignment-grand-subtraction-and-freeze.md`）**：Ren 明确下令踩刹车做真减法：
   > 「虽然做到 +0 新包，但全仓仍有 137 个外围包、36 篇论文、825 条记录、199 个实验目录……模块与论文的认知负荷已经过载……暂时停止新增对齐定理与新论文。」
3. **`DIR6`（15:50–16:41，`HC-TRAIN-219`，`archive/v1-final:drafts/2026-12-09-dir6-living-wen-lighthouse/LIVING-WEN-OPERATORS-AND-V1-ROADMAP.zh.md`）**：Ren 反感 AI 天天重复「外部真实用户为 0」，明确说明当前唯一焦点是打磨出足够体面的 **`representable v1.0`**——围绕 **「万物皆情境收窄算子」** 汇合四根支柱：**言（`LIVING-SEED`）· 文（自证活文 `WenLi` + 离线浏览器工作台）· 镜（`Open Mirror` CLI/MCP）· 验（真机实证与冻结深井）**。随后 `V1G0`（`HC-TRAIN-222`）与 `V1P1–P3`（`HC-TRAIN-224`）在当晚全部落地。
4. **`DAO1` / `DAO2` / `DAO3` + `FRZ1`（20:17 – 12-10 02:17）**：
   - 20:17–22:49，三条紧挨着的列车（`5798685f87`、`9b8c7b3eb5`、`8d0713fc4c`）新建了**完全独立于 `Becoming` 的 40 文件 `formal/Dao/` 四秩主干**（30 个 `.lean` 文件，24,552 LOC，1,109 条定理/引理，`core-isolated` 仅需 ~7 秒编译）。
   - 12 月 10 日 02:11–02:17，`FRZ1`（`20198ff4cd` / `122edfe3cf`）与 `HC-TRAIN-234`（`51a1415c67`）完成全仓冻结认证快照：**625 闭包 / 602 核心模块、28,638 条定理、40,793 条声明、0 公理、139/139 外围包（0 过期 / 0 篡改）、700 运行时测试、37/37 论文、825 条记录、223 实验目录、176 登记试验**——并于 02:33:28 封存为只读标签 **`archive/v1-final`**（`cfd56a1796`）。

---

## 五、12 月 10 日 `v1.0` 切仓的精确解剖（`51a1415c67` → `018eed87c6`）

### 1. 逐字节与逐目录对照 `[已核事实]`
在 `archive/v1-final` 提交后仅仅 **20 分钟**（2026-12-10 02:37:49 +07:00），提交 `018eed87c6`（标签 `v1.0` `c24bc77057`）执行了「七入口净根切仓」。按 `git ls-tree -r -l -z` 对齐每一枚 Git Blob 哈希：

- **总体缩减**：**49,176 → 986 文件（-98.0%）**；**3,950.0 MB → 33.3 MB（-99.16%）**；顶层条目 **42 → 12**（7 个公开入口 `README.md`、`THEWAY.md`、`docs/`、`formal/`、`wen/`、`mirror/`、`empirical/` + `.gitattributes`、`.github/`、`.gitignore`、`AGENTS.md`）。
- **986 份留存文件的精确来源**：
  - **42 份同路径同字节原样保留**：`formal/` 全部 40 文件 + 顶层配置；
  - **3 份同路径改写**：`README.md`、`THEWAY.md`、`AGENTS.md`/`.gitignore`；
  - **899 份跨目录无损搬迁（Blob 哈希完全一致）**：`daoli-wasm/` → `wen/`（461）、`experiments/` → `empirical/`（417）、`spec/` → `wen/spec/`（11）、`tools/non_sovereign_mirror/` → `mirror/`（9）、`COMMONS.md` → `docs/COMMONS.md`（1）；
  - **42 份切仓新写或重写文件**：含门禁脚本 [cutover_verify.py](../../../wen/scripts/cutover_verify.py)、`docs/{README,KERNEL,LIVING-SEED}`、[TESTS.md](../../../empirical/TESTS.md) / [TESTS.zh.md](../../../empirical/TESTS.zh.md) 归档重指、以及 `mirror/` 与 `wen/web/` 入口适配。

| 资产域 | `archive/v1-final`（`51a1415c67`） | `v1.0` 留存（`018eed87c6`） | 归档撤出内容与去向 |
|---|---|---|---|
| **Lean 形式化** | **4,664** `.lean`（4,933 含 `.lean.txt`；130.1 MB；**68,979** 独特声明名；602 核心 + 139 外围包 + `formal/Dao` 30 + `daoli-wasm` 96 + `palomar` 2） | **126** `.lean`（**4,502** 独特声明名，**-93.5%**）：仅留 `formal/Dao/` 30 份（1,109 定理）+ `wen/` 96 份（5,506 定理） | 全部 602 `Becoming` 核心、全部 139 外围包（含 25 个物理/量子/4D 包与 `UF1`/`UF2`）、全部 `palomar/` 封入 `archive/v1-final` |
| **论文集** | **37 篇论文**（35 目录 + `verify_collection.py` 门禁，260 文件） | **仅 2 个文件**：Paper 27 仅英文版 + Paper 28 仅中文版（双语对照与校验脚本均撤出） | **35/37 篇论文**撤出（含全部 10 篇物理/量子/时空论文、Papers 1–3/5/6/15/19/37）；`refs/salvage/37papers-remediated-20261210` 在切仓 9 小时后才抢救入库 |
| **实证与实验** | **225 实验目录**（15,191 文件，1,375.2 MB），`TESTS.md` 登记 **176 试验** | **28 实验目录**（430 文件，9.6 MB：4 agent、4 neuro/eco、7 LLM、6 mirror、7 synthetic）+ `TESTS{.zh}.md` | **197/225 实验目录**撤出（含渔业、*Tribolium* `UE31b`、酵母、海鸟、`LA2`、`market-generativity`、`agentdojo-evidence-boundary`），`TESTS.md` ~148 行降级为归档文本指针 |
| **《文》与运行时** | `daoli-wasm/`（489）+ `spec/`（14）+ `daoli/` Python 编译器（128） | `wen/`（484 文件，21.7 MB，12 Rust crates + WASM + 浏览器工作台） | `daoli/` Python 语义编译器（128 文件）撤出 |
| **敞镜（Mirror）** | `tools/non_sovereign_mirror/`（18）+ `tools/open_mirror/`（2） | `mirror/`（18 文件，0.6 MB，纯 stdlib CLI/Web/MCP + 5 组测试） | 基本完整保留并独立升格为一级入口 |
| **研究记忆与治理** | `theories/`（3,670）、`_process/`（19,976）、`sources/`（7,416，1.54 GB）、`tools/research/`（143）、`drafts/`（1,469）、`worldbuilding/`（164）、`output/`（114） | `docs/` 仅 **8 个文件**（0.1 MB）；全仓零 `sources/`、零 `theories/`、零 `_process/` | 全部 825 条记录、`theory-graph.json`、`JOINS.md`、`LINEAGE.md`、`PROVENANCE.md`、`atlas_index.py`、以及 2021–2026-12-09 全部 Ren 逐字原话退出活工作树 |

### 2. 切仓时的「脱节与搁浅」现场 `[已核事实]`
- **`v1.0` 自身的 `docs/KERNEL.md` 竟然还指着旧核心**：在 `018eed87c6` 时刻，`v1.0:docs/KERNEL.md` 包含 **19 次 `Becoming.*` 引用、22 次 `archive/v1-final` 指针、0 次 `Dao.*` 引用**——它实质上是 12 月 7 日旧核导读把链接批量改写为归档路径后的产物，直到 12 月 11 日 `f2dc3fe3be` 才真正改写对齐 `formal/Dao`。
- **切仓瞬间搁浅的在途工作（21 个 Dec 10 `refs/salvage/*`）**：`v1.0` 在凌晨 02:37 强行切出后，仍在旧树上运行的并行分支被迫转为抢救引用，包括 5 份旧树工作树快照（`refs/salvage/20261210-pre-v1-{0300,0415,0505,0559,1015}`），以及 11:33（切仓 9 小时后）入库的 **`refs/salvage/37papers-remediated-20261210`**（`add3cf5703`）——其中既包含全套 37 篇论文的诚实分层修订，又包含对 `palomar/Challenge.lean` 与 `Solution.lean` 中 `ReadsShare` 无记忆缺陷的修复！
- **次日 `SPINE-REVIEW.zh.md` 暴露 `formal/Dao/` 的匆促代偿**：12 月 11 日，8 位只读 Opus 与 Codex Astra 联合审阅刚顶替 `Becoming` 成为唯一数学主干的 `formal/Dao/`（[SPINE-REVIEW.zh.md](../../../docs/design/formal-spine-review/SPINE-REVIEW.zh.md)），查明：声明级依赖图呈星形弱连通（284 个连通分量，跨模块仅 5 个）、**29/109 条 `@[refines]` 链接毫无证明路径**、多处拼接合取与重复改名、以及若干陈述反例（如 `Witnesses.twoLakeFishery`、`BREAKTHROUGH.zh.md`「必然涌现四柱」声明、`ONTOLOGY-100.zh.md`）。

---

## 六、切仓净影响评估：真实减负 vs. 失忆与路径依赖

### 1. 不可否认的正面收益（反对虚假怀旧） `[已核事实 + 历史判读]`
1. **彻底卸下 3.92 GB 历史负重与 42 入口失控结构**：清除 1.54 GB 原始对话日志、516 MB 过程看板、159 MB `worldbuilding/`、75 MB PDF 与 2,589 份 `.log`，并通过 [cutover_verify.py](../../../wen/scripts/cutover_verify.py) 立起硬静态门禁（净根布局、隐私 `.gitignore`、密钥扫描、封禁 `V1P*`/`HC-TRAIN-*`/`RTP*`/`PRC*` 等内部代号）。
2. **一刀斩断了 `HC-TRAIN-234` 官僚渲染摩擦与多套冲突分类**：终结了 7 套并存顶层分类的维护泥潭，把未经外部评审的 Tier-3 合成工作笔记撤离首页，并在新 `Dao.Core.Observation.ReadsShare` 中修掉了旧 `Becoming.RuleCapture` 的无记忆缺陷。
3. **交付了真正可独立运行的四件套起点**：7 秒级可编译的 `formal/core-isolated/`、零依赖纯标准库 `mirror/`、自举可运行离线浏览器 `wen/`、以及 28 个最关键的 LLM/Agent/Mirror 实证目录。

### 2. 深远而昂贵的负面代价（失脉、返工税与路径依赖） `[已核事实 + 历史判读]`
1. **高昂的「考古税」与重复发明**：截至 `36e7c10268`，`HEAD` 中竟累积了 **1,050 处 `archive/v1-final` 引用，遍布 145 个文件**（[TESTS.md](../../../empirical/TESTS.md) 170 处、`docs/design/direction-review/` 151 处、`how-four-pillars-emerged-from-change/` 137 处、`operator-fiber-full-picture/` 122 处、`deep-comb-probe/` 103 处、`wenli-4-plus-k-study/` 72 处），另有 **43+ 条切仓后提交**专门用于回查旧证。12 月 13 日后的会话不得不专门编写 [recover.py](../../explorations/direction-review-20261216/proof-recovery/README.zh.md)、`replay.py`、`check_entry_record.sh`、`check_after_loss.sh`，通过 `git show` / `git archive` 拆包到临时目录，才能重编旧版 `EncounterEntry`、`RecursiveSelection`、`CoLexicalization`、`FormationProfileGap` 或重跑归档的 `atlas_index.py`。正如 [CONTINUITY.zh.md](../../explorations/direction-review-20261216/CONTINUITY.zh.md#before-rebuilding) 第 164 行亲口承认：
   > 「上一轮判断低估了散落在旧版本里的成果。连查重本身都已做过。」
2. **多条硬核实质资产被一并切断，且切仓后未能真正重建**：
   - **数学物理 / 量子 / 4D 时空全线断流**：全部 25 个外围物理/量子 Lean 包（含 `UmegakiDPI`、`PalatiniVariation`、`PowersTypeIIIFactors`、`QuantumUniqueness`、`QuantumOnticFoundations`、`MultiObserverNoGo`）与全部 10 篇物理论文消失；`v1.0` 仅留 2 个合成实验夹。12 月 10 日仓促补进 `formal/` 的 `(3+1)D`（`80ecf10fff`）与 `QuantumExactSlice`（`419aee5961`）次日即被 [SPINE-REVIEW.zh.md](../../../docs/design/formal-spine-review/SPINE-REVIEW.zh.md#L51) 查出前者仅是 `d ≤ 3 ∧ 3 ≤ d` 的 `omega`、后者是 87 条声明的孤岛。
   - **逆向必要性与动态切口（`UF1`/`UF2`）刚完工 48 小时即被归档**：导致 `formal/Dao/` 在切仓后反而失去「四柱必要性」的唯一形式证明。
   - **`palomar/` 外部 3 分钟审计门面与 `PROVENANCE.md` 刚按 Ren 要求建成即被丢弃**：外部学者按行业标准三分钟验核核心的入口随之消失。
   - **高水平统计学习/复杂度证明与经典生态实证脱离活树**：`StatisticalLearningBounds`、`KRWComposition`、`DaoliUCIC` 以及渔业/甲虫 `UE31b`/酵母等实证代码全部沦为标签深处的沉睡资产。
3. **制度性失忆催化了 12 月 12–16 日的「局部玩具循环」**：
   - 切仓把 `sources/15-codex-theory-conversations/`（Ren 2021–2026-12-09 全部原话与转向理由）和 `theories/becoming/results/`（旧证明与反例索引）移出工作树。
   - 紧接着 12 月 11 日 `formal/Dao/Core/Unit.lean` 把中心收束为将过程、观察窗与守卫作为既定输入的 `Triple`——如独立读者报告（`refs/salvage/20261212-ready-main-before:docs/design/direction-review/readers/01-history-of-turns.astra.md`）所指，这实质性地把「边界如何生成」换题为「给定边界后的不变核」。
   - 当 GPT Astra 6.3 于 12 月 12 日接管桌面会话时，它既看不见 `archive/v1-final` 中已经走通的高阶 Mathlib 深度证明与 5 家族 GPU 实证，也看不见 11 月 29–30 日早已踩过并主动撤回的空壳陷阱，从而为后续 5 天 `docs/design/direction-review/` 暴涨至 3,275 份 `.lean` 文件的失控埋下了结构性伏笔（详见 [纪元 03 · 切仓后与 Astra 时代](03-post-v1-and-astra-era.zh.md)）。

---

## 七、后续接手者的精准回溯命令

若需从 `archive/v1-final` 或切仓当日抢救点定向提炼 A 级真珍珠（严禁整包盲搬），直接使用以下只读命令：

```sh
# 1. 查阅切仓前 FRZ1 认证快照与 37 篇论文总目
git show archive/v1-final:_process/board/closed/FRZ1.md
git show archive/v1-final:papers/README.md

# 2. 查阅切仓 9 小时后才抢救入库的 37 篇论文修订与 palomar ReadsShare 修复
git show --stat refs/salvage/37papers-remediated-20261210
git show refs/salvage/37papers-remediated-20261210:palomar/Challenge.lean

# 3. 查阅被归档的 Tier-A 数学/物理核心模块与四柱逆向必要性证明
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean | head -n 80
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean | head -n 80
```
