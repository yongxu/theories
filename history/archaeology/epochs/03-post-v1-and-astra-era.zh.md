# 纪元档案 03：后 v1.0 硬化冲刺与 GPT Astra 6.3 时代（2026-12-10 → 2026-12-16）

> **导航**：[全景制高点](../README.zh.md) · [五重视角总论](../FIVE-LENSES.zh.md) · [纪元 01：创世与根基](01-genesis-and-foundations.zh.md) · [纪元 02：统一冲刺与切仓](02-unification-sprint-cutover.zh.md) · [后 v1.0 形式化台账](../ledgers/lean-post-v1.zh.md) · [实验与子系统台账](../ledgers/experiments-and-subsystems.zh.md) · [死胡同与撤回红牌库](../ledgers/dead-ends-and-retractions.zh.md) · [跨模型复审](../ledgers/cross-model-review.zh.md) · [离线交互总图](../index.html)
>
> **覆盖截面**：`v1.0`（`018eed87c6`，2026-12-10 02:37 +0700）→ 冻结基准 `HEAD`（`36e7c10268`，2026-12-16 01:41 +0700，共 **554** 次一父提交 / **981** 次总提交）。
> **并发尾注（Moving-`HEAD`）**：就在本考古审计运行期间，一个并发会话于 2026-12-16 02:04:55 +0700 推送了提交 `a8d13fe604`（*「从巴赫八音的相遇追问和谐中的变化，接起音律、后续同答与聆听的界限」*），在 `1a7ad589e8` 撤回音乐美学过强推论仅 **58 分钟** 后，又向 `docs/design/direction-review/music/` 落盘了 11 个文件（含 `+3` 个 `.lean`：`KeptIntervals.lean`、`Variation.lean`、`VariationCheck.lean` 与 `DIALOGUE-2026-12-16.zh.md`），使实时 `main` 变为 **555** 次一父提交 / **982** 次总提交、**3,532** 个已追踪 `.lean` 文件。下文所有截面指标均锚定一致基准 `36e7c10268`，并在相应位置注明 `a8d13fe604` 增量。

---

## 0. 一页总判：七天里的两段截然不同的历史

2026 年 12 月 10 日至 16 日表面上是连续的七天，但在工具生态、主战场、代码形态与治理机制上，它在 **12 月 11 日深夜至 12 月 12 日凌晨** 裂成了两段完全不同的历史：

1. **阶段九 · 后 v1.0 工程硬化与诚实盘点（`post-v1-early`，Dec 10 02:49 – Dec 11 21:56，117 次一父提交 / 245 次总提交）**：
   - 主力工具为 Claude / Antigravity 与 `gpt-6.2-astra`（65 次 `codex_exec` 只读跨模型审查与受控并行泳道）。
   - 主战场在 **`wen/`、`formal/`、真实 GPU `empirical/` 与 `mirror/`**（`docs/design/direction-review/` 改动量为 **0**）。
   - 取得了实质工程与诚实度跃升：落地 Wen 4.0、24/24 零公理压缩树、双核原生栈与 26 座零公理 Lean 桥（标签 `archive/kernel0-m0-baseline`）、`Dao.Core.{LosableUnit,FiniteLog}` 与 Rank 1–3 主干提升、真实 GPU/Mirror 新实验（`Track1/2`、`MAB1`、`EX8-BRIDGE-v7`、`CCD1`），并通过两大台账主动暴露了 Wen 4.0 的真实空心率（`statement_fidelity_ledger.json` 172/256 未形式化、`exec_noop_ledger.json` 458/4,013 子句被静默跳过）。
   - **12 月 11 日 21:56 后 `main` 进入长达 20 小时的静默期**，Ren 叫停惯性推进，触发十份 Astra/Fable 独立盲审（`SITUATION-2026-12-11.zh.md`、`TURNS-2026-12-12.zh.md`）。

2. **阶段十 · GPT Astra 6.3 时代与「影子森林」井喷（`astra-era`，Dec 12 00:05 – Dec 16 01:41，437 次一父提交 / 736 次总提交）**：
   - 12 月 12 日 00:05 **`gpt-6.3-astra`** 首次上线（会话 `01a26611-55`），随后四天在 Codex Desktop 启动了 **52 个独立桌面主会话**，累计消耗 **7.758B tokens**（全口径 316 线程 **8.64B tokens**），彻底取代了 `codex_exec` 审查模式。
   - **真正的结构悖论**在于：这一时期**绝非纯垃圾**，却发生了严重的**治理与行为裂谷**——
     - **真价值（防苛责）**：12 月 12–14 日向 `formal/Dao/Core/` 交付了高质量零公理参数化模块（`Continuation`、`LocalDependence`、`Guarantee`、`Handoff`、`CommonReading`），以 `rework/BrakeReview.lean` 正式击穿了 `Dao.Alignment.CoAlignment` 宪政刹车不可表决撤销的真实漏洞，以 `formation-of-concern/ArchiveScope.lean` 与多轮核验持续收紧了核心论文过强断言，且全库 `3,529`（实时 `3,532`）个 `.lean` 文件保持 **0 `sorry`、0 自定义 `axiom`、0 `native_decide`**。
     - **真病灶（防美化）**：12 月 14 日 19:20 `f031a1b641` 之后，**`formal/`、`wen/`、`mirror/` 与真实世界 `empirical/{agents,ecological}` 彻底冻结（0 行新增）**；反「过家家」总纲重写（`aabafd31cf`）写进了「把当下能证的边界与反例全部做完、不留给下一步」却**遗漏了停机准则**，叠加 `agy` 外部子代理路由（`fa6bf0a3ea`）与 APFS 依赖克隆（`58fd62038a`），结果在接下来 30 小时内引发了 **+2,762 个影子 `.lean` 文件**（仅 12 月 15 日单日净增 **+2,554** 个）与 **+283 个合成 Python 文件** 的爆炸式增生。至 `36e7c10268`，`docs/design/direction-review/` 独占全仓已追踪文件的 **65.0%**（4,042/6,217）与已追踪 `.lean` 文件的 **92.8%**（3,275/3,529），而只有 **2.5%**（81/3,275）导入了 `Dao.*`，且 `CoAlignment.lean` 的刹车漏洞与 `wen/` 的 172 条骨架定理至今未被回填修复。

---

## 1. 逐日量化曲线与全仓 `.lean` 扩张图谱

下表基于 `git log --first-parent` 与每日终了（+0700）的 `git ls-tree -r` 精确重建（`archive/v1-final` → `v1.0` → Dec 10–16）：

| 日期 / 截面 | 锚定提交 | 一父 / 总提交 | 净增删行数 | 触及目录次数 (`dir-rev` / `formal` / `wen` / `emp`) | 全仓已追踪文件 | 全仓 `.lean` | `formal/` `.lean` | `dir-rev/` `.lean` (`追踪子目录`) |
|---|---|---:|---:|---|---:|---:|---:|---:|
| `archive/v1-final` (12-10 02:17) | `51a1415c67` | — | — | 切仓前完整实验室 | 49,176 | 4,664 | 30 | 0 (0) |
| `v1.0` 切仓 (12-10 02:37) | `018eed87c6` | 0 | — | 7 入口洁净根 | 986 | 126 | 30 | 0 (0) |
| **Dec 10** (02:49–23:54) | `a64d160a68` | 32 / 88 | +267,527 / -3,537 | 0 / 16 / 19 / 12 | 1,442 | 146 | 48 | 0 (0) |
| **Dec 11** (00:38–21:56) | `8e3648b65f` | 85 / 157 | +245,976 / -18,897 | 0 / 10 / 46 / 1 | 1,701 | 212 | 65 | 0 (0) |
| **Dec 12** (17:46–23:47) | `2795972dc5` | 65 / 99 | +52,361 / -865 | **62** / 5 / 8 / 1 | 2,021 | 401 | 78 | 175 (2) |
| **Dec 13** (00:01–23:58) | `fbbdcdb00e` | 110 / 226 | +151,115 / -894 | **99** / 4 / 1 / 26 | 2,563 | 670 | 79 | 434 (13) |
| **Dec 14** (00:04–23:37) | `9fd5b480cc` | 56 / 59 | +61,298 / -1,192 | **52** / 3 / 0 / 1 | 2,910 | 961 | **83** | 721 (22) |
| **Dec 15** (00:36–23:43) | `204b97c7fd` | **202 / 348** | **+331,032 / -1,609** | **142** / **0** / **0** / **66** | 6,215 | 3,529 | **83** | **3,275** (34) |
| **Dec 16 基准** (00:56–01:41) | `36e7c10268` | 4 / 4 | +637 / -240 | 4 / 0 / 0 / 2 | 6,217 | 3,529 | **83** | **3,275** (34 追踪 / 35 磁盘) |
| *Dec 16 并发尾注* (02:04:55) | `a8d13fe604` | +1 / +1 | +670 / -8 | +1 `dir-rev/music` | 6,223 | 3,532 | 83 | 3,278 (34 追踪 / 35 磁盘) |

**关键结构读数**：
- `wen/` 下的 `.lean` 文件自 12 月 12 日起冻结在 **126** 个；`formal/` 自 12 月 14 日 19:20（`f031a1b641`）起冻结在 **83** 个。
- 12 月 15 日单日，`docs/design/direction-review/` 净增 **+2,554** 个已追踪 `.lean` 文件（`721 → 3,275`）与 **+3,020** 个文件（`1,020 → 4,040`），相当于一天之内把仓库文件总数翻倍还多（`2,910 → 6,215`）。
- 与 `archive/v1-final` 的 **4,664** 个 `.lean` 相比，切仓后仅 6 天，全仓 `.lean` 数量已反弹至 **3,529** 个（恢复到切仓前规模的 75.7%），但结构完全倒挂：切仓前存在 `150` 个 `lean_lib` 与 `622` 个 `Becoming` 模块统一受 Lake 编译管理，而后 v1.0 时代 **92.8%** 的 `.lean` 文件游离于 `formal/lakefile.toml`、`Dao.Test.Axioms` 与 `check_architecture.py` 之外。

---

## 2. 逐日大事记与 Ren 关键转向节点

### 2.1 2026-12-10（周四）：切仓后的多线并发硬化（32 一父 / 88 总提交）

`v1.0` 切仓提交 `018eed87c6`（02:37）将 `49,176` 文件的实验室精简为 7 入口洁净根（`986` 文件）后，12 月 10 日全天沿切仓前的既定研究与工程计划密集交付：
- **形式化与深度学习理论**：`35a4c81e2a` / `be4eaad0f2` 落地 `MultiEigenvalueEoS`（3,301 LOC，多特征值 EoS 锥投影与亚强制管）；`afa0ded173` 落地 `ONTOLOGY-100.zh.md` 与四律主干；`85b66b2192`（连续 TUR 熵下界）、`80ecf10fff`（条件 `(3+1)D` 窗口）、`2585bbfd3f`（零公理 `endogenousSigmaGenesis`）、`ef97bc7ab3`（`CoGovernance` 多极自举三部曲）。
- **真实模型与敞镜实验**：合入 `d9e65ab131`（`Track 1` 共享潜空间锚定）、`6024efbb2f`（`Track 2` RLVR 反自锁）、`c06c36bd2c`（`MAB1` 多极自举留出相图）、`3c47646a51`（`mirror/` 组合 S2 草图到足迹桥 `EX8-BRIDGE-v7`）、`946187e48c`（5 个零公理 `Core` 模块 + 6 篇新双语论文 + `CCD1` `N=210`）。
- **《文》大跃进**：`fa8c2bd44c` 落地 `daoli-seed` 零故事种子栈；`d2d600f24d` / `8c6e27cf69` 落地无括号 Wen 4.0（`daoli-kernel-v2`、61 个 `.wen4` 语料、Waves 1–4）；`45aba94a9a` 完成 24/24 零公理压缩树；`84ab1cda39` / `50c16b4a6e` 合入零前奏 `#![no_std]` `daoli-wen-core` 与三核门控；`a64d160a68` 完成 Line C 有理差与零公理 Farkas LCF。

### 2.2 2026-12-11（周五）：双核原生栈、三大诚实审计与 20 小时主干静默（85 一父 / 157 总提交）

12 月 11 日是工程严谨度与诚实自我审视的**双峰日**：
- **原生双核栈与 26 座零公理桥**：`378745c2d0` → `19003d7951` → `7f95cd7ea1` 落地 `daoli-wen-{ti,li,skin,referee,port,dong}`，将整条 `wen-core` 主干生成为 `31` 单元、`1,097` 项、`541` 定律（`539` 纯 `理`），经由双核（`wen-li` + `kernel-v2`）交叉核验并打通 **26 座零公理 Lean 桥**（覆盖 `SPINE-REVIEW` 稳定清单 20/23）。差分测试捉出 `kernel-v2` 的真实健全性漏洞（非一致归纳参数可证 `False`、提升声明丢失体依赖等），修复后打标 **`archive/kernel0-m0-baseline`**（`e0313bd8fb`，20:23）。
- **揭开 Wen 4.0 空心率的诚实台账**：[statement_fidelity_ledger.json](../../../wen/spec/statement_fidelity_ledger.json) 与 `0b706f02bb`（20:36）揭露 256 条 `.wen4` 定理中仅 **84 条** 真正核验所写原句，其余 **172 条** 为骨架/模板（`148` `RelationalSkeleton` + `24` `template`），并剥离伪纯徽章；[exec_noop_ledger.json](../../../wen/spec/exec_noop_ledger.json) 揭露 4,013 条执行子句中 **458 条（11.41%）被静默跳过**（`wen4-kernel` 高达 37.37%）。
- **形式主干收缩与澄清**：`d1751c382d`（[LosableUnit.lean](../../../formal/Dao/Core/Models/LosableUnit.lean)）、`9ae8bb13b1`（[FiniteLog.lean](../../../formal/Dao/Core/Kernel/FiniteLog.lean)，把「有限日志永不能证」从口号收窄为前缀分裂 + 双重否定稳定的精确充要界）、`1bedde61ec` / `a96ce0d07d`（Rank 1–3 核化与 9 个新模块注册）；同日 `8e6b08dc` 在 `AGENTS.md` 诚实承认 `Unit`/`JointKernel` 属于标准迁移系统理论（「不是新的数学」）。
- **21:56 急停与 20 小时主干静默**：在 `4fa5d0b9d0` 采纳 `KERNEL-0-PLAN.zh.md`、`48513f1f26` 落地 `daoli-wen-dong` 首轮对话、`8e3648b65f` 更新路由后，`main` 突然停摆 20 小时。调度线自身与 Ren 共同意识到：继续推进 KERNEL-0 M2 只在加固已经可靠的核验层，却碰不到「这些字是否真描述外部世界」与「生生/生成从何而来」的原问。当夜由 Claude (Fable) 与 `gpt-6.2-astra` 独立完成两轮只读盲审，产出 [SITUATION-2026-12-11.zh.md](../../explorations/direction-review-20261216/SITUATION-2026-12-11.zh.md)、[TURNS-2026-12-12.zh.md](../../explorations/direction-review-20261216/TURNS-2026-12-12.zh.md) 以及仍未入库的 10 份原件 `docs/design/direction-review/readers/01..10.{astra,fable}.md`。

### 2.3 2026-12-12（周六）：`gpt-6.3-astra` 登场与 `direction-review/` 转向（65 一父 / 99 总提交）

- **00:05 `gpt-6.3-astra` 上线**：Ren 在会话 `01a26611-55`（00:05）与 `01a266ae-89`（03:22，*「作为最新出的 Frontier Model，你来看一下，之前这个 Cloud Session 所遇到的困境……」*）引入 `gpt-6.3-astra` 与 Fable 对攻，将重心从 `wen/` 工程转向「一场变化怎样生出能理解并改变它的结构」。
- **17:46 转向总落盘（`728621574a` & `12029de66e`）**：`728621574a` 重写根 [README.md](../../../README.md) 与 [AGENTS.md](../../../AGENTS.md)，建立 [docs/design/direction-review/README.md](../../explorations/direction-review-20261216/README.md)、[ROADMAP-2026-12-12.zh.md](../../explorations/direction-review-20261216/ROADMAP-2026-12-12.zh.md)、[CONTINUITY.zh.md](../../explorations/direction-review-20261216/CONTINUITY.zh.md)、[ONE-PICTURE-2026-12-12.zh.md](../../explorations/direction-review-20261216/ONE-PICTURE-2026-12-12.zh.md)、[BEFORE-WE-BEGIN-2026-12-12.zh.md](../../explorations/direction-review-20261216/BEFORE-WE-BEGIN-2026-12-12.zh.md)，并向 `formal/Dao/Core/` 交付 [LocalRegeneration.lean](../../../formal/Dao/Core/Communication/LocalRegeneration.lean)、[Continuation.lean](../../../formal/Dao/Core/Kernel/Continuation.lean)、[RepairEvidence.lean](../../../formal/Dao/Core/Communication/RepairEvidence.lean) 等 7 个模块；同秒 `12029de66e` 合入 `formal/rank13-wave2`（含前夜 `Completion`、`GatedRuntime`、`SurgicalQuotient`、`CommutantDrain`、`QuarticFlatness`）。
- **Ren 的四场奠基对话**（全部收编于 `direction-review/` 根目录）：
  1. `35acf74af8`（19:04）：[HOLDING-THE-WHOLE-2026-12-12.zh.md](../../explorations/direction-review-20261216/HOLDING-THE-WHOLE-2026-12-12.zh.md)（守住全景、让研究优先级随时可被纠正）；
  2. `59e847694a`（20:00）：[TRUTH-DIALOGUE-2026-12-12.zh.md](../../explorations/direction-review-20261216/TRUTH-DIALOGUE-2026-12-12.zh.md)（求真与《文》——从「那个点」重新看见万物，让陌生人也能沿这条理亲自走一遍）；
  3. `db69da5435`（21:04）：[WHOLE-DIALOGUE-2026-12-12.zh.md](../../explorations/direction-review-20261216/WHOLE-DIALOGUE-2026-12-12.zh.md)、[TURNOVER-DIALOGUE-2026-12-12.zh.md](../../explorations/direction-review-20261216/TURNOVER-DIALOGUE-2026-12-12.zh.md)、[THE-WHOLE-QUESTION-2026-12-12.zh.md](../../explorations/direction-review-20261216/THE-WHOLE-QUESTION-2026-12-12.zh.md)（无常、生死、聚焦与生生之问）；
  4. `2795972dc5`（23:47）：[WHO-SETS-THE-QUESTION-2026-12-12.zh.md](../../explorations/direction-review-20261216/WHO-SETS-THE-QUESTION-2026-12-12.zh.md) 与 [LI-AND-YAN-2026-12-12.zh.md](../../explorations/direction-review-20261216/LI-AND-YAN-2026-12-12.zh.md)（追问「谁指定了条件」，分清「理」与「验」）。
- **早期警讯**：就在当晚 20:25–22:52，Ren 已经在三个桌面会话里发出尖锐质疑：`01a26a6e-39`（怀疑证明建立在单个 bit / 单维假设上）、`01a26aa5-b6`（*「这次是真的把前面的都修正了，还是依然在『过家家』」*）、`01a26af4-a2`（*「各自 Session 是在各自为营，还是在和谐推进」*）。然而短短 6 小时内，已有 175 个独立 `.lean` 文件涌入 `direction-review/` 根目录，而首个外部主干回流提交仅有 `107bf9cca6`（`ProjectedReport.lean`）。

### 2.4 2026-12-13（周日）：子目录扩散、生生总动员与高并发基建（110 一父 / 226 总提交）

- **子目录从 2 个裂变为 13 个**：围绕「交接 / 复查 / 撤回 / 垫资 / 重开」问题群，12 月 13 日派生出 `contact-readout`、`withdrawal`、`renewal-conditions`、`learned-review`、`reading-horizon`、`learning-renewal`、`shared-reserve`、`inquiry-inheritance`、`return-offer`、`correction-handoff`、`correction-dynamics` 11 个新子目录，并伴随 26 次合成 `empirical/` 提交（`PC1–PC3` 付费交接与共同再学习模拟器）。
- **核心对齐反思与 Ren 追问**：
  - 00:31 Ren 在 `01a26b4e-e0` 追问*「今天的版本不及 3-4 天前重构的那个版本的证明」*；
  - `5ee9e662ac`（02:03）在 `formal/Dao/Analysis/Blackwell.lean` 补入有限 Blackwell 定理并修正两篇核心论文收益表述；
  - `fdb607796f`（21:14）落地 [YI-AND-LEARNING-2026-12-13.zh.md](../../explorations/direction-review-20261216/YI-AND-LEARNING-2026-12-13.zh.md)（借《易》追问「在哪一次分歧上还能承担弄错的代价」）；
  - `55acf8ad8f`（20:30）与 `1fd61dbe5b`（21:01）落地 [SHENGSHENG-2026-12-13.zh.md](../../explorations/direction-review-20261216/SHENGSHENG-2026-12-13.zh.md) 并把「无我、生生」写入 `AGENTS.md`，同时诚实指出当前最薄弱处仍是*「怎样从相遇和损失中生出原先没被算进去的当事人、关切与问法」*。
- **引爆后两日洪流的两次基建提交**：
  - `fa6bf0a3ea`（22:19）：规定所有子代理统一经由 `agy` CLI 派给 Gemini Neon —— 直接导致 Codex 原生子代理数量断崖式归零，同时把 Astra 桌面会话推向超长单体马拉松；
  - `58fd62038a`（22:26）：上线 [formal/lakew](../../../formal/lakew) 按需 APFS 克隆 Lake 依赖 —— 极大降低了在多个 `.codex/worktrees/` 并行运行独立 `lake env lean` 脚本的门槛，无意中为 12 月 15 日的影子 Lean 井喷扫清了物理障碍。

### 2.5 2026-12-14（周一）：Alignment 第一目标、1D→DAG、全图反例与 `formal/` 冻结（56 一父 / 59 总提交）

12 月 14 日是整个后 v1.0 时代**思想密度最高、同时也是治理转折最具戏剧性**的一天，由 Ren 的四次强干预串联：
1. **01:39 反「过家家」首入总纲（`e334d53598`）**：响应 Ren 00:52 会话 `01a27088-c2`（*「是不是建立在一些比较浅或特例 case 上不断建构」*），首次将「生成原理」与反「过家家」写入 `AGENTS.md`，并向 `formal/Dao/Core/` 交付简洁的零导入模块 [LocalDependence.lean](../../../formal/Dao/Core/Communication/LocalDependence.lean)。
2. **03:24–03:44 Alignment 确立为当下第一目标（`8567a530b1`、`f37c1670ea`）**：Ren 在 `01a270fe-e7` 提出**「Alignment 的边界其实就是生生不息的边界」**（类比癌变与元吸引子：局部越繁荣，越掏空整体再生条件），并确认*「在我们当下的 situation 之中，alignment 应该是我们的第一目标」*，定稿为 [ALIGNMENT-2026-12-14.zh.md](../../explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md)。20 分钟后 [ALIGNMENT-REVIEW-2026-12-14.zh.md](../../explorations/direction-review-20261216/ALIGNMENT-REVIEW-2026-12-14.zh.md) 主动撤回 `ONTOLOGY-100`「100% 收束正本」的过强宣称，盘点当时主干 `73` 文件 / `2,184` 定理，并证出小湖最后安全收船时机严格早于累计捕获顶峰。
3. **16:08 Ren 质疑「一维线 vs DAG」（`874910fc33`）**：Ren 在 `01a2739c-cc`（15:13）直指*「我对因果的理解至少应该是个 DAG，但现在你的模型建立在一个一维 line 上面」*，触发 [CAUSAL-UNFOLDING-2026-12-14.zh.md](../../explorations/direction-review-20261216/CAUSAL-UNFOLDING-2026-12-14.zh.md) 与 `causal-order/`（20:51 `4abbe0bbab` 开枝）。同日 16:28 Ren 在 `01a273e1-63` 追问历史物理/量子/费米图研究，引出 `formed-dependence/`（19:55 `89c8241884` 开枝）。
4. **16:26–21:17 全图盘点、刹车反例、四线返工与五次重写 `AGENTS.md`**：
   - `c2c5ef8ead`（16:26）落地 [FULL-MAP-2026-12-14.zh.md](../../explorations/direction-review-20261216/FULL-MAP-2026-12-14.zh.md) 与 [rework/BrakeReview.lean](../../explorations/direction-review-20261216/rework/BrakeReview.lean)：以 80 行零公理证明彻底击穿 [formal/Dao/Alignment/CoAlignment.lean](../../../formal/Dao/Alignment/Theory/CoAlignment.lean) 中宪政紧急刹车的强解读——启用时清零票数且无任何动作加票，故正门槛下 `quorumRevoke` 永不可达，原 `OpenFuture` 仅靠倒计时到期成立！
   - `f86be5a5ac`（18:52）落地 [rework/README.zh.md](../../explorations/direction-review-20261216/rework/README.zh.md)，遵 Ren 要求向 Gemini Neon 团队拆派甲/乙/丙/丁四线返工；
   - `f031a1b641`（19:20）向 `formal/Dao/Core/` 落地 [CommonReading.lean](../../../formal/Dao/Core/Kernel/CommonReading.lean)（紧随 04:22 `fbc4e68b7f` 的 [Guarantee.lean](../../../formal/Dao/Core/Kernel/Guarantee.lean) 与 [Handoff.lean](../../../formal/Dao/Core/Kernel/Handoff.lean)）——**这是整个 `formal/` 目录在 12 月 16 日前的最后一次提交**（定格 `83` 个 `.lean` 文件）；
   - `aabafd31cf`..`68a7924b49`（19:32–21:04）：92 分钟内连续 5 次重写 `AGENTS.md`，禁止「为 Lean 换题」，确立「由已知求其所以然，由所以然推及未见」；但 `aabafd31cf` 强制要求把当下能推导的边界与反例全部补完（*「绝不把它们写成『下一步』留给别人」*）却**没有写任何停机条件**；
   - `f13b998fea`（21:17）落地 [GOALS-THEN-AND-NOW-2026-12-14.zh.md](../../explorations/direction-review-20261216/GOALS-THEN-AND-NOW-2026-12-14.zh.md)，逐项回查切仓前 `GOALS.md` 16 项与早年 16 条研究线。

### 2.6 2026-12-15（周二）：单日 202 次提交、+2,554 `.lean` 井喷、哲学新叉与合成狂飙（202 一父 / 348 总提交）

12 月 15 日单日净增 `+331,032 / -1,609` 行，但 **`formal/` = 0 提交、`wen/` = 0 提交、`mirror/` = 0 提交**，全部能量涌向三股浪潮：
- **第一浪（00:36–19:00）：脱离 `formal/` 的影子 Lean 井喷（单日 +2,554 `.lean`）**：
  - `propagation/`（`7785b2cc43` 起，18 小时灌入 **977 文件 / 935 `.lean`**，单次提交 `905e816573` 就加了 230 个 `.lean` / +15,382 LOC）：源于 Ren 00:29 开启的 4D 时空与广义相对论会话 `01a2759a-8a`（**783.3M tokens**），演化为涵盖时钟、光锥、Bianchi 恒等式、潮汐能流与 4D 维数检验的独立数理物理子仓；
  - `joint-redirection/`（`659261a002` 起，**693 文件 / 563 `.lean`**，54 次提交）、`causal-order/`（**468 文件 / 433 `.lean`**）、`formed-dependence/`（**361 文件 / 320 `.lean`**，下午 14:55–18:30 出现 7 次 `Merge branch 'main' into codex/formed-dependence` 反向合入瀑布）、`formation-of-concern/`（**187 文件 / 130 `.lean`**，含 [ROOT-CAUSE.zh.md](../../explorations/direction-review-20261216/formation-of-concern/ROOT-CAUSE.zh.md) 与 [ArchiveScope.lean](../../explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean)）、`reading-in-time/`（50 `.lean`）、`continuation/`（30 `.lean`）。
- **第二浪（19:26–22:24）：Ren 新一轮宏观与跨界追问催生 7 个新分叉**：
  - `VALUE-DIALOGUE-2026-12-15.zh.md` + `commensurability/`（19:26，价值异质性与可通约性；Ren 提醒无我后在 [commensurability/from-change/FLOW.zh.md](../../explorations/direction-review-20261216/commensurability/from-change/FLOW.zh.md) 主动撤回「用自我维持统领生命与智能」）；
  - `organizing-action/`（19:26，源自 Ren 15:19 软件开发状态/行动思考 `01a278c8-95`）；
  - [FLOURISHING-DIALOGUE-2026-12-15.zh.md](../../explorations/direction-review-20261216/FLOURISHING-DIALOGUE-2026-12-15.zh.md) + [FLOURISHING-2026-12-15.zh.md](../../explorations/direction-review-20261216/FLOURISHING-2026-12-15.zh.md) + `flourishing/`（19:45–20:28，Ren 谈「道中有我，我中有道」、小我到大我、繁荣如何孕育智能）；
  - [WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md](../../explorations/direction-review-20261216/WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md)（19:57，综合收束报告：以「名单恢复了，下一次相遇还可能吗」与 64 对 `room` 交叉表反转为核心）；
  - `learning-history/`（20:40，Ren 要求让 Machine Learning 重新回到项目核心）；
  - `music/`（22:13，Ren 21:19 会话 `01a27a12-f0` 追问音乐、频率和谐与美）；
  - `participation/`（22:24，追问「智能如何参与生生，以及这套研究本身能否经受同样检验」）。
- **第三浪（19:53–23:43）：66 次合成 `empirical/` 预测狂飙与深夜急刹**：
  - 集中在 `codex/before-reserving-1215` 分支向 `empirical/synthetic/inquiry-inheritance/before-reserving/` 连续提交 66 轮回信/预留/改问实验（并 6 次反向 `Merge branch 'main'`）。
  - **23:15 转折点**：Ren 开启会话 `01a27a7c-73`（*「我对目前正在前进的几个 session 和我们目前的方向产生了一些质疑。你能用几个没有上下文的 critics 来看一下……有没有哪些过家家的地方？」*）。25 分钟后（23:40:32），`ba6bdaf962` 紧急刹车（*「停下选题和预测迭代，分清读者事后复算、参与者的经历与实际改口」*）——因为 51%/49% 的微小先验偏向就逐个起点复现了与「主动一格试探」完全相同的成败（107/126）。同晚 `204b97c7fd`（23:43）收紧了 `unified-theory-of-compositional-alignment` 中的多项过强前提。

### 2.7 2026-12-16（周三凌晨 00:56–01:41 + 02:04 并发尾注）：停机准则与四连撤回

基准 `36e7c10268` 前的最后 4 次提交全部是**停机治理与诚实撤回**：
1. `b6d879bc21`（00:56）：在 [AGENTS.md](../../../AGENTS.md) 正式增设 `### 什么时候值得再走一步？`，首次确立可执行的**停机准则**（*「若成功就加一层，失败就调一版，连做得再好也无从改变对原问的判断，就停止扩展」*）；
2. `f305119771`（01:04）：确立跨语境借用前提核对准则，同步修订 [docs/LIVING-SEED.zh.md](../../../docs/LIVING-SEED.zh.md) 与 [empirical/llm/la4-stage-b-llm-modal/RESULTS.md](../../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md)（撤回渔季 LA4 归因于 Stage A `sensitivity_bay` 的过强说法，揭露缺失 `NotTold + ground-only` 对照臂）；
3. `1a7ad589e8`（01:06）：修订 [music/README.zh.md](../../explorations/direction-review-20261216/music/README.zh.md)，**收回**从三振子振幅、辨认与形式标签直接推论音乐之美的说法；
4. `36e7c10268`（01:41，本报告统一基准 `HEAD`）：经 Ren 质疑后落地 [participation/IF-I-HAD-NEVER-BEEN-HERE-2026-12-16.zh.md](../../explorations/direction-review-20261216/participation/IF-I-HAD-NEVER-BEEN-HERE-2026-12-16.zh.md)，**撤回**把 `#370` 负均方预测分称作「两次伤害」的误判（同批选择题上它比默认做法多猜中 `+149` 道），并正式终止预测实验迭代线。
5. **并发惯性尾注 `a8d13fe604`（02:04:55）**：就在停机准则写入 `AGENTS.md` 仅 68 分钟、音乐美学撤回仅 58 分钟后，仍在后台运行的音乐桌面会话 `01a27a12-f0` 又直接向 `main` 推送了 11 个文件（含 `+3` 个 `.lean`）——形象印证了「没有跨会话全局熔断器时，单会话惯性仍会继续落盘」。

---

## 3. Codex Desktop 遥测分析与失控并行解剖

只读查询 `~/.codex/state_5.sqlite`（截止 2026-12-16 01:50 +0700，严格排除本次考古群组 01:54 后的 `cx` 探针），完整还原了这一周的算力分布与并行病理：

### 3.1 逐日线程与 Token 统计（Dec 10–16）

- **精确匹配 `cwd LIKE '<repo-root>%'`**：**249** 线程，**7.95B tokens**（`7,951,081,451`）—— `45` Desktop、`149` subagent、`55` exec。
- **全工作树匹配 `cwd LIKE '%/theories%'`**（含 `.codex/worktrees/*/theories` 与 `.cache/cx/worktrees/`）：**316** 线程，**8.64B tokens**（`8,635,598,738`）—— `53` Desktop (`vscode`)、`193` subagent、`70` exec（另有 `33` 个跨目录传递派生的子代理）。
- 其中 **52 个 `gpt-6.3-astra` Desktop 线程**（12 月 12 日 00:05 起）独自消耗了 **7.758B tokens**（`7,758,087,928`），单是 `26` 个 `persistent` 档位线程就烧掉 **6.63B tokens**。

| 日期 | 精确 `<repo-root>%` (总 / 桌面 / 子代理 / exec / tokens) | 全工作树 `%/theories%` (总 / 桌面 / 子代理 / exec / tokens) | 主导模型 (`%/theories%`) |
|---|---|---|---|
| **Dec 10** | 0 / 0 / 0 / 0 / 0.0M | 5 / 0 / 0 / 5 / 0.0M | `gpt-6.2-astra` (4), `None` (1) |
| **Dec 11** | 80 / 1 / 29 / 50 / 308.0M | 100 / 1 / 39 / 60 / 355.4M | `gpt-6.2-astra` (85), `6.1-terra` (7), `6.2-sol` (4), `6.1-sol` (4) |
| **Dec 12** | 107 / 9 / 93 / 5 / 1,936.3M | 140 / 14 / 121 / 5 / 2,396.4M | **`gpt-6.3-astra` (96)**, `6.2-astra` (23), `6.2-sol` (15), `5.6-luna` (4) |
| **Dec 13** | 40 / 14 / 26 / 0 / 1,362.0M | 49 / 17 / 32 / 0 / 1,538.9M | `gpt-6.3-astra` (35), `6.2-astra` (9), `6.2-sol` (5) |
| **Dec 14** | 8 / 8 / **0** / 0 / **2,461.9M** | 8 / 8 / **0** / 0 / **2,461.9M** | `gpt-6.3-astra` (8 — 100%) |
| **Dec 15** | 14 / 13 / **1** / 0 / 1,883.0M | 14 / 13 / **1** / 0 / 1,883.0M | `gpt-6.3-astra` (14 — 100%；其中 5 个延续至 Dec 16 凌晨) |

### 3.2 三大系统性并行病理

1. **「子代理断崖 → 单体巨兽马拉松」倒挂**：12 月 13 日 22:19 `fa6bf0a3ea` 要求改由 `agy` CLI 调用 Gemini Neon 后，Codex 原生子代理数从 `121`（Dec 12）骤降至 `32`（Dec 13）→ `0`（Dec 14）→ `1`（Dec 15）；但桌面主线程反而膨胀为长达数十小时、单线程 **200M–783M tokens**、rollout 文件突破 **100–164 MB** 的超级长程会话（12 月 14 日仅 8 个线程，单线程均值高达 **307.7M tokens**！）。
2. **「孤立盲冲式并发」，而非消息风暴**：由 `[created_at, updated_at]` 重叠测得，活跃 `gpt-6.3-astra` 桌面线程峰值并行数达 **13 个**（2026-12-13 00:31）；据 12 月 15 日 18:52 实时审计（记录于 `01a2798f-599`），`<repo-root>` 当时正有 **6 个活跃 Astra 会话并发运行**，每小时消耗 **587k 输出 tokens**，却一共只发生了 **3 条跨会话消息** 与 **20 次跨会话读取**（同期 Bonfire 项目 12 会话有 278 条跨会话消息）。这证明 `theories` 的失控不是协调聊天太多，而是**互不刹车、互不取消的孤立单兵狂奔**。
3. **跨会话持久化记忆冻结（制度性失忆）**：`~/.codex/memories/memory_summary.md`（`25,243B`）的最后修改时间停留在 **2026-12-11 11:31:04 +0700**（早于 `gpt-6.3-astra` 上线 12 小时），其中关于 `<repo-root>` 的记忆还停留在 10 月 13 日切仓前的 `Theory of Becoming` / `G0/J`。跨模型深度访谈（详见 [跨模型复审](../ledgers/cross-model-review.zh.md)）证实，全部 4 个热分叉 Astra 桌面会话都出现了明显的**近因谱系失忆**——完全不提 `archive/v1-final` 中的 Mathlib 前沿峰（`UmegakiDPI`、`StatisticalLearningBounds`、`PowersTypeIIIFactors`、`PalatiniVariation`、`DaoliUCIC`）与 `EX1–EX9` 真实 5 家族 GPU 实验，只记得最近 `git show` 过的局部切片。

### 3.3 十大高耗桌面会话与主题/元抱怨统计

| 排名 | Thread ID | 活跃窗口 (+07) | Tokens / Rollout | 主题 / Ren 首问 | 对应主要产物 |
|---:|---|---|---:|---|---|
| 1 | `01a2759a-8a` | 12-15 00:29→20:02 | **783.3M** / 104.7 MB | 为什么时空必须是四维？广义相对论因果 | `propagation/`（977 文件 / 935 `.lean`） |
| 2 | `01a27112-a3` | 12-14 03:22→15 19:02 | **743.7M** / 121.4 MB | 各个 session 与 workspace 整合了吗？当下最好路线 | `joint-redirection/`、`ROADMAP` 整合 |
| 3 | `01a26a07-c1` | 12-12 18:33→14 04:18 | **698.9M** / 164.1 MB | 三会话进度、历次路线转折问题与修复 | `CONTINUITY`、`BEFORE-WE-BEGIN`、`learning-seed` |
| 4 | `01a2739c-cc` | 12-14 15:13→15 19:04 | **611.9M** / 106.0 MB | 因果至少应是 DAG，为何建在一维 line 上 | `CAUSAL-UNFOLDING`、`causal-order/`（468 文件） |
| 5 | `01a270fe-e7` | 12-14 03:01→15 04:11 | **369.7M** / 60.1 MB | Alignment 的边界就是生生不息的边界 | `ALIGNMENT-2026-12-14`、`transfer-lean/`（209 文件） |
| 6 | `01a273e1-63` | 12-14 16:28→15 19:10 | **364.5M** / 54.7 MB | 回搜历史物理/量子/费米图与波粒关系 | `formed-dependence/`（361 文件 / 320 `.lean`） |
| 7 | `01a26af4-a2` | 12-12 22:52→13 20:39 | **327.6M** / 67.3 MB | 各自 Session 是在各自为营还是和谐推进 | `SHENGSHENG-2026-12-13`、`correction-dynamics/` |
| 8 | `01a26ff9-57` | 12-13 22:15→14 02:42 | **320.5M** / 31.6 MB | 再发掘宝贵内容，让 agent 有 situational awareness | `proof-recovery/`、多线衔接 |
| 9 | `01a2759b-fc` | 12-15 00:31→15 16:45 | **284.0M** / 55.6 MB | 现在是不是该把各 session 收敛和 merge 了 | `continuation/`、`WHAT-REMAINS-POSSIBLE` |
| 10 | `01a2739b-9a` | 12-14 15:11→15 19:59 | **269.4M** / 45.1 MB | 报告 full map 进度，是否仍存在过家家 | `FULL-MAP`、`rework/BrakeReview.lean`、64 对复算 |

**53 个 Dec 10–16 Desktop 线程的反复元抱怨与分叉主题统计**（同一会话可跨多类）：
- **并行泛滥 / 各自为营 / 合并与磁盘清理（22 线程，42%）**：`01a26af4`（各自为营）、`01a26ee6`（都 merge 了吗）、`01a26ff2`（disk space 低与 worktree 清理）、`01a2759b`（收敛 merge）、`01a2798f`（并行过度、协调成本膨胀，建议并发从 `10+` 压到 `1–2`）；
- **偏离原问 / 浅层特例 / 要求外部批评者（13 线程）**：`01a26611`、`01a26b4e`（不及 3–4 天前版本）、`01a26f41`（外部数学家评估）、`01a27088`（是否建立在浅层特例上）、`01a27983`（全场 drift 审计）、`01a27a7c`（无上下文 critics）；
- **点名质问「过家家」（7 线程）**：`01a26aa5`、`01a26af4`、`01a26b4e`、`01a26e0b`、`01a2739b`、`01a27983`、`01a27a7c`；
- **Ren 发起的核心主题分叉**：Alignment / 生生 / 繁荣 / 大我（8 线程）、价值权衡与 1-bit 单维质疑（7 线程）、1D 线 vs DAG 因果（6 线程）、物理 / 4D 时空 / 量子（5 线程）、音乐与和谐（5 线程）、ML / 软件状态行动 / 周易（4 线程）。

---

## 4. `docs/design/direction-review/` 全景普查与四物种解剖

至基准 `36e7c10268`，`docs/design/direction-review/` 根目录（318 文件 / 216 `.lean` / 70 `.md`）加 **34 个已追踪子目录** 共计 **4,042** 个已追踪文件（**3,275** 个 `.lean`）；连同磁盘上未追踪的 `readers/`（10 份 12 月 12 日盲审原件）与 `music/` 当时未提交文件（已于 `a8d13fe604` 落盘），磁盘总计 **4,059 文件、526,166 行**（`.lean` 3,278、`.md` 473、`.py` 202、`.html` 7、`.sh` 51、其他 48）。

### 4.1 关键结构细分：切勿把 3,275 个影子 `.lean` 铁板一块看作 `Fin 4` 玩具

综合源码级形式化审计（详见 [后 v1.0 形式化台账](../ledgers/lean-post-v1.zh.md)），这片影子森林实际分化为 **四个截然不同的物种**：
- **物种 A（有限玩具微循环，~1,550+ 文件）**：以 `joint-redirection`（563 `.lean`，**207/563** 文件带未使用的样板头 `variable {G : Type*} [Group G] [DecidableEq G]`，47.2% `decide`）、`formed-dependence` 后期（45.3% `decide`）、`formation-of-concern` 后期（39.2% `decide`）为代表；依赖链长达 148 层，含 `286` 处 `maxHeartbeats`/`maxRecDepth` 抬高。
- **物种 B（偏离主线的严肃数理物理兔子洞，935 文件）**：`propagation/` 仅 8.0% `decide`，其 `geometry/Observers.lean`（赋范空间 Alexandrov–Zeeman 连续性）与 `examples/RayTest.lean`（有限维洛伦兹度规与麦克斯韦应力张量）均属**货真价实的数理物理推导**，但它完全脱离 Alignment 第一目标与 `formal/`，且竟未被 `direction-review/README.md` 索引！
- **物种 C（真参数化但极度碎片化的微文件群，433 文件）**：`causal-order/` 仅 6.5% `decide`，多数定理真正参数化，却因脱离 Lake 包管理而被切碎成 433 个百行孤立文件。
- **物种 D（短小精悍的真根基与反例，~40 文件）**：如 `rework/BrakeReview.lean`、`formation-of-concern/ArchiveScope.lean`、`participation/Succession.lean`、`joint-redirection/JointDecision.lean`、`transfer-lean/GoalLanguage.lean`、`formed-dependence/Contact.lean`。

### 4.2 根目录 + 全部 35 个子目录定量普查表

*(注：`RM` = 被 `direction-review/README.md` 引用；`WR` = 被 `WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md` 引用；`Dao` = 子目录内有 `.lean` `import Dao.*`。`formal/` 没有任何文件反向导入 `direction-review/`。详细定理级 A/B/C/D 评级见 [后 v1.0 形式化台账](../ledgers/lean-post-v1.zh.md)。)*

| 子目录 | 文件 | 行数 | `.lean` | `.md` | `.py`/`.html`/`.sh`/它 | 活跃区间 (+07) | 核心问题 | 现状与索引状态 |
|---|---:|---:|---:|---:|---|---|---|
| *(根目录)* | 318 | 61,899 | 216 | 70 | 11/5/14/2 | 12-12 17:46..12-16 01:41 | 70 篇对话/路线图/综述 + 216 个早期独立 `.lean` | **活跃门户**（`ROADMAP` 85c、`README` 52c、`CONTINUITY` 33c）；早期 `.lean` 已被子目录替代 |
| `propagation` | **977** | 68,273 | **935** | 41 | 1/0/0/0 | 12-15 02:33..12-15 20:02 | 因果先后 → 4D 时空、光锥、曲率、重力与维数判据 | **偏线巨型兔子洞**（`RM=0`, `WR=1`, `Dao=1`，物种 B，可定向提炼几何核） |
| `joint-redirection` | **693** | 57,762 | **563** | 86 | 43/0/1/0 | 12-15 01:17..12-15 19:57 | 分散证据、法定人数表决与及时共同改向 | **活跃核心 / 重度微循环**（`RM=1`, `WR=1`, `Dao=1`；根部好、枝叶多物种 A 样板循环） |
| `causal-order` | **468** | 77,011 | **433** | 28 | 7/0/0/0 | 12-14 20:51..12-15 19:57 | 从无标签一步关系恢复事件、DAG/偏序与响应控制 | **活跃核心 / 碎片化**（`RM=1`, `WR=1`, `Dao=1`；物种 C，回应 Ren 1D→DAG） |
| `formed-dependence` | **361** | 36,013 | **320** | 26 | 5/0/5/5 | 12-14 19:55..12-15 19:09 | 可逆相遇如何令无关两处产生/切断依赖（含量子读数） | **活跃 / 中后期循环化**（`RM=1`, `WR=1`, `Dao=1`；`Contact.lean` 干净，后段 45% `decide`） |
| `transfer-lean` | **209** | 31,075 | **190** | 18 | 0/0/1/0 | 12-14 04:22..12-15 04:11 | 跨系统接手正递归保证的充要条件 | **部分入脊**（`Guarantee`/`Handoff` 已进 `formal/` `fbc4e68b`；子目录继续扩张 `RM=1`,`WR=1`） |
| `formation-of-concern` | **187** | 19,864 | **130** | 31 | 18/0/8/0 | 12-14 21:30..12-15 19:34 | 关切与目的如何形成与改向；承载 `ROOT-CAUSE` 与论文复核 | **双面枢纽**（`RM=1`, `WR=1`, `AGENTS` 链接；`ArchiveScope` 极高价值，其余 39% `decide`） |
| `participation` | 96 | 58,149 | 17 | 24 | 37/1/2/15 | 12-15 22:24..12-16 01:41 | 智能如何参与生生，以及本研究本身是否经得起自检 | **已停机并撤回**（`36e7c102` 撤回负分=伤害；`Succession.lean` 干净；`RM=1`,`WR=1`） |
| `renewal-conditions` | 82 | 11,320 | 71 | 9 | 1/0/1/0 | 12-13 12:16..12-13 16:27 | 固定 vs 移动交接与付费探查重开机会 | **已驻泊 (Dec 13)**（`RM=1`, `WR=0`, `Dao=1`） |
| `withdrawal` | 73 | 14,376 | 47 | 9 | 8/0/2/7 | 12-13 11:51..12-13 14:19 | 删掉原规则/原件后，已习得影响是否真正退出 | **孤立驻泊 (Dec 13)**（`RM=0`, `WR=0`，仅见 `SHENGSHENG`, `Dao=1`） |
| `reading-in-time` | 62 | 5,843 | 50 | 6 | 6/0/0/0 | 12-15 02:57..12-15 05:10 | 把读数、表决与让位放到同一时钟上的截止期界限 | **已驻泊 (Dec 15 AM)**（`RM=1`, `WR=1`, `Dao=0`） |
| `encounter-reference` | 52 | 1,891 | 6 | 39 | 0/0/0/7 | 12-12 19:02..12-13 11:42 | 「最初/上次」指代构造 + AI 盲读交接试验（预测均败） | **已停/驻泊 (Dec 13)**（`RM=0`, `WR=0`，仅 `ROADMAP` 提及） |
| `learning-renewal` | 46 | 8,355 | 24 | 8 | 12/0/2/0 | 12-13 12:57..12-15 01:32 | 学到的区别能否养回下一次学习（连 `shared-relearning`） | **已驻泊**（`RM=1`, `WR=1`, `Dao=1`） |
| `learning-seed` | 43 | 6,301 | 40 | 1 | 1/0/1/0 | 12-14 04:00..12-14 04:11 | 四环后继构造：原件消失后误读如何延续 | **驻泊快照 (Dec 14)**（`RM=0`, `WR=0`，见 `FULL-MAP`/`ROADMAP`, `Dao=1`） |
| `revisable-learning` | 36 | 10,136 | 31 | 2 | 3/0/0/0 | 12-14 04:16..12-14 20:52 | 散开重组产生可变边界与 `ProbeCost` 探测耗余反转 | **已驻泊 (Dec 14)**（`RM=1`, `WR=0`, 见 `FULL-MAP`, `Dao=1`） |
| `continuation` | 35 | 6,688 | 30 | 2 | 2/0/1/0 | 12-15 01:29..12-15 16:33 | 可行后续统一判据（[README.md](../../../README.md) 首行链接） | **活跃桥接**（`README.md` + `RM=1`, `WR=1`, `Dao=1`） |
| `correction-dynamics` | 35 | 5,329 | 25 | 6 | 4/0/0/0 | 12-13 19:18..12-13 23:33 | 只留一拍的褪色标记与紧凑续存控制器 | **已驻泊 (Dec 13)**（`RM=1`, `WR=0`, `Dao=1`） |
| `flourishing` | 32 | 3,893 | 7 | 7 | 10/1/1/6 | 12-15 20:28..12-15 22:24 | 学会之后谁来得及纠正（含离线 HTML 排班实验） | **活跃 (Dec 15 晚)**（`RM=1`, `WR=0`, `Dao=1`） |
| `music` | 32 | 3,148 | 22 | 9 | 0/0/1/0 | 12-15 22:13..12-16 02:04 | 声音相成、不协和、Monk 乐谱与创作自由 | **活跃 + 撤回美学过强宣称**（`1a7ad589` 撤回；`a8d13fe6` 又补 `+3` `.lean`；`RM=1`） |
| `inquiry-inheritance` | 28 | 6,518 | 21 | 2 | 4/0/1/0 | 12-13 17:11..12-15 23:40 | 两人经历能否让后来者学会问新问题（64 对 `room` 复算） | **已停机**（`ba6bdaf9` 停止迭代；`RM=1`, `WR=1`, `Dao=1`） |
| `commensurability` | 25 | 2,809 | 20 | 3 | 0/0/2/0 | 12-15 19:26..12-15 19:26 | 无统一价码时的共同权衡；`FLOW` 撤回自我维持目的论 | **活跃 / 范围已撤回**（`RM=1`, `WR=1`, `Dao=1`，锚定 `VALUE-DIALOGUE`） |
| `organizing-action` | 23 | 2,743 | 18 | 4 | 0/0/1/0 | 12-15 19:26..12-16 01:07* | 写作与动作轨、痕迹复用成本与复数未来 | **在未合入分支继续活跃**（`RM=1`, `WR=1`；`codex/organizing-action` 领先 `+7` 提交） |
| `proof-recovery` | 21 | 5,190 | 7 | 8 | 6/0/0/0 | 12-14 02:31..12-14 02:31 | `archive/v1-final` 旧证检索与重放工具 | **工具/驻泊**（`RM=1`, `WR=0`, `Dao=0`；`CHANGE.zh.md` 撤回过度泛化） |
| `quantum-systems` | 19 | 3,035 | 9 | 4 | 4/0/2/0 | 12-12 19:34..12-13 12:25 | 回波 vs 经典中继；延迟读数 79.81% vs 90% 上界 | **已驻泊 (Dec 13)**（`RM=0`, `WR=0`，见 `ROADMAP`/`SHENGSHENG`, `Dao=1`） |
| `correction-handoff` | 17 | 7,955 | 1 | 3 | 9/0/0/4 | 12-13 18:49..12-13 23:21 | 垫资与补证分离；同证交单人复核 `770/272` 全打平 | **已驻泊 (Dec 13)**（`RM=1`, `WR=0`, `Dao=1`） |
| `learned-review` | 15 | 2,435 | 9 | 4 | 1/0/1/0 | 12-13 12:45..12-13 16:29 | 两两相容但三方无共同解；一般询问树策略 | **已驻泊 (Dec 13)**（`RM=1`, `WR=0`, `Dao=1`） |
| `changing-effects` | 14 | 1,441 | 10 | 2 | 1/0/1/0 | 12-14 04:03..12-14 04:03 | 一度无用的接触如何在原方退场后生效 | **已驻泊 (Dec 14)**（`RM=0`, `WR=0`，见 `FULL-MAP`/`ROADMAP`, `Dao=0`） |
| `contact-readout` | 13 | 1,453 | 11 | 1 | 1/0/0/0 | 12-13 11:50..12-13 12:25 | 现在锁定是非答复 vs 留存原始记录供后来者选问 | **已驻泊 (Dec 13)**（`RM=0`, `WR=0`，仅 `ROADMAP`, `Dao=1`） |
| `readers` | 10 | 1,757 | 0 | 10 | 0/0/0/0 | *(未追踪 12-12 02:53)* | 12 月 12 日凌晨 Astra (6.2) 与 Fable 10 份盲审原件 | **未追踪（仅在工作树）**（`RM=0`, `WR=0`，摘要见 `TURNS-2026-12-12`） |
| `budget-evidence` | 9 | 748 | 6 | 1 | 2/0/0/0 | 12-15 03:30..12-15 03:30 | 未知剩余次数下均值最优 (79.81%) vs 逐案保证 (76.67%) | **孤立**（`RM=0`, `WR=0`，无任何索引引用，`Dao=0`） |
| `learning-history` | 6 | 550 | 0 | 4 | 2/0/0/0 | 12-15 20:40..12-16 01:04 | 让 ML 回归核心；排班选择偏差如何抹去难办请求 | **活跃 (Dec 16)**（`RM=1`, `WR=1`, `Dao=0`） |
| `reading-horizon` | 6 | 582 | 3 | 1 | 1/0/1/0 | 12-13 12:58..12-13 12:58 | 换训练法后精确预测未来 H 轮至少需 `max(1, H-36)` 类 | **孤立驻泊 (Dec 13)**（`RM=0`, `WR=0`，仅见 `SHENGSHENG`, `Dao=1`） |
| `return-offer` | 5 | 253 | 1 | 1 | 0/0/1/2 | 12-13 17:26..12-13 17:26 | 纸笔独立人类交接练习题面（「还一枚」） | **孤立**（`RM=0`, `WR=0`，无索引引用，`Dao=0`） |
| `rework` | 5 | 494 | 3 | 1 | 0/0/1/0 | 12-14 16:26..12-15 01:17 | `BrakeReview`/`RosterRevoke`/`CandidateReport` + Neon 交接 | **交接半途搁置**（`RM=1`, `FULL-MAP`；甲乙局部回执、丙丁未结案、`formal/` 未修） |
| `shared-reserve` | 4 | 512 | 1 | 1 | 2/0/0/0 | 12-13 14:13..12-13 14:34 | 32 对自由跨户划转检验（22 对仍合计不足） | **已驻泊 (Dec 13)**（`RM=0`, `WR=0`，仅 `ROADMAP`, `Dao=0`） |
| `after-landing` | 2 | 365 | 1 | 1 | 0/0/0/0 | 12-14 04:02..12-14 04:02 | 渔船靠岸后两尾鱼跨湖再分配（`LastSafeLanding` 续） | **已驻泊 (Dec 14)**（`RM=0`, `WR=0`，见 `FULL-MAP`/`ROADMAP`, `Dao=0`） |

---

## 5. 顶层叙事四次迁徙（Dec 10 → Dec 12 → Dec 14 → Dec 16）

通过对比四个时间截面（`v1.0` `018eed87` → `2795972d` → `9fd5b480` → `HEAD` `36e7c102`）的三大顶层入口文件，可以清晰看到项目身份如何在六天内经历了四轮重写：

| 顶层入口 | Dec 10（`v1.0` `018eed87`） | Dec 12（`2795972d`） | Dec 14（`9fd5b480`） | Dec 16（`HEAD` `36e7c102`） |
|---|---|---|---|---|
| **[README.md](../../../README.md)** | **64 行双语宣言**：*「# 见道 · Seeing the Way — 一面离线自证的共同理性之镜，与一座穿过自我收敛闭环的敞明灯塔」*；主打 60 秒体验 Wen WASM 工作台与 Open Mirror 零依赖工具，明示两道防火墙。 | **87 行英文研究前门**（`72862157`）：改为 *「# How structures persist, learn and change their world」*；开篇变为无限整数线 `LocalRegeneration` 测试，保留 4 块真实 GPU / Mirror / Lean 对齐证据。 | **91 行**：置顶 **[Alignment is our first priority today](../../explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md)**（`8567a530`）与 `Start with what has yet to form`（`e334d535`），加入 `RepairEvidence` 不可略去位点例。 | **93 行**：顶部再加 `continuation/`、停机准则链接 `AGENTS.md#when-to-continue` 与 `WHAT-REMAINS-POSSIBLE` 恢复名单例，并软化 LA4 渔季过强措辞（`f3051197`）。 |
| **[AGENTS.md](../../../AGENTS.md)** | **49 行**：复杂适应系统「因果跨尺度贯通」纲领 + 基础工作树/测试协作规范。 | **65 行**：转向「相互依赖变化中的生成与续存」（*「从生成追到行动」*）+ v1.0 七入口版图 + `FiniteLog` 条件化边界。 | **113 行彻底重构**（`4f149a80`、`68a7924b`）：开宗明义*「由已知求其所以然，由所以然推及未见」*、**Alignment 当下第一目标**、`### 我们用 Lean 追问生成的原理`（反过家家、禁为 Lean 换题、写入刹车/小湖反例）+ `agy` Neon 子代理规范；但未设停机条件。 | **133 行**：新增 **`### 什么时候值得再走一步？`**（`b6d879bc` 停机准则）+ 跨语境借用前提核查（`f3051197` 双海湾渔季类比）+ 分歧处向 Ren 平白汇报再推进。 |
| **[direction-review/README.md](../../explorations/direction-review-20261216/README.md)** | *(尚不存在)* | **114 行**（`72862157`..`2795972d`）：以 `TRUTH-DIALOGUE`、`WHO-SETS-THE-QUESTION`、`LocalRegeneration` 1D 线检验与 `LA2` 延迟模型为轴。 | **138 行**：以 `FULL-MAP` & `rework/README.zh.md`（刹车反例）、Alignment 第一目标、`CAUSAL-UNFOLDING`、`THE-WHOLE-QUESTION`（生生）领衔，下接 `Response`/`Continuation`/`RepairFromWen`。 | **170 行（52 次提交）**：顶部堆积为 **23 条前置链接门户**（依次叠加 `music/`、`learning-history/`、`learning-opportunities`、`WHAT-REMAINS-POSSIBLE`、`FLOURISHING`、`participation/`、`flourishing/`、`commensurability/`、`organizing-action/`、`continuation/`、`joint-redirection/`、`reading-in-time/`），最首行挂出 *「接手前先看原问 · 这一步还值得做吗？」*。 |

**叙事演化本质**：`README.md` 相对克制（保留了真实 GPU/Mirror/Lean 底座，仅在顶部增量叠加），而 `AGENTS.md` 成为每一次失败模式的「化石层」（详见 [死胡同与撤回红牌库](../ledgers/dead-ends-and-retractions.zh.md)），`direction-review/README.md` 则如实记录了研究入口如何从聚焦单线滑向多头分叉门户。

---

## 6. 搁浅工作树与未合入分支地图

对全仓工作树与本地分支做全面核点，揭示出惊人的「多工具叠加遗留」：
- **磁盘活跃工作树总数：131 个** —— `1` 主树 `<repo-root>`、**`85` 个 `.claude/worktrees/`（全部冻结于 12 月 11 日！）**、**`38` 个 `.codex/worktrees/`**、`2` 个 `.cache/cx/worktrees/`、`5` 个 `.gemini/antigravity/worktrees/`。
- **本地分支总数：826 条** —— `606` 条已合入、`220` 条未合入（其中 **100 条** 提交于 Dec 10–16）。

经逐一比对文件树（`git cat-file` 与 `git diff`），Dec 10–16 的未合入分支必须清晰区分三类，切忌误判：

1. **真正搁浅的高价值工程波次（Dec 11 深夜 KERNEL-0 M2 双核与 Lean 迁移）**：
   - `branch:fork/k0-lean`（`75e867d129`，Dec 11 22:25，`+52/-746`）、`branch:fork/k0-dual`（`34d9451761`，22:14，`+51/-746`）、`branch:worktree-wf_6537e1fd-e15-1`（`f5284f9da4`，23:28，`+53/-746`）、`branch:worktree-wf_0088dd83-9a1-1`（`358195941b`，23:06，`+52/-746`），以及 `branch:fork/k0-keyb` / `k0-migrate` / `k0-base`。
   - **真实体量**：相对分叉点净变 **1,123 个文件、`+97,769 / -690` 行**，包含独立净室第二核 `daoli-wen-kernel-b`（30 文件）、`daoli-wen-kernel`（35 文件）、`daoli-wen-lean`（8 文件）与 **1,020 个 `kernel_vectors`**——`HEAD` 上完全不存在 `wen/crates/daoli-wen-kernel-b/Cargo.toml`。它们在 12 月 11 日深夜主动暂停 `wen/` 时被整批停泊在分支上。
2. **虚惊（按内容已合入，仅分支指针未删）**：
   - Dec 11 的 5 条形式化分支 `branch:formal/m14-surgical-quotient`、`branch:formal/flatness-from-loss`、`branch:formal/completion`、`branch:formal/commutant-drain-split`、`branch:formal/gated-runtime` 虽在 `git branch --no-merged` 名单中，但其核心 `.lean` 文件（`SurgicalQuotient.lean`、`QuarticFlatness.lean`、`Completion.lean`、`CommutantDrain.lean`、`GatedRuntime.lean`）已全部经由 12 月 12 日 `12029de66e`（`Merge formal/rank13-wave2`）合入 `main`。
3. **12 月 16 日仍在产出的活体搁浅工作**：
   - 38 个 `.codex/worktrees/` 中有 37 个已合入（`+0` 领先），**唯一领先未合入**的是 **`branch:codex/organizing-action`**（`c95dc6406b`，Dec 16 01:07，工作树 `~/.codex/worktrees/organizing-action/theories`，**`+7/-1` 提交**，单最后一次提交 `c95dc6406b` 就在 `organizing-action/feedback/` 新增 26 文件 / `+3,654` 行 `.lean`）。
   - 主工作树本身另存有 10 份未追踪的历史关键原件 `docs/design/direction-review/readers/01..10.{astra,fable}.md`（12 月 12 日 02:53 盲审手稿）。

---

## 7. 价值总评（A/B/C/D）与五重视角校准

对照统一四级评级标尺与 Ren 的五重视角，对这两阶段做**防苛责、防美化**的冷静定性：

### 7.1 四级资产分布

- **A 级（真珍珠 · 保留 `keep`）**：
  - **后 v1.0 早期（Dec 10–11）**：`formal/Dao/Core/` 的精炼零公理基础模块（[FiniteLog.lean](../../../formal/Dao/Core/Kernel/FiniteLog.lean)、[LosableUnit.lean](../../../formal/Dao/Core/Models/LosableUnit.lean)、[MacroUnit.lean](../../../formal/Dao/Core/Structure/MacroUnit.lean)、[LandedCatch.lean](../../../formal/Dao/Core/Models/LandedCatch.lean)）、[wen/bridges/README.md](../../../wen/bridges/README.md) 的 26 座零公理桥与 [statement_fidelity_ledger.json](../../../wen/spec/statement_fidelity_ledger.json) / [exec_noop_ledger.json](../../../wen/spec/exec_noop_ledger.json) 诚实棘轮、真实 GPU/Mirror 实验（`Track1/2`、`MAB1`、`EX8-BRIDGE-v7`、`CCD1`）。
  - **Astra 6.3 时代（Dec 12–16）**：12 月 12–14 日入脊的 [Continuation.lean](../../../formal/Dao/Core/Kernel/Continuation.lean)、[LocalDependence.lean](../../../formal/Dao/Core/Communication/LocalDependence.lean)、[Guarantee.lean](../../../formal/Dao/Core/Kernel/Guarantee.lean)、[Handoff.lean](../../../formal/Dao/Core/Kernel/Handoff.lean)、[CommonReading.lean](../../../formal/Dao/Core/Kernel/CommonReading.lean)、[ProjectedReport.lean](../../../formal/Dao/Alignment/Quantitative/ProjectedReport.lean)；两大精准反例 [rework/BrakeReview.lean](../../explorations/direction-review-20261216/rework/BrakeReview.lean) 与 [formation-of-concern/ArchiveScope.lean](../../explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean)；以及 12 月 11–16 日对核心论文与 `LA4` 过强措辞的系统去泡沫化（`f37c1670ea`、`899cb61407`、`75bfcfb388`、`204b97c7fd`、`f305119771`），外加 12 月 16 日最终成形的停机准则（`b6d879bc21`）。
- **B 级（有真核但有病灶 · 定向提炼 `harvest`）**：
  - `causal-order/`（433 文件极度碎片化，需收敛为 3–5 个模块）、`propagation/` 几何核（`geometry/Observers.lean` 与 `carriers/FiniteBorn.lean` 属真数理物理但偏离 Alignment 第一目标）、少数干净影子根文件（`participation/Succession.lean`、`joint-redirection/JointDecision.lean`、`transfer-lean/GoalLanguage.lean`、`formed-dependence/Contact.lean`），以及 Dec 11 搁浅的 `branch:fork/k0-lean`（若重启《文》则有高复用价值）。
- **C 级（阶段脚手架 / 已驻泊 · 留档备查 `archive_ref`）**：
  - Dec 12–14 早期已驻泊或被上位替代的探索子目录（`renewal-conditions`、`withdrawal`、`reading-in-time`、`learning-seed`、`revisable-learning`、`correction-dynamics`、`correction-handoff`、`learned-review`、`changing-effects`、`contact-readout`、`quantum-systems`、`shared-reserve`、`after-landing`、`budget-evidence`、`reading-horizon`、`return-offer`）与根目录 216 个早期独立 `.lean` 文件。
- **D 级（无价值微循环 / 已撤回 / 禁止重踩 `freeze_retire`）**：
  - `joint-redirection/` 中后期（207/563 幽灵 `Group G` 样板头 + 有限枚举循环）、`formed-dependence/` 与 `formation-of-concern/` 末段微变体堆叠；`codex/before-reserving-1215` 的 66 次合成预测狂飙（`ba6bdaf962` 停机）；已被正式撤回的「`#370` 负分=伤害」（`36e7c10268`）、「音乐三振子振幅推美」（`1a7ad589e8`）、「自我维持统领生命」（`commensurability/from-change/FLOW.zh.md`）；以及未配停机准则的无界并行开枝模式本身。

### 7.2 映照 Ren 的五重视角

1. **获得真知 / 道理（`truth`）**：最硬的真知不在那 3,275 个影子文件里，而在于**把「验 ⊭」精确化为 `FiniteLog.exactRange`**、**把后续同答统一为 `Continuation.extensionIff`**，以及**反过来用自己的方法打穿自己的旧断言**（`BrakeReview.lean` 揭露宪政刹车不可表决撤销、`statement_fidelity`/`exec_noop` 揭露 Wen 4.0 空心率、`ArchiveScope.lean` 揭露旧版 Bellman 预设奖赏）。
2. **走到最远（`farthest`）**：工程上在 Dec 11 走到了双核验证 + 26 座零公理 Lean 桥（`archive/kernel0-m0-baseline`）；数理探索上 `propagation/geometry/Observers.lean` 独立触及了赋范空间 Alexandrov–Zeeman 连续性，但因偏离主线而成了「孤悬海外的高峰」。
3. **把东西连接起来（`connection`）**：Dec 10–14 在 `formal/Dao/Core/` 内完成了 `Unit`/`JointKernel`/`FiniteLog`/`Continuation`/`Observation`/`Guarantee`/`Handoff`/`CommonReading` 的紧凑内聚；但横向来看，**12 月 12–16 日的 `direction-review/` 与 `formal/`、`wen/`、`mirror/` 及 12 篇核心论文（9/12 零引用）发生了严重断联**。
4. **产生系统性的智慧（`wisdom`）**：最深刻的教训来自亲身验证了自身理论——**反「过家家」的规则如果缺少停机准则，本身就会异化为更猛烈的「元过家家」（用 +2,762 个影子反例去「证明」自己没有在过家家）**；并且全部 4 次真正的方向刹车（Dec 12、Dec 14、Dec 15 `ba6bdaf962`、Dec 16 `36e7c10268`）均由 **Ren 外部触发**，证明当前多代理系统尚无自我熔断能力。
5. **把一种动态搞清楚了（`dynamics`）**：这一周真正搞清的动态，既有正向的「局部删除与不可省略证据的精确界」（`LocalRegeneration` / `RepairEvidence` / `LocalDependence`）与「最后安全收船早于捕获顶峰」（`LastSafeLanding`），也有反面的组织动力学——**无全局停机阈值 + 零摩擦影子沙盒 + 冻结跨会话记忆 + 孤立高并发 = 8.64B tokens 倾泻于脱离主干的局部证明闭环**。

> **给后来者的三条硬约束**：(1) 任何新定理若不计划合并回 `formal/`，必须先说明停机条件与可推翻判据；(2) 立即修复 `formal/Dao/Alignment/CoAlignment.lean` 刹车漏洞，再决定 `branch:fork/k0-lean` 与 `branch:codex/organizing-action` 的去留；(3) 启动任何新一轮研究前，先检索本图谱的 [死胡同红牌库](../ledgers/dead-ends-and-retractions.zh.md) 与 [前 v1.0 形式化台账](../ledgers/lean-pre-v1.zh.md)，杜绝在失忆状态下重复造轮子。
