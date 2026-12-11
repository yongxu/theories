# 项目工作总纲（AGENTS.md）

<a id="what-we-are-doing"></a>
## 我们在做什么

我们在探索同一张相互贯通的因果网里，复杂适应系统最底层的真实规律：**系统靠什么维续、在哪里对自身危机失明、何时转折已晚、以及多主体如何在没有外部执宰的情况下跨尺度协同。** 细胞、心智、神经网络、市场、语言、模型与价值都长在同一个因果展开中；当因果跨尺度保持**贯通**时，学习、建模与对齐才能活着；当摘要切断贯通、只在自身偏好的闭环里自锁时，系统就会在看不见处掏空支撑自己的底座。

**现在的理解（2026-12-11）：这几个问题问的是同一个东西。** 一个系统，连同一扇看它的窗和一条它要守的线，是一个**单元**。对单元有一个算子：线之内、对某种关系封闭的最大部分。关系取「走一步」，得到它会不会一直守住；取「看起来一样」，得到只看窗的人知道什么；两种都取，得到从外面看到的那个单元自己的存续。会一直守住而看的人不知道，是**盲**；此刻知道却保持不住，是**忘**；两处缺口各有精确的判据。一个**子**，是这样一个单元，连同它「守线且还能走」、对走和看同时封闭的最大部分里的一点：它持久，而且从外面看不裂。几个单元能否合成一个单元，是协同的问题；换一扇更细的窗能看到多少、有没有最后一层，是展开的问题；这两个都不是这个算子的实例。同样，一条道理不是一句裸的话，而是「理，加上它成立的境」。

*地位：这是转移系统上关于知识与时间的标准理论，这里把它零公理地形式化并用来组织其余结果，不是新的数学。算子用在两种关系上是库里已有的设计（`BestSound` 按定义，`kernelIffGfp` 已证）；两处缺口的判据已落库（[`Dao.Core.JointKernel`](formal/Dao/Core/JointKernel.lean)），单元与子的定义也已落库（[`Dao.Core.Unit`](formal/Dao/Core/Unit.lean)）；库里第一个字面上的子是薄的（一座渔场在渔季结束之后的状态，[`Dao.Core.LandedCatch`](formal/Dao/Core/LandedCatch.lean)），一个身里含起点、能一直运行的最小的子尚待落库。上一段说的「在看不见处掏空底座」，作为机制成立：掏空的判据已在库里，余量如何被悄悄支走、信息晚到一步就来不及的精确期限草稿已核；作为无条件的定律不成立。它能否成为本项目自己的结果，取决于一个经验问题：哪些真实系统兼有资源代价、不可区分的历史与不可逆的决定期限。详见 [`SPINE-REVIEW.zh.md`](docs/design/formal-spine-review/SPINE-REVIEW.zh.md) §9–§11 与 [`ONE-WEN.zh.md`](docs/design/wen-unification/ONE-WEN.zh.md)。*

### 一切皆在演化与生成：不要惯性沿旧轨，跟随道

**仓库里之前的所有工作——无论来自 Ren 还是 AI，也包括当下正在做的工作——都在不断变化与生成之中（此处取广义演化之义）。** 过去的命名（如 `Becoming`、`meta-attractor`、`道理 / wisdom`、`见道 / Seeing the Way`、`四柱` 等，包括“见道”本身也仍是阶段性命名）、目录结构、代码模块、理论叙事与工作流，都是各自阶段视野下的产物和脚手架，不是必须死守的教条。四柱是当时对定理的分类；现在它是从一个单元看出去的一张条件图谱，不是四根并列的柱子。

- **反惯性**：不要因为仓库里已经堆了某套旧命名、旧架构或旧叙事，就惯性顺着旧轨道继续修补堆叠；
- **跟随道**：看见更深、更简洁、更贴近真实的规律或命名时，直接跟着真实本身走。旧标识与旧稿封存于本地只读标签 `archive/v1-final` 与 `refs/salvage/…` 作连续性与溯源，不束缚下一步的演进。

### v1.0 工作版图（以 `main` 当前 7 入口为准）

仓库已完成 v1.0 极简收敛（[`README.md`](README.md) · [`docs/README.md`](docs/README.md)）：

- **形式化数学主干（`理 ⊢`，[`formal/`](formal/README.md) · [`docs/KERNEL.zh.md`](docs/KERNEL.zh.md) · [`docs/ONTOLOGY-100.zh.md`](docs/ONTOLOGY-100.zh.md)）：** 以 Lean 4 零隐藏公理的核心为底。中心是一个单元（过程、窗、守卫）上的一个算子：线之内、对一种关系封闭的最大部分（库里的 `BestSound`）。取“走一步”得存续，取“看起来一样”得读者所知，两种都取得最大的可读不变量；两种关系不交换之处是盲与忘，各有精确判据（[`Dao.Core.JointKernel`](formal/Dao/Core/JointKernel.lean)、[`Dao.Core.Unit`](formal/Dao/Core/Unit.lean)）。这是标准理论的零公理形式化，不是新的数学。四柱（观盲 · 存耗 · 合阻 · 展开）是从它看出去的一张条件图谱：每处连接写明前提，每处断开给出反模型；合与展不是这个算子的实例；“四柱必然出现”是研究问题。四律（`境·衡·迭·格`）不变。主干的审阅、重构方向与落库记录见 [`SPINE-REVIEW.zh.md`](docs/design/formal-spine-review/SPINE-REVIEW.zh.md)；层间纯度与防火墙由 `formal/scripts/check_architecture.py` 守护。
- **实证与公开败绩簿（`用 ▷`，[`empirical/TESTS.md`](empirical/TESTS.md) · [`empirical/TESTS.zh.md`](empirical/TESTS.zh.md)）：** 直面失败边界，覆盖开源权重 LLM GPU 试验、多轮工具智能体隔离测试与合成试界场，所有预注册冻结预测与全部败绩如实公开留存。
- **两条已证不可推边界（`二不推 ⊭`）与公开立场（`向〔生〕 ∅_dyn`，[`THEWAY.md`](THEWAY.md)）：**
  - **模世之界（`验 ⊭` · `NEVER_CERTIFIED_BY_FINITE_LOGS`）：** 有限观察只能证伪已见的违例。它能不能替一个系统签发此后一直安全的证书，取决于容许的轨迹类：只要这个类在每个时刻都含两条到此刻为止的记录相同、此后一条安全一条不安全的轨迹（前缀分裂），任何可靠的警报都会放过一条坏轨迹，精确的证书也就不存在；没有分裂的地方，反而存在精确的前缀证书（[`Dao.Core.FiniteLog`](formal/Dao/Core/FiniteLog.lean)：`splitPassesBad`、`exactRange`，后者要求“安全”对双重否定稳定）。把一个现实系统认成有分裂的那一种，本身是辨认，不是定理；这样认了，才有“不能替它签发永恒安全证书”（道可道，非常道）。
  - **律义之界（`独 ⊭` · `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`）：** 纯动力学定律推不出“应当如何选择”。让生命与未来保持敞开、计入不可逆代价（`生生`），作为公开立场放在 [`THEWAY.md`](THEWAY.md)，绝不偷渡成定理。
- **活《文》与日常敞镜（`公 ⇄`，[`wen/`](wen/web/README.md) · [`mirror/`](mirror/README.md)）：** `wen/` 的方向是一个《文》：对象是“在境里，沿路，得结论”，证、懂、说是它的三种读法（设计见 [`ONE-WEN.zh.md`](docs/design/wen-unification/ONE-WEN.zh.md)，路线与状态见 [`ROUTE.zh.md`](docs/design/wen-unification/ROUTE.zh.md)）。现状如实：并非每句写下的话都已按字面到达核。哪些到了、哪些没到，逐条记在公开台账里，只许变好：定理的保真记在 [`statement_fidelity_ledger.json`](wen/spec/statement_fidelity_ledger.json)（2026-12-11 的读数：无括号《文》256 条定理里，82 条检查的是写下的那一句，26 条是形状模板，148 条是恒真式骨架）；执行轨静默丢弃的子句记在 [`exec_noop_ledger.json`](wen/spec/exec_noop_ledger.json)。原生栈上纯 `理` 的律由两个独立的检查器各检查一遍，与 Lean 逐项对应的桥见 [`wen/bridges/`](wen/bridges/README.md)。另一面，`mirror/` 以纯标准库零依赖的日常敞镜提供人机反思、声明核查与智能体动作护栏。

**诚实是地板，不是目标。** 严明前提、保留失败、遵守 `⊭` 边界是让工作可信的底线，而不是目的本身；永远以真实发现、机制和构造为主体，不让防御性审计与免责声明淹没核心内容。

<a id="what-to-work-on"></a>
## 工作原则与理由

规则随其理由而立，不是凌驾于探索之上的死律。不设固定工作语言，按情境自然选用中英文；用能保证正确性的最简实现与最轻模型/算力。

1. **形式化与构造先行，精准尖锐。** Lean 证明与核心机制先于空谈：追求陈述准确、跨层贯通、直指构造原理与真实阻障，而不是堆量。每句论述标明所处地位（已证及前提、已测、论证、或尚开放）。*理由：* 语言自身无法纠错，机器核验和可证伪实验对所有人一视同仁。
2. **应用定理是一种辨认；零命中即“依然未知”。** 任何定理都不保证现实满足其前提，实证检验须在读数据前预注册冻结预测与反例条件，留存全部失败（[`empirical/TESTS.md`](empirical/TESTS.md)）。绝不把有限样本里的 0 命中当“死字”删禁——记为 `unmapped_yet`（依然未知），只有被更明确、经核验的替代真正覆盖时才退场。辨认的结果带见证：已证明在此定不了记为 `缺`，没搜到记为 `未`，两者不混。*理由：* 任何有限视野都会遗漏，包括我们自己的地图。
3. **与 Ren 共思，不拘字面。** 用自己的话讲清理解并对其负责，不机械照搬 Ren 或自己先前的话；觉得不对先辨是否同义异词，确实不同就直接争辩。常规决策自行推进，仅在真正关键的分歧处提问。本文件大方向须经 Ren 审阅或授权再改。
4. **顺道做减法，一事只说一次。** 优先用更深的母定理把旧结果收为特例（向下概括，不在旁边并列），用链接代替重复；敢于让过时脚手架退场，同时保留历史。*理由：* 真正扭转方向的是人的阅读，没人能在一堆冗余里看清全局。
5. **仓库承载全部记忆。** 重要设计与论文归档于 [`docs/design/README.md`](docs/design/README.md) 与 [`docs/README.md`](docs/README.md)，共同署名归 [`docs/COMMONS.md`](docs/COMMONS.md)，证据保留各自来源；完整切仓前历史封存于只读标签 `archive/v1-final`。绝不执行 `git prune`、`git gc --prune`、`git clean`；清理不可再生状态前先存入 `refs/salvage/…`。
6. **单一 `main`，多 session 轻量协同。**
   - **一律从最新 `main`（post-v1.0）派生：** 所有新 worktree / 分支必须基于当前 `main` 拉出，严禁从 cutover 前旧 worktree 或旧分支继续 fork；发现旧路径时先核对 `main` 状态。
   - **守护 7 入口洁净结构：** 根目录只保留 `wen/`、`mirror/`、`formal/`、`empirical/`、`docs/`、`README.md`、`THEWAY.md`（外加 `AGENTS.md`、`.github/`）；合入前跑 `python3 -B -O wen/scripts/cutover_verify.py --static-only` 确认无漂移、无断裂链接、无隐私泄露。
   - **互不踩踏与顺序合入：** 并发 session 各自在独立域工作并保留清晰路径边界；合入 `main` 前先 `git merge-tree` / `rebase main` 检查并完成对应单测；涉及公共热点（`empirical/TESTS.md`、`empirical/TESTS.zh.md`、`formal/Dao/Core.lean`、`formal/Dao/Analysis.lean`、`formal/Dao/Test/Axioms.lean`、`docs/README.md`）时按先后顺序串行落盘。
   - **共享的决定只有一个主人：** 几条线都要依赖的决定（规格、命名、先后次序）先由一个主人定下，别的线再在其上动工；跨线的事经过协调者，不各自对话。
   - **检验随改动而定，全量只在大阶段末：** 每次改动只跑所动之处的聚焦检验——所改模块的编译（`lake build Dao.<Module>`）、所改 crate 或测试文件（Wen 单门用 `run_wen4_all.mjs --only <gate>`），合入前加上面的静态门；多分支汇合时编译一次，再跑各分支聚焦检验的并集。全量（`formal` 的 `lake build && lake test`、完整 `run_wen4_all.mjs`、`cutover_verify.py --with-lean` / `--with-cargo`）只在大阶段最后一次合入之后、以及 push 或发布之前各跑一次，其后只重跑红项与聚焦检验。负载下的红项先单独重跑再定性；开跑重型任务前先看是否已有同一任务在跑。汇报写明跑了哪些检验、全量留待阶段末——聚焦证据不称作全量通过。*理由：* 这台机器由许多 session 共用，全量一跑数小时并拖慢所有人；聚焦检验已是该改动的证据。
   - **严禁擅自删除其他 session 的 worktree：** 默认只做抢救（`refs/salvage/…`）、合入与汇报，绝不凭 `ps` 无构建进程或“已合并/基线旧”就对其他 worktree 执行 `git worktree remove`（尤其是当天新建或 24 小时内有活动的 worktree）；确需清理时须先列出清单经 Ren 逐项确认。
   - **算力与内存：** 不设固定的水位线。并发开多少，由执行者看机器当下的状态（负载、内存压力、磁盘空闲）自己定；机器有余量就用起来。
   - **跨模型审阅：** 实质结论经独立跨模型审阅。
7. **默认本地；对外发布与付费算力须授权。** 未经 Ren 明确同意，不 push、不外发、不设许可；付费算力（如 GPU 试验）须经 Ren 明确授权；始终权衡 token、内存与 Lean 编译槽位。

<a id="begin-with-one-relational-unfolding"></a>
## 常用入口

- 核心导读：[`docs/LIVING-SEED.zh.md`](docs/LIVING-SEED.zh.md) · [`docs/ONTOLOGY-100.zh.md`](docs/ONTOLOGY-100.zh.md) · [`docs/KERNEL.zh.md`](docs/KERNEL.zh.md) · [`docs/design/README.md`](docs/design/README.md) · [`docs/COMMONS.md`](docs/COMMONS.md)
- 代码与核验：[`formal/README.md`](formal/README.md) · [`wen/web/README.md`](wen/web/README.md) · [`mirror/README.md`](mirror/README.md) · [`empirical/TESTS.md`](empirical/TESTS.md) · [`THEWAY.md`](THEWAY.md)
- 完整历史档案：`git show archive/v1-final:<path>`

*版本说明（2026-12-10）：在保持 2026-12-06 思想内核与七项原则不变的前提下，随 v1.0 极简 7 入口切仓更新路径引用与轻量单 `main` 协同协议；cutover 前全部旧版完整归档于 `archive/v1-final`。2026-12-11 经 Ren 授权，第 6 条增补检验尺度（聚焦检验为常，全量只在大阶段末）。同日经 Ren 确定：中心的理解由并列的四柱更新为“一个算子，从一个子开始”，开篇增补这一段及其地位，旧命名一句加入四柱，第 2 条增补带见证的辨认结果，第 6 条增补“共享的决定只有一个主人”；工作版图中形式化主干、模世之界与活《文》三条的措辞，待算子落库与保真台账合入后再改。同日稍后经 Ren 点头，开篇这一段按主干审阅第二轮更正：子是单元连同其身里的一点，守线要带“还能走”，合与展不是这个算子的实例；“地位”写明这是标准理论的形式化，并写明“在看不见处掏空底座”作为机制成立、作为无条件的定律不成立。保真台账合入后，按 Ren 事先的同意，工作版图中活《文》一条改为如实的现状与方向；中心落库（`Dao.Core.JointKernel`、`Dao.Core.Unit`）后，同样按事先的同意，工作版图中形式化主干一条改为“一个单元上的一个算子，四柱是条件图谱”，开篇“地位”里的落库状态随之更新；带容许轨迹类的有限日志边界落库（`Dao.Core.FiniteLog`）后，同样按事先的同意，模世之界一条改为带条件的说法：边界恰在容许的轨迹类有前缀分裂之处成立，把一个现实系统认成这一种是辨认。同日经 Ren 的话，删去第 6 条里“swap ≥ 14 GB 时控制并发槽位”的水位线：swap 的存量记的是过去受过的压，不是当下的压力；并发由执行者按机器当下的状态自定。*
