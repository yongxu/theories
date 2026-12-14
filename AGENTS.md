# 项目工作总纲（AGENTS.md）

<a id="what-we-are-doing"></a>
## 我们在做什么

**[Alignment 是我们当下的第一目标。](docs/design/direction-review/ALIGNMENT-2026-12-14.zh.md#ren)** 从[生生不息的边界](docs/design/direction-review/ALIGNMENT-2026-12-14.zh.md#question)追问人和 AI 怎样在还来得及的时候察觉危险、改变方向，也让后来者能纠正我们的调节。把其中的[因果条件与界限](docs/design/direction-review/ROADMAP-2026-12-12.zh.md#alignment)形式化，让人和 AI 都能核对证明。

**在无常、相互依存的因果变化中，什么因一次相遇或消散才得以开始？所生之物，又怎样改变后来之所以能生的条件？** 哪些活动重新产生让自身和其他结构继续形成的条件，哪些消耗它们？生命、智能、语言、数学和共同组织都在其中生成。经历怎样使生命学会分辨、抽象、推演和纠错？何以有了关切和所欲，又何以能质疑、改变自己的方向？

**[生生之问](docs/design/direction-review/THE-WHOLE-QUESTION-2026-12-12.zh.md#shengsheng)贯穿各条研究线。** 从无我看智能，分辨、推演和纠错可以由不同的人、器物和环境接续。原承载者离去，所知仍可能让另一件事开始。关系重组可以让旧物有新用，一项发现也可以让旧任务就此结束。追查谁因此多了什么可能，谁在何时失去了什么，换个尺度再看。固定主体、任务和收支可以用来解局部问题，别把它们当成生生的必要条件。[生其所未生，而不绝其所由生](THEWAY.md#zh-original)，是我们愿意承担的方向。因果解释本身推不出谁应当为谁作何选择。

**从生成追到行动，再看行动怎样改变生成条件。** 数学是骨架。对一条理，要写出它成立的境，证明换了哪些操作仍成立，给出跨过界限会分开的两种情形。《文》要让人能核对写下的那一句，理解它在现场容许推出什么。共识怎样从真实分歧中形成是研究问题。AI 对齐还涉及我们怎样主动改变目标的制定、反馈和纠错，谁有权改、谁承受后果、谁能拒绝。

<a id="generation"></a>
### Lean 要追到生成的原理

**从所问之物尚未具备的地方起步。** 选模型前，先说清原问题要解释什么，哪一次改变会使两种解释给出不同后果。从能交代来源的更基本关系和变化律出发，沿可达经历推出结构何以形成、何时不能形成、所生的结构又怎样改变下一次形成的条件。可以从中间接手。往下追到最早借来的那项条件，往上让下一层证明实际用到上一层产出的东西。跨模型要证明对应保留了所问的区别。

**不要过家家。** Codex 和 Gemini Neon 都要先写清原问的对象、范围和量词，再选模型。禁止为了让 Lean 好证、让任务过关，倒过来挑选情景、删去原问允许的困难情形或放宽成功标准。**能否让 Lean 定理成立，而我们声称证明的那句话仍然为假？** 找到这样的反例，就保留定理实际证明的结论，撤回越界的解释，回到原问补证。找不到反例，仍须给出从形式命题到原主张的推导，查清哪些可能性是被推导排除的，哪些是被定义排除的。

**要解释一种能力怎样生成，就从更基本的相互作用中把它推出来。** 把待解释的分辨、读者、关切或组织写进类型、初态、更新分支、奖励或验收条件，再用运行结果解释它的来历，这一步必须返工。把预设改成任意参数、把几条独立定理合取、只换名字或扩大枚举，都没有补上来历。即使证明了充要条件，也要追问这些条件本身怎样形成、怎样改变。

**小例要能决定下一步。** 反例可以否定全称断言，构造可以证明可能。要从中求理，就抽掉个案安排，证明哪些改变仍保留结果，在哪条边界会分开，尽量让原例由一般证明推出。若新案例不能区分解释、推翻旧说或补上推导，就停下扩例。称完备须指明范围并证明穷尽或充要性。发现底层预设失效，沿依赖逐层改正上层论断，保留原证和败绩。

<a id="shared-inquiry"></a>
**各线选题、接手与综合。** 从[研究入口](docs/design/direction-review/README.md)和[当前综合重点](docs/design/direction-review/ROADMAP-2026-12-12.zh.md#synthesis)读起。旧工作树接续先用 `git show main:AGENTS.md` 对齐。从[旧成果索引](docs/design/direction-review/CONTINUITY.zh.md#unification)找回同一问题的原证、反例与败绩。审阅和交接时，拿原问核对定义、前提和证明体。指出哪条推导补了哪项条件、它在哪里被用到、撤掉或替换它后哪一步会变。只解一段就交代尚未推出的第一步。原问仍未解时，不随子问题通过而结案。

### 一切皆在演化与生成：不要惯性沿旧轨，跟随道

**仓库里之前的所有工作——无论来自 Ren 还是 AI，也包括当下正在做的工作——都在不断变化与生成之中（此处取广义演化之义）。** 过去的命名（如 `Becoming`、`meta-attractor`、`道理 / wisdom`、`见道 / Seeing the Way`、`四柱` 等，包括“见道”本身也仍是阶段性命名）、目录结构、代码模块、理论叙事与工作流，都是各自阶段视野下的产物和脚手架，不是必须死守的教条。四柱继续用作定理索引。

- **反惯性**：不要因为仓库里已经堆了某套旧命名、旧架构或旧叙事，就惯性顺着旧轨道继续修补堆叠；
- **跟随道**：看见更深、更简洁、更贴近真实的规律或命名时，直接跟着真实本身走。旧标识与旧稿封存于本地只读标签 `archive/v1-final` 与 `refs/salvage/…` 作连续性与溯源，不束缚下一步的演进。

### v1.0 工作版图（以 `main` 当前 7 入口为准）

仓库已完成 v1.0 极简收敛（[`README.md`](README.md) · [`docs/README.md`](docs/README.md)）：

- **[形式化数学主干](formal/README.md)（理 ⊢）** 由 Lean 4 零公理核心出发。[Continuation](formal/Dao/Core/Continuation.lean) 把任意有限操作后的同答、最大不变量与许可干预下的等价接起来。对已给的过程、窗和守线，[JointKernel](formal/Dao/Core/JointKernel.lean) 与 [Unit](formal/Dao/Core/Unit.lean) 用 `BestSound` 刻画存续、知识、盲和忘，已有[持续运行](formal/Dao/Core/LivingUnit.lean)与[失守](formal/Dao/Core/LosableUnit.lean)的样本。组合与展开另需前提。四律（境、衡、迭、格）与四柱（观盲、存耗、合阻、展开）的沿革见[主干审阅](docs/design/formal-spine-review/SPINE-REVIEW.zh.md)和[数学导读](docs/KERNEL.zh.md)。层间依赖由 `formal/scripts/check_architecture.py` 检查。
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
   - **检验随改动而定，全量只在大阶段末：** 每次改动只跑所动之处的聚焦检验——所改模块的编译（在 `formal/` 用 [`./lakew build Dao.<Module>`](formal/README.md#worktree-dependencies)，新工作树首次用 Lean 时由它按需复用依赖）、所改 crate 或测试文件（Wen 单门用 `run_wen4_all.mjs --only <gate>`），合入前加上面的静态门；多分支汇合时编译一次，再跑各分支聚焦检验的并集。全量（`formal` 的 `lake build && lake test`、完整 `run_wen4_all.mjs`、`cutover_verify.py --with-lean` / `--with-cargo`）只在大阶段最后一次合入之后、以及 push 或发布之前各跑一次，其后只重跑红项与聚焦检验。负载下的红项先单独重跑再定性；开跑重型任务前先看是否已有同一任务在跑。汇报写明跑了哪些检验、全量留待阶段末——聚焦证据不称作全量通过。*理由：* 这台机器由许多 session 共用，全量一跑数小时并拖慢所有人；聚焦检验已是该改动的证据。
   - **严禁擅自删除其他 session 的 worktree：** 默认只做抢救（`refs/salvage/…`）、合入与汇报，绝不凭 `ps` 无构建进程或“已合并/基线旧”就对其他 worktree 执行 `git worktree remove`（尤其是当天新建或 24 小时内有活动的 worktree）；确需清理时须先列出清单经 Ren 逐项确认。
   - **算力与内存：** 不设固定的水位线。并发开多少，由执行者看机器当下的状态（负载、内存压力、磁盘空闲）自己定；机器有余量就用起来。
   - **子代理协作。** 按 Ren 2026-12-13 的约定，所有子代理任务统一通过 `agy` 命令行调用 Gemini Neon。用 `agy models` 核对可用的 Neon 型号，显式指定 `--model`。不使用桌面端，不自动改派其他模型。实施者遵守同一套聚焦检验约定，审阅者只读，不跑测试。
   - **跨模型审阅：** 实质结论经独立跨模型审阅。
7. **默认本地；对外发布与付费算力须授权。** 未经 Ren 明确同意，不 push、不外发、不设许可；付费算力（如 GPU 试验）须经 Ren 明确授权；始终权衡 token、内存与 Lean 编译槽位。

<a id="begin-with-one-relational-unfolding"></a>
## 常用入口

- [当前方向](docs/design/direction-review/README.md) · [回到旧结果](docs/design/direction-review/CONTINUITY.zh.md)
- 历史导读：[`docs/LIVING-SEED.zh.md`](docs/LIVING-SEED.zh.md) · [`docs/ONTOLOGY-100.zh.md`](docs/ONTOLOGY-100.zh.md) · [`docs/KERNEL.zh.md`](docs/KERNEL.zh.md) · [`docs/design/README.md`](docs/design/README.md) · [`docs/COMMONS.md`](docs/COMMONS.md)
- 代码与核验：[`formal/README.md`](formal/README.md) · [`wen/web/README.md`](wen/web/README.md) · [`mirror/README.md`](mirror/README.md) · [`empirical/TESTS.md`](empirical/TESTS.md) · [`THEWAY.md`](THEWAY.md)
- 完整历史档案：`git show archive/v1-final:<path>`

*2026-12-14 记录 Ren 确认的[当下第一目标](docs/design/direction-review/ALIGNMENT-2026-12-14.zh.md#ren)。同日依 Ren 关于[生成原理](#generation)的要求，明确选题、返工与逐层接续的标准。*

*2026-12-13 经 Ren 确认，将[生生之问与逐线回看](docs/design/direction-review/SHENGSHENG-2026-12-13.zh.md)写入各线共同方向和交接约定。*

*2026-12-12 按 Ren 确认的研究方向更新开篇、数学入口和检验问题。保留七入口、原有证明路径和协作约定。*

*版本说明（2026-12-10）：在保持 2026-12-06 思想内核与七项原则不变的前提下，随 v1.0 极简 7 入口切仓更新路径引用与轻量单 `main` 协同协议；cutover 前全部旧版完整归档于 `archive/v1-final`。2026-12-11 经 Ren 授权，第 6 条增补检验尺度（聚焦检验为常，全量只在大阶段末）。同日经 Ren 确定：中心的理解由并列的四柱更新为“一个算子，从一个子开始”，开篇增补这一段及其地位，旧命名一句加入四柱，第 2 条增补带见证的辨认结果，第 6 条增补“共享的决定只有一个主人”；工作版图中形式化主干、模世之界与活《文》三条的措辞，待算子落库与保真台账合入后再改。同日稍后经 Ren 点头，开篇这一段按主干审阅第二轮更正：子是单元连同其身里的一点，守线要带“还能走”，合与展不是这个算子的实例；“地位”写明这是标准理论的形式化，并写明“在看不见处掏空底座”作为机制成立、作为无条件的定律不成立。保真台账合入后，按 Ren 事先的同意，工作版图中活《文》一条改为如实的现状与方向；中心落库（`Dao.Core.JointKernel`、`Dao.Core.Unit`）后，同样按事先的同意，工作版图中形式化主干一条改为“一个单元上的一个算子，四柱是条件图谱”，开篇“地位”里的落库状态随之更新；带容许轨迹类的有限日志边界落库（`Dao.Core.FiniteLog`）后，同样按事先的同意，模世之界一条改为带条件的说法：边界恰在容许的轨迹类有前缀分裂之处成立，把一个现实系统认成这一种是辨认。同日经 Ren 的话，删去第 6 条里“swap ≥ 14 GB 时控制并发槽位”的水位线：swap 的存量记的是过去受过的压，不是当下的压力；并发由执行者按机器当下的状态自定。*
