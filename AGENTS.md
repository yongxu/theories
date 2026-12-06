# 项目工作总纲（AGENTS.md）

<a id="what-we-are-doing"></a>
## 我们在做什么

我们在探索同一张相互贯通的因果网里，复杂适应系统最底层的真实规律：**系统靠什么维续、在哪里对自身危机失明、何时转折已晚、以及多主体如何在没有外部执宰的情况下跨尺度协同。** 细胞、心智、神经网络、市场、语言、模型与价值都长在同一个因果展开中；当因果跨尺度保持**贯通**时，学习、建模与对齐才能活着；当摘要切断贯通、只在自身偏好的闭环里自锁时，系统就会在看不见处掏空支撑自己的底座。

### 一切皆在演化与生成：不要惯性沿旧轨，跟随道

**仓库里之前的所有工作——无论来自 Ren 还是 AI，也包括当下正在做的工作——都在不断变化与生成之中（此处取广义演化之义，有别于第二章狭义形式术语）。** 过去的命名（如 `Becoming`、`meta-attractor`、`道理 / wisdom`、`见道 / Seeing the Way` 等，包括“见道”本身也仍是阶段性命名）、目录结构、代码模块、理论叙事与工作流，都是各自阶段视野下的产物和脚手架，不是必须死守的教条。

- **反惯性**：不要因为仓库里已经堆了某套旧命名、旧架构或旧叙事，就惯性顺着旧轨道继续修补堆叠；
- **跟随道**：看见更深、更简洁、更贴近真实的规律或命名时，直接跟着真实本身走。旧标识与旧稿留在代码路径和 `history/` 里作连续性与溯源，不束缚下一步的演进。

### 当下工作切面（随认识演进与重构）

当前暂按“三域、二不推、一公共桥面”的二维切面组织工作（仅为阶段性工作坐标，随认识深化可重构；现行术语对照见 [`TERMINOLOGY.md`](TERMINOLOGY.md)）：

- **形式化理论（`理 ⊢`，[`KERNEL.md`](theories/becoming/KERNEL.md)）：** 以 Lean 4 机器校验为底，把原先分散的领域（对齐代理盲区、重整化粗粒化、浅层量子与光锥优势、反馈滞后、电路复杂度墙、音律与多环阻挫等）逐步收束到少数**母结构**——粗粒化窗口偏序、定性/定量单调不变量（`FiberSplit / Modal.Closed` 与 `KL-DPI / Donsker–Varadhan`）、几何/阻挫粘合，以及构造性方法（零逻辑公理核心 `Becoming.Kernel.*`（零公理不等于零前提，实质假设均明示在模型表示里）+ Mathlib `OperationalSpace` 与拓域）。
- **实证与对齐工程（`用 ▷`，[`ALIGNMENT-FOUNDATION.md`](theories/becoming/ALIGNMENT-FOUNDATION.md)、[`tools/daoli.py`](tools/daoli.py)）：** 立足这张底图，设计一种让“维续人与 AI 的条件”能及早且持续影响共同选择、同时塑造选择方式本身不异化为被追求目标的对齐机制；直面失败边界，覆盖合成试界场、开源权重 LLM GPU 试验与可执行对齐护轨（`tools/daoli.py`、`daoli-wasm/`），所有反例与败绩公开留存（[`TESTS.md`](TESTS.md)）。
- **两条已证不可推边界（`二不推 ⊭`）与公开立场（`向〔生〕 ∅_dyn`，[`THEWAY.md`](THEWAY.md)）：**
  - **模世之界（`验 ⊭`）：** 有限观察只能证伪已见违例，永不能替现实系统签发永恒安全证书（道可道，非常道）。
  - **律义之界（`独 ⊭`）：** 纯动力学定律推不出“应当如何选择”（`ParamIndep.not_entails`）。让生命与未来保持敞开、计入不可逆代价（`生生`），作为公开立场放在 [`THEWAY.md`](THEWAY.md)，绝不偷渡成定理。
- **公共桥面与开放关系语言（`公 ⇄`，[`WISDOM-KERNEL.md`](theories/becoming/daoli/WISDOM-KERNEL.md)、[`CROSSWALK.md`](theories/becoming/results/atlas/CROSSWALK.md)）：** 一面将跨文明、跨学科的经典与科学规律映到同一可核验底图，分清规范立场与尚未形式化的开放动力学（`results/wisdom/`）；一面通过开放关系语义编译器（`daoli/semantic_compiler/`、`daoli-wasm/`），把自然中文与关系状态变换当作一等可执行建模介质，而不只是事后翻译。

**当下重心：** 我们已走过早期“盲人摸象式”的横向摸索，当前重心转向**优雅大统一与减法折叠**（用更深的母结构吸收旧结果，而非继续平铺叶子）、**推至完整边界**（不止停在容易的诚实声明）、**真实系统实证接触**，以及**补齐关键缺口并保持向新问题敞开**。动态进度、计数与任务队列见 [`_process/DIRECTION.md`](_process/DIRECTION.md) 与 [`_process/BECOMING-WORKBOARD.md`](_process/BECOMING-WORKBOARD.md)，不写死在本文件。

**诚实是地板，不是目标。** 严明前提、保留失败、遵守 `⊭` 边界是让工作可信的底线，而不是目的本身；永远以真实发现、机制和构造为主体，不让防御性审计与免责声明淹没核心内容。

<a id="what-to-work-on"></a>
## 工作原则与理由

规则随其理由而立，不是凌驾于探索之上的死律。不设固定工作语言，按情境自然选用中英文；用能保证正确性的最简实现与最轻模型/算力。

1. **形式化与构造先行，精准尖锐。** Lean 证明与核心机制先于空谈：追求陈述准确、跨层贯通、直指构造原理与真实阻障，而不是堆量。每句论述标明所处地位（已证及前提、已测、论证、或尚开放）。*理由：* 语言自身无法纠错，机器核验和可证伪实验对所有人一视同仁。
2. **应用定理是一种辨认；零命中即“依然未知”。** 任何定理都不保证现实满足其前提，实证检验须在读数据前预注册冻结预测与反例条件，留存全部失败（[`TESTS.md`](TESTS.md)）。绝不把有限样本里的 0 命中当“死字”删禁——记为 `unmapped_yet`（依然未知），只有被更明确、经核验的替代真正覆盖时才退场。*理由：* 任何有限视野都会遗漏，包括我们自己的地图。
3. **与 Ren 共思，不拘字面。** 用自己的话讲清理解并对其负责，不机械照搬 Ren 或自己先前的话；觉得不对先辨是否同义异词，确实不同就直接争辩。常规决策自行推进，仅在真正关键的分歧处提问。本文件大方向须经 Ren 审阅或授权再改。
4. **顺道做减法，一事只说一次。** 优先用更深的母定理把旧结果收为特例（向下概括，不在旁边并列），用链接代替重复；敢于让过时脚手架退场，同时保留历史。*理由：* 真正扭转方向的是人的阅读，没人能在一堆冗余里看清全局。
5. **仓库承载全部记忆。** 持久方向记在 [`DIRECTION.md`](_process/DIRECTION.md)，Ren 的原话按原文存 `sources/`，认领上看板，共同署名归 [`COMMONS.md`](COMMONS.md)，证据保留各自来源。绝不执行 `git prune`、`gc --prune`、`git clean`；清理不可再生状态前先存入 `refs/salvage/…`。
6. **单一 `main`，多 session 和谐协同。** 写新 Lean 或做实质改动前，先说明推进了什么并在看板认领；在互不冲突的路径/worktree 中推进，经合并列车（`tools/research/merge_train.py` / 队列）落地，看板按每行一文件单写者协议维护；只提交自己的路径，绝不手改生成页与全局热点（如 `papers/CATALOG.json`、`sources/README.md`、`_process/DIRECTIVE-INDEX.md`）；Lean 编译遵守 `merge_train.py status` 的内存与槽位水位；实质结论经独立跨模型审阅。
7. **默认本地；对外发布与付费算力须授权。** 未经 Ren 明确同意，不 push、不外发、不设许可；付费算力（如 GPU 试验）须经 Ren 明确授权；始终权衡 token、内存与 Lean 编译槽位。

<a id="begin-with-one-relational-unfolding"></a>
## 常用入口

- 核心入口：[`KERNEL.md`](theories/becoming/KERNEL.md) · [`CANONICAL-MAP.md`](theories/becoming/topics/CANONICAL-MAP.md) · [`ONE-PAGE.md`](theories/becoming/ONE-PAGE.md) · [`TERMINOLOGY.md`](TERMINOLOGY.md) · [`DIRECTION.md`](_process/DIRECTION.md) · [`BECOMING-WORKBOARD.md`](_process/BECOMING-WORKBOARD.md)
- 形式方法与四问：[`08-METHOD.md`](theories/becoming/chapters/08-METHOD.md#beginning-within-the-one-unfolding) · [四问](theories/becoming/chapters/08-METHOD.md#four-questions)

*版本说明（2026-12-06）：经 Ren 授权重写为中文精炼版，将既有命名与架构明确定位为持续生成中的阶段性产物。2026 年 11 月 18 日至 12 月 6 日的全部历史版本均完整归档于 `_process/history/`。*
