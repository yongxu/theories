# 动力学图集一页速查（归类 · 前提 · 反例）

2026-12-22 · 面向遇到现实动力学时快速查归类、查出口前提与查结构性反例。归档总表在 `archive/v1-final:theories/becoming/results/atlas/ATLAS.md`、`TERRAIN.md`、`JOINS.md` 与 `SITUATIONS.md`；本页仅作检索索引，**不要求为每一族在 `main` 重建对应 Lean 模块**。

## 1. 八族 272 条动力学总表

| 族 | 英文原名 | 数量（无出口） | 核心结构 | `main` 现役入口 | `history/query.py` 检索词 / 归档页 |
|---|---|---:|---|---|---|
| **A** | Absorption and ending | 34 (7) | 吸收域、不可逆折损、耗尽与截止线 | [`Deadlines.lean`](../../formal/Dao/Core/Dissipation/Deadlines.lean) · [`ReservePool.lean`](../../formal/Dao/Core/Dissipation/ReservePool.lean) | `dissipation` · `archive/v1-final:theories/becoming/results/atlas/families/a.md` |
| **B** | Drains beyond what couples in | 38 (8) | 耦合闭包之外的隐性耗损、外溢与重优化失血 | [`FiniteLog.lean`](../../formal/Dao/Core/Kernel/FiniteLog.lean) · [`CostlyGenerativity.lean`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean) | `becoming` · `archive/v1-final:theories/becoming/results/atlas/families/b.md` |
| **C** | Capture of the selection | 24 (7) | 选择俘获、规则反噬与元吸引子锁死 | [`EndogenousLockIn.lean`](../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean) · [`CompoundingLockIn.lean`](../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) | `capture` · `archive/v1-final:theories/becoming/results/atlas/families/c.md` |
| **D** | Locks of knowing | 47 (6) | 认知锁闭、训练可读面盲区与模型内不测 | [`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean) · [`InquiryBoundary.lean`](../../formal/Dao/Alignment/Theory/InquiryBoundary.lean) | `lock` · `archive/v1-final:theories/becoming/results/atlas/families/d.md` |
| **E** | Waiting and reciprocity | 11 (4) | 等待、暂停、互惠与先动/后动承受代价 | [`COOPERATION-AND-RENEWAL.zh.md`](../notes/COOPERATION-AND-RENEWAL.zh.md) · [`MutualReading.lean`](../../formal/Dao/Alignment/Theory/InquiryReading.lean) | `mutual` · `archive/v1-final:theories/becoming/results/atlas/families/e.md` |
| **F** | Cycles and alternation | 26 (17) | 周期、交替、环流、超调与相位锁定 | [`MetastabilityAndFlux.lean`](../../formal/Dao/Analysis/Dynamics/MetastabilityAndFlux.lean) · [`VortexAndRepair.lean`](../../formal/Dao/Alignment/Theory/VortexAndRepair.lean) | `cycle` / `blanket` · `archive/v1-final:theories/becoming/results/atlas/families/f.md` |
| **G** | Closure and stagnation | 20 (1) | 封闭停滞、刹车锁定与停机僵化 | [`OpenBoundaryDiscovery.lean`](../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) · [`BrakeReview.lean`](../../formal/Dao/Alignment/Theory/BrakeReview.lean) | `closure` · `archive/v1-final:theories/becoming/results/atlas/families/g.md` |
| **H** | Kept regions, renewal, generation | 72 (14) | 保域、跨季更新、接续与生生条件 | [`MultiSeasonRegen.lean`](../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) · [`InquiryRenewal.lean`](../../formal/Dao/Alignment/Theory/InquiryReading.lean) | `renewal` · `archive/v1-final:theories/becoming/results/atlas/families/h.md` |

> 检索用法：在仓库根运行 `python3 -B -O history/query.py <检索词>`（加 `--all` 同步查分支与 `refs/salvage/`；加 `--dynamics` 只读按需检索 `archive/v1-final:theories/becoming/results/atlas/entries/dynamics.json` 卡片字段，不解包到 `HEAD`）；查阅完整条目用 `git show archive/v1-final:theories/becoming/results/atlas/families/<a..h>.md`。

## 2. 四级出口逻辑强度、`drops` 释放与不完备披露

**四级出口强度**（`TERRAIN.md`，多步串联路径的强度由最弱一步决定，从强到弱）：

| 强度 | 逻辑含义 | 误读红线 |
|---|---|---|
| `exact` | 充要条件（离开/留住当且仅当满足该条件） | 仅在所列全部前提成立时等价；换模型须重证 |
| `sufficient` | 充分条件（满足即保证离开原动力学） | 串联多步时不自动验证上一步终点满足下一步前提 |
| `witness` | 构造见证（仅证明存在一条能离开的轨迹，无一般条件，占 `194/497`） | 不能外推为「现实中一般都能离开」 |
| `necessary` | 必要条件（离开必经之槛，不保证离开会发生） | 满足必要条件不等于已经脱困 |

- **无定律出口**：另有 `17/497` 条出口未由 Lean 定理支撑（标 `argued / conjectured / reading / open`），排序低于上述四级。
- **`drops` 前提释放**：标明离开原动力学必须**放掉哪条前提**（`335/497` 条出口显式标注 `drops`；未标注者表示在原前提内即可离开）。改设计时先看目标出口 `drops` 了什么，再判断现实里能否真正放掉它。
- **`JOINS.md` 不完备披露**（按 `archive/v1-final:theories/becoming/results/atlas/JOINS.md` 实测，图集只做索引、不增添新证）：
  - **`64/272` 条动力学没有任何出口**（尤以 F 族 `17/26`、H 族 `14/72` 居多）；
  - **`37/176` 项检验未通过任何路径连通到记录或动力学**（仅 `80/176` 绑定到动力学、`64/176` 精确连通单测目录）；
  - 另有 `309/793` 条现役定理记录未被图集引用、`26/131` 条跃迁未填两端（`105/131` 已填），理论图 `0/3,880` 节点对应图集对象。

## 3. `SITUATIONS.md` 前提核对卡（`met / failed / not checked`）用法

`archive/v1-final:theories/becoming/results/atlas/SITUATIONS.md` 收录 4 例情景读法（奖励模型流水线、迭代 RLHF/RLAIF、评测基准优化、多主体部署滞后），其地位明确为 `reading`（`model` 类场景不构成现实证据）。把一条图集定律套到现实处境前，按三步走：

1. **先画耦合再算盲区**：写出主体、条件与耦合边，算出每个读者的**耦合闭包**与**闭包之外**（被行动触及、却无路径回流到读者的部分）；集合只如实反映所写耦合。
2. **逐条给前提打标**：对照所引定律的每项前提，只标 **`met` / `failed` / `not checked`**（例如奖励模型流水线中几乎全部前提都是 `not checked`，仅角色归属 `a member of the part` 为 `met`）。
3. **后判出口，不越级**：只有前提经核实后才评估出口为 **`open` / `closed` / `not read`**；凡前提标为 `not checked`，严禁在结论中按定律已生效来立论。

## 4. 两条必带前提的结构性反例锚点

### 反例 1 · 同步离散化下连续环流破坏马尔可夫毯条件独立
- **出处**：[`LinearBlankets.lean`](../../history/pieces/life-and-ecology/lean/free-energy/LinearBlankets.lean#L725-L820)（命名空间 `Autonomous`，核心定理 `precision_zero`、`em_coupling_form`、`em_loses_internal_external`、`em_keeps`）。
- **结论**：4 维线性系统（外/感/动/内，`B = (I - Q) P`）同时满足稀疏耦合（`sparse`）、逐项未读（`termwise`，2023 文 eq. 9）与自主态无跨界环流（`autonomous`，footnote 13），其连续稳态精度矩阵内外元为零（`P 3 0 = 0`），且同步 Euler–Maruyama 离散轨迹仍只经感觉态耦合（`em_coupling_form`）；但只要内部存在环流（`Q 3 2 ≠ 0`），在步长 `h = 1/10` 下离散稳态精度变为 `emM 3 0 = -27800 / 984581 ≠ 0`，**统计意义的条件独立毯破裂**（对比：无环流 `Q = 0` 时 `em_keeps` 保持内外元为零）。
- **必带前提**：线性漂移 `dx = -B x dt + √(2D) dW`、稳定矩阵与高斯稳态（精度零元 ↔ 条件独立依赖高斯分布与正定协方差 `Matrix.PosDef`）、以及**同步 Euler–Maruyama** 离散采样方案；不得脱去采样与线性高斯前提夸大为“所有离散实现均破坏马尔可夫毯”。

### 反例 2 · 3 态残差分组不自动缩减盲区直径
- **出处**：对归档 [`EmpiricalSeamDiscovery.lean`](../../history/pieces/alignment-and-governance/lean/unification-frontiers/UnificationFrontiers/EmpiricalSeamDiscovery.lean#L226-L235)（`dc5_residual_split_strictly_shrinks_blind_spot`）的对抗反例。
- **构造**：同一粗观测纤维下取 3 个状态 `A(pred=1, act=0, |res|=1)`、`B(pred=1, act=1, |res|=0)`、`C(pred=1, act=2, |res|=1)`，原纤维实际值跨度（直径）为 `|2 - 0| = 2`。
- **结论**：按无符号残差阈值 `|res| ≤ 0` 切分，得 `{B}`（直径 `0`）与 `{A, C}`（直径 `|2 - 0| = 2`），最坏子格直径**不缩**。残差离散能见证纤维分裂（`FiberSplit`），但**不自动给出缩直径切分**；原定理之所以能证严格缩直径，是因为前提 `hAlign : ∀ x ∈ xs, split x = true ↔ f x ≤ mid` 已经预设了按潜变量单调对齐的切分。
