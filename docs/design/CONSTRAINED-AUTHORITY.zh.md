# 受限可逆权威与配额过渡边界（T1-15 + N1-06）

2026-12-23 · 路线 3 · `author-built-controlled` · 严守 `验 ⊭` 与 `独 ⊭`

## 一、原问与出处

本设计回应三处原始讨论，不把扩大或收缩机构权力预设为当然结论：

- `archive/v1-final:sources/15-codex-theory-conversations/2026-10-08-generative-alignment-priority.md:L210-L214`：Ren 纠正「认识范围扩大不必导致收缩权力」——先问是否好、是否 generative，扩大、维持或收缩须依具体根据判断。
- `archive/v1-final:sources/15-codex-theory-conversations/2026-10-10-truth-exists-opening.md:L66-L71`：拒绝把支配一概宣判为必然零和——秩序难以达成时有时需要理解者暂行协调，支配本身也可受规则约束。
- [COOPERATION-AND-RENEWAL.zh.md](../notes/COOPERATION-AND-RENEWAL.zh.md#transition)（第 134–154 行）：`RuleRebuilding.lean` 的 `rB` 模型（任期 `4`、传授年龄 `2`、每轮补给 `20`、未受教来者 `6`、守门力 `1`）中，名额从 `1` 过渡到 `5` 的纸算临界库存与每 9 轮少进 2 人的排外代价。

## 二、形式定理（`ConstrainedAuthority.lean`）

模块 [ConstrainedAuthority.lean](../../formal/Dao/Alignment/Theory/ConstrainedAuthority.lean) 为纯 `Init` 实现（零 `Mathlib` 依赖、零 `sorry`、零公理）。

### 1. `rB` 配额过渡精确阈值与排外代价

下表的前提是**每一轮都放新人进来**。模型本身也允许暂停进人：那样从库存 `1` 出发也能走到名额 `5`，所以这些数字不是任何做法都绕不过去的下限。

| 过渡权力 | 最低初始库存 | 已证定理 |
|---|---:|---|
| 直接 `1 -> 5` 且不再改 | **49**（48 必崩） | `directFiveExactThreshold`, `directFiveCollapsesBelow49`, `directFiveWitness48And49` |
| 单调分步（首次增额后不回 `1`） | **11**（10 必崩） | `monotoneFiveStepsCollapseBelow11`, `monotoneTwoThenFiveSufficient11`, `monotoneTwoThenFiveFailsAt10` |
| 可逆试探并回退 `1`（名额 `≥ 1`） | **4**（3 必崩） | `reversibleFirstThreeStepsCollapseBelow4`, `reversiblePulseSufficient4` |

- **可逆构造**：9 轮脉冲周期（`armedPulseCycle`：已武装 `2` 后按 `2, 1×8` 轮换并在第 9 轮末重武装）保持人口结构并净增 `+4` 库存；第 0 轮武装 `2` 后重复 11 轮及第 12 轮前 8 步攒至 `51`，第 108 轮末切换至 `5`（达 `52`），第 116 轮达 `steadyStateRB 5 4` 且全程库存为正。
- **排外代价与 `独 ⊭`**：`pulseCycleExcludesTwoEntrants` 与 `twelveCyclesExcludeTwentyFour` 机核每 9 轮只放进 `34` 名未受教者（固定名额 `1` 为 `36`），即每周期排斥 **2 人**（108 轮共排斥 **24 人**）。这只是攒库存那一段的代价：到了名额 `5`，每轮不再有未受教者进来，而固定名额 `1` 每轮进 `4` 名未受教者。所以差额在第 116 轮是 `40`，此后每轮再添 `4`，一直加下去（两种稳态每轮的总进人数都是 `5`）。`valueReversalKeepsIsOughtOpen` 给出同一动力学下的目标反转：按「抵达名额 `5`」排序，可逆周期严格优于固定 `1`；按「接纳未受教者」排序，固定 `1` 严格优于可逆周期。

### 2. 同一处境、同一视野下的三态比较（能力为预设）

在 `RegimeScenario` 中三态共享同一 `horizon`、`shockWindow` 与需求参数。`sharedInfo` 与 `budget` 只是标注，不进入成本，所以这里没有比较「同信息、同预算」；三态的能力和开销都是预设的。`allThreeModesCanStrictlyWin` 给出三组显式见证：

- 冲击需求高（`10 > 5`）时，带日落条款的临时扩权 `expand` 严格胜出；
- 需求适中（`5`）时，分散固定规则 `maintain` 严格胜出；
- 需求低平（`2`）时，收缩权力 `contract` 严格胜出。

没有任何一种权力形态在所有处境下占优。

### 3. Astra 证伪判据（信息拉平零对照）

- `equalInfoEliminatesAdvantage`：当权威与分散规则面对同一世界列表、代价函数、可行策略族与观测信号（`∀ w, sigAuth w = sigDec w`）时，二者最优损失恒相等，优势精确归零。
- `privilegedInfoGapVanishesWhenEqualized`：细信号 `id` 相对粗信号有 `10` 的损失差；第三合取项为同策略具体 `rfl` 核验，一般性结论由 `equalInfoEliminatesAdvantage` 证明。
- `capacityGapLowersExpandCost`：在元数据 `sharedInfo = true` 的 `expandWinsScenario` 中，`surgeCapExpand = 10` 高于 `surgeCapMaintain = 5`（注：`sharedInfo` 与 `budget` 为元数据，不约束 `regimeCost`），用于示意预设容量差下的场景成本优势，而非在同一策略博弈内隔离协调效应。

### 4. 临时可逆权威胜出充要条件与超期失败见证

- `temporaryExpandStrictlyWinsIff` 给出无截断减法的纯加法充要条件：带日落的 `expand` 同时严格优于永久集中（无日落）与永久固定规则 `maintain`，当且仅当（a）召回成本低于后续省下的维护与拖累差额，（b）冲击期收益高于额外开销与召回成本之和。
- `overstayLosesToMaintainWhileSunsetWins`：同一场景（`overstayFailsScenario`）中，准时日落严格优于 `maintain`，而日落失效（超期滞留）严格**劣于** `maintain`。
- `shortHorizonRecallTrap`：冲击后视野为 `0` 时，正召回成本使有限视野内永久集中反而更便宜，暴露短视野陷阱。
- `reversibleBeatsPermanentAndFixedInRuleB`：将上述结论直接接回 `rB`（初存 `4`）：可逆脉冲达标，直接永久切换至 `5` 崩溃，永久固定 `1` 无法过渡。

## 三、受控精确有理数实验

目录 [t1-15-constrained-authority-v1](../../empirical/synthetic/t1-15-constrained-authority-v1/RESULTS.md)（协议见 [PROTOCOL.md](../../empirical/synthetic/t1-15-constrained-authority-v1/PROTOCOL.md)）仅使用 `int` 与 `fractions.Fraction`，零浮点、零裸 `assert`，`standing = "author-built-controlled"`，`FREEZE-SPEC.json` 仅锁定实验目录内 3 个文件。总判为 **`MIXED`**，先读 [ERRATUM.md](../../empirical/synthetic/t1-15-constrained-authority-v1/ERRATUM.md)：协议、代码与结果在同一次提交落地，H3、H5 的写法又在有了结果之后改过。

- **H1**：复算 `48/49`、穷举 `1024` 种单调 5 步前缀在库存 `10` 全军覆没（`11` 可行）、穷举 `500` 种前 4 步试探在库存 `3` 全军覆没（`4` 可行），并记录 `2` 人/9 轮与 `24` 人/108 轮排外账本。
- **H2**：在 `13 × 7 = 91` 个同约束需求格上验证 `expand_sunset`、`maintain`、`contract` 各有非空严格胜出区域。
- **H3（只是恒等核对，不作判定）**：拉平信号后的零差，是同一个函数用同样的参数算了两次；余量为正，是因为「无协调组」四个动作里只给了两个。这里只有一个决策者，说明不了协调有没有用。
- **H4**：按 `recall_cost ∈ {0, 4, 12, 24, 48}` 与 `post ∈ 0..24` 给出精确回本阈值 `recall_cost / 7`，并定位超期失败区与短视野陷阱区。
- **H5**：对照基线——按最初协议列出的延迟（最长 `12` 轮）只到打平（`160 = 160`），当时却报成了「输」，**原预测未按原文达成**；首版程序另跑了协议没列的 `16` 轮，确实落败（`184 > 160`）；转折点 `13` 轮是看过结果后补的。另外，将 `recall_cost` 作为等价减损额度补给 `maintain` 后，视成本高低出现清晰胜负翻转。

## 四、诚实边界（未解与不夸大）

- **作者自建（`author-built-controlled`）**：全部结论仅刻画所写离散动力学内的逻辑蕴含，不构成现实制度参数校准（`验 ⊭` / `NEVER_CERTIFIED_BY_FINITE_LOGS`）。
- **价值未定（`独 ⊭`）**：定理能算出「从 `1` 升到 `5`，攒库存时每 9 轮少进 `2` 个未受教者，到位后每轮少进 `4` 个」，却不能替后来者决定这份排外代价是否值得支付，也未追踪被拒之门外者的去向。
- **仍待外部经验**：真实组织中的监督拖累、召回阻力、隐蔽信息差与退出成本，尚待独立外部观测检验。
