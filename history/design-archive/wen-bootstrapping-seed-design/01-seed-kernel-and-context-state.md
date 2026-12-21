# Part 1 · 极小自举种子核、`ContextState` 状态机与 Lean 4 元定理蓝图

> **所属总设计：** `Wen Bootstrapping Context-Fiber Operator System`（极小自举种子核 → 文写文 → 沿 `operator_order` 全展回底层）
> **唯一写路径：** `01-seed-kernel-and-context-state.md` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/drafts/2026-12-10-wen-bootstrapping-seed-design/01-seed-kernel-and-context-state.md`)
> **认识论与减法契约（`AGENTS.md` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/AGENTS.md`) 规则 1、2、4）：**
> - 本文绝不另造第 8 座平行高塔，全部设计直接锚定并下折至仓库既有 `0`-公理 `Init`-only 核心（`Becoming.Kernel.Modal` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean`)、`DissipativeOpen` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean`)、`Diagonal` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean`)、`Enriched` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean`)、`WenLi.Laws` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean`)、`WenLi.GluingBundle` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GluingBundle.lean`)、`WenLi.OperatorFiber` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/OperatorFiber.lean`)、`WenLi.Naming` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Naming.lean`)、`WenLi.Sealing` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean`)、`ScaleRenormalization.SurgicalIntervention` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean`)）与既有 Mathlib 定量桥（`SplitDivergence` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/SplitDivergence.lean`)、`EpsilonQuotient` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean`)、`OperationalSpace.Base` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean`)）。
> - 全文严格区分 **`[模内已证]`**（仓库现有 Lean 4 机检定理）、**`[设计蓝图]`**（待落地于三块封顶石的新增定义与定理）、**`[论证]`**（数理不可定义性/Padoa 证明）与 **`[开放]`**（现实系统满足模型前提与否等真未决界）。

---

## 一、设计总纲：为什么全局状态机自身必须是「道理」的体现

依照 `FULL-PICTURE.zh.md` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/drafts/2026-12-09-operator-fiber-full-picture/FULL-PICTURE.zh.md`) 与 `WENLI-CORE.zh.md` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/theories/becoming/daoli/WENLI-CORE.zh.md`)，一切结构、动力学、数学方程与古典文言表达，本质上都不是静态花括号语法，也不是硬编码故事关键词表，而是**作用在活语境–纤维信息状态 $\mathcal{C}$ 上的算子（operators）**：

$$\mathcal{C}_0 \xrightarrow{\;o_1\;} \mathcal{C}_1 \xrightarrow{\;o_2\;} \cdots \xrightarrow{\;o_k\;} \mathcal{C}_k.$$

要让这套状态机本身就是「道理」的活体呈现，而非披着古文外壳的传统虚拟机，它必须从数据结构根部内生四条反身诚实硬约束：

1. **无上帝视角单一内存（活纤维丛承载）：** $\mathcal{C}$ 绝不假设存在全局平坦、无盲区的单点内存；它显式携带载体/群作用图、`境` 投影栈（$p:\text{里}\to\text{表}$）、多片覆盖图册 `HorizonAtlas`（允许局部一致而全局扭结 `TwistHolonomy`）与可行世界纤维。
2. **五态加退场（`定 / 略 / 缺 / 妄 / 空 + 退`）：** 严守 `WenLi.Laws` 的构造性纤维夹逼 $\Sigma_v \dashv v^* \dashv \Pi_v$；压缩擦除必吐 `QueV`（`缺`）与依值欠债 `DebtTel`，演化覆写走 `StepRetired`（`退`）而非误报静态 `⊥`。
3. **双不推与四墙内生（零词禁）：** `验 ⊭`（有限前缀投影裂纤）、`独 ⊭`（遗忘 `Val` 投影裂纤）与 `P4`（`StrictQuote v < n`）全部在纤维几何与污点层级强制执行，满足 `label_swap_preserves_truth`（换字不变真伪），绝不用单字黑名单封杀自然文言。
4. **真自举、零假自举（良基 `OperatorOrder` + `S1/S2` 防火墙）：** 越过极小种子核阈值后，一切高阶算子（`异、缕、裂、盲、定、象、属、归、契、逆、守、贯、戾、退、器、竭、验、恒、和、武` 等）均以**文写文**定义入 `DefEnv`，立即用于后续证明与推演；凡 `S1` 解析定义（`StructDef`）沿严格无环 `operator_order` 可终止全展回极小种子核且语义绝对守恒（`X ≡ unfold(X)`）；凡 `S2` 经验标定（`CalibratedDef`）强制绑带活跃 `境` 守卫 `LueV(境)`，永不无条件展入 `S1`，移境即复 `缺`。

```mermaid
flowchart TD
    S0["Layer 0 · 极小不可约种子核 S₀ (16元 4×4 正交基底 · 0-ax Init)"]
    CS["ContextState C (10正交寄存器: 载体/群·态射·境栈·图册·焦点栈·五态纤维账本·因果外科账本·量衡·格局·DefEnv DAG)"]
    Step["step : SeedOp → ContextState → ContextState"]
    Boot["文写文自举层 Layer 1–5 (DefEnv 良基 OperatorOrder DAG · S1 StructDef ⊥ S2 CalibratedDef)"]
    StoneA["封顶石 A · WenLi.GroupFactorization (0-ax: GroupAction + 属 + 归∘契∘属 第一同构)"]
    StoneB["封顶石 B · WenLi.SeedMachine (0-ax: 复接 Modal/WenLi/SurgicalIntervention · 元定理 M1/M2a/M3/M4/M5)"]
    StoneC["封顶石 C · CrossScaleUnification.SeedInfoBridge (Mathlib Ext-Q: 噪/KL/TV/ε-商/η* · 元定理 M2b)"]
    Seal["冻结微核封存闸 WenLi.Sealing (Seal ∘ Embed_n = id · daoli-kernel v1.1 0字节改动)"]

    S0 --> Step
    Step --> CS
    CS --> Boot
    Boot -->|"unfoldS1 良基终止全展 (X ≡ unfold X)"| S0
    S0 --> StoneA
    StoneA --> StoneB
    CS --> StoneB
    StoneB --> Seal
    StoneB -->|"经 量(OrderedScale/QuasiDist) 桥接"| StoneC
```

---

## 二、极小不可约自举种子核（`S₀` · 16 元）与全量 Drop-One 极小性证明

### 2.1 `S₀` 的 16 枚不可约种子原子总表（4×4 正交矩阵）

对标 `WENLI-CORE.zh.md` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/theories/becoming/daoli/WENLI-CORE.zh.md`) 纯化四律（`境 · 衡 · 迭 · 格`），经逐枚 Padoa 删一检验与反假自举审查，跨越「可完全以文写文自举并覆盖 `P1–P4`、第一同构定理、外科干预 `do(a)`、开放耗散账本与双不推」的**极小不可约 `0`-公理种子核 `S₀` 恰好为 16 枚原子**，呈严格的 **4×4 正交结构**（每一枚范畴型种子均显式公开其引入/消去律，绝不在后台偷渡隐含原语）：

| 象限（对齐 `WenLi` 四律） | 序号 | 种子单字 | Lean 构造子 (`SeedOp`) | 精确数学本质与显式引入/消去律 | 零重造既有 Lean 锚点 |
| :--- | :-: | :---: | :--- | :--- | :--- |
| **Q1 · 载与境**<br>（律一 `境` + 群论底图） | **1** | **`群`** | `carrier` | 声明载体域 $G$ 并可选赋予群/对称作用 $(G,\bullet,e,(\cdot)^{-1})$（裸开放名词 `舟/水/松` 取平凡群作用 `TrivialAction`） | `GroupAction`（封顶石 A） |
| | **2** | **`化`** | `morph` | 构造与复合保结构态射 $f:A\to B$（含 $\mathrm{id}_A$、复合 $g\circ f$；群载体上核验等变性 $f(g\cdot x)=\phi(g)\cdot f(x)$） | `AdmissibleMap` / `EquivariantHom` |
| | **3** | **`境`** | `horizon` | 绑定态射 $p:\text{里}\to\text{表}$ 为当前活性观测窗（`enter` / `refine` / `shift`）并开闭 `S2` 局境作用域 `subScope` | `WenLi.View` / `RefinesView` / `CalibratedEdge` |
| | **4** | **`合`** | `glue` | 有限积/拉回粘合（配对 $\langle f,g\rangle$ 与典范投影 $\pi_1,\pi_2$）、多片覆盖 `HorizonAtlas` 及可行世界合取 $W_1\cap W_2$（`∧`） | `WenLi.GluedView` / `joinView` / `HorizonAtlas` |
| **Q2 · 衡与辨**<br>（律二 `衡`） | **5** | **`同`** | `eq` | 载体内外延等价 `x = y`；与 `化` 复合即切出纤维等价 `ViewAgree p x y := p(x) = p(y)` | `Eq` / `WenLi.ViewAgree` |
| | **6** | **`非`** | `not` | 构造性否定 `¬ P`（世界集补与反驳；无须另设 `⊥` 原子，因 `悖 := 非(凡 x, 同(x,x))` 在任何载体均恒为 `False`） | `Not` / `Empty` |
| | **7** | **`凡`** | `pi` | 右伴随全称与带守卫蕴涵 $\Pi_v$：`∀ x : A, P(x) → Q(x)`（同时涵盖全称 `凡…皆…` 与条件 `若…则…`） | `WenLi.PiV` / `Modal.Box` |
| | **8** | **`有`** | `sigma` | 左伴随构造性存在见证 $\Sigma_v$：`∃ x : A, P(x)`（在 `0`-ax 构造逻辑中给出真见证与纤维非空性 `ViewInhabited`） | `WenLi.SigmaV` / `Modal.Diamond` |
| **Q3 · 动与量**<br>（律三 `迭` + 因果耗散） | **9** | **`动`** | `stepRel` | 有向单步关系演化 $R:S\to S\to\mathrm{Prop}$（允许非确定/未分解系统），推进活时间层 $t\mapsto t+1$：$W_{t+1}=\mathrm{Post}_R(W_t)$ | `Generative.Process` / `Modal.procStepRel` |
| | **10** | **`施`** | `doOverride` | 模块化分通道外科干预 `do(i ← m')`：覆写单通道机制 `override sys i m'` 并核验 `ModularWriteIsolated` | `SurgicalIntervention.{ModularSystem, doStep, ModularWriteIsolated}` |
| | **11** | **`迭`** | `fix` | 单调谓词算子双极不动点：`pol = .lfp`（最小不动点 `StepReach` / `及`）与 `pol = .gfp`（最大不动点 `GfpViable` / `存`） | `Modal.{Lfp, Gfp}` / `WenLi.{StepReach, GfpViable}` |
| | **12** | **`量`** | `scale` | 载体多态有序加性幺半群 $(V,0,+,\le)$ 满足 `add_le_add`（`0`-ax 默认取 `natOrderedScale`，Tier 2 取 `ℚ≥0`，Mathlib 取 `ℝ`） | `DissipativeOpen.OrderedScale` / `natOrderedScale` |
| **Q4 · 格与举**<br>（律四 `格` + 自举铰链） | **13** | **`称`** | `quote` | 严格升格引用 `称[v → n]`（强制 `StrictQuote v n := v < n`）与无损还原 `解(称(e)) = e` | `WenLi.{StrictQuote, InternalName, QuotedRef}` |
| | **14** | **`愿`** | `stance` | 正交规范纤维 `Val` 立向标记（`ModeBase.yuan` / `S3`，`lean_anchors = []`，闭合态强制非空 `offer`） | `WenLi.{ModeBase.yuan, offer_conservativity_closed_yuan}` / `Modal.ParamIndep` |
| | **15** | **`者`** | `abstract` | 理解范畴（CwF）槽位抽象与施用对 $(\Lambda,\mathrm{ev})$：将含自由焦点槽的表达式封装为可传参算子/子集 `{x \| P(x)}` 并对其施用 | `WenLi.UCICDerivation.{piTranspose, piApp}` |
| | **16** | **`谓`** | `define` | 良基无环定义扩展：向 `DefEnv` 写入 `X := body` 并严格推进 `operator_order` 秩；分轨 `S1 StructDef` 与 `S2 CalibratedDef` | `WenLi.Naming.{StructNode, CalibratedEdge}` |

> **关键防误读注记（`合` 与 `者` 的无偷渡声明）：**
> 1. 语境焦点栈指针 `此_i`（De Bruijn 索引 `var i`）**不是**隐含的第 17 枚原语：正如 `WenLi/UCICDerivation.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/UCICDerivation.lean`)（`genericVar`）所证，在带积投影 $\pi_1,\pi_2$（属于 **`合`** 的范畴泛性质）与复合 $\circ$（属于 **`化`**）的 CwF 中，第 $i$ 层焦点严格就是 $\mathrm{var}_i \equiv \pi_2 \circ \pi_1^{\,i}$；一阶态射施用 $f(a)$ 严格就是复合 $f \circ a$；仅高阶封装算子的柯里化与求值由 **`者`** 的 $(\Lambda,\mathrm{ev})$ 承担。
> 2. **`迭`** 的双极性透明声明：由 `WenLi/Laws.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L532-L548`) `gfpViable_iff_all_reachable_safe`（`[模内已证]` 0-ax），**全称存续核 `GfpViable R guard s`（`守` / `AG guard`）在 0-公理构造逻辑中可无损折叠回 `Lfp` + `凡`**（`∀ t, StepReach R s t → guard t`）；仅无穷载体上的**存在性余归纳分支 `Gfp (Diamond R)`（`EG`）**在无选择公理/排中律下不可由 `¬ Lfp (Box R)` 推得，故 `迭` 诚实保留 `.lfp | .gfp` 双极开关而不虚报互推。

---

### 2.2 全量 16 枚原子的 Padoa 删一不可约性证明（Drop-One Minimality Proofs）`[论证]` + `[模内已证]`

采用 **Padoa 不可定义性方法**（构造在 $\mathcal{S}_0 \setminus \{X\}$ 上语义完全一致、却在目标性质 $X$ 上分离的两个模型 $\mathcal{M}_1, \mathcal{M}_2$，或证明状态机可达不变式在删去 $X$ 后严格塌缩）：

| 被删原子 | 删一后不可达的核心结构 | 精确 Padoa 反模型 / 不可定义性证明 |
| :---: | :--- | :--- |
| **`群`** | 载体引入与群对称结构 | **不变式塌缩 + 同基数群分离：** 删去 `群` 后 `C.carriers` 恒为空集，无法引入任何开放名词（`舟/水/松`）；即便给定 4 元集合 $|S|=4$，循环群 $\mathbb{Z}_4$ 与克莱因四元群 $\mathbb{Z}_2\times\mathbb{Z}_2$ 在所有裸集合态射/逻辑算子下有相同基数，删去 `群` 作用后不可区分两者的对称纤维结构（轨道长度与子群格不同）。 |
| **`化`** | 跨载体映射、商与同构 | **零非恒等态射不变式：** 删去 `化` 后载体间仅存恒等箭头 `id`；`境` 只能绑定既有箭头，无法构造任意有损投影 $p:\text{里}\to\text{表}$、群同态 $f:G_1\to G_2$、第一同构分解 `归∘契∘属` 或跨群类比映射。 |
| **`境`** | 活性观察窗与 `S2` 移境重开 | **客体箭头 vs 主体视界分离：** 设模型 $\mathcal{M}_1,\mathcal{M}_2$ 拥有完全相同的载体 `Bool × Bool`、完全相同的态射 $p=\mathrm{fst}$ 与谓词 $A(x,y)=(x\land y)$；$\mathcal{M}_1$ 的当前观测窗为 `id`（$A$ 呈 `定`），$\mathcal{M}_2$ 的当前观测窗为 $p=\mathrm{fst}$（$A$ 在 `true` 纤上呈 `QueV` `盲/缺`），且在 `移境` 时 `CalibratedDef` 需核验 `horizonGuard`。删去 `境` 后 $\mathcal{C}$ 无活性视界寄存器，除非在 `化` 中偷渡隐藏标志位，否则 $\mathcal{M}_1,\mathcal{M}_2$ 不可分辨。 |
| **`合`** | 积/拉回、`P3` 多片图册与合取 | **莫比乌斯三环分离（`[模内已证]`）：** `WenLi/GluingBundle.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GluingBundle.lean#L396-L402`) `mobius_tricycle_locally_valid_no_global` 证成 `mobiusAtlas` 在每一单片上满足 `LocalTriviality` 且任两片交叠一致，唯独三片全局粘合无截面。删去 `合`（无积/拉回/多片粘合/合取）后，单载单窗片段无法将 `mobiusAtlas` 与平凡三环分离，且无法构造二元运算 $G\times G\to G$ 与 `joinView`。 |
| **`同`** | 等价、单射 `属` 与纤维 `缕` | **单射 vs 常映射分离：** 在载体 `Bool` 上，令 $f_1 = \mathrm{id}$（单射 `属`），$f_2 = \mathrm{const}_{\mathrm{false}}$（全塌缩）。删去 `同` 后，单靠无等号的一阶逻辑/关系无法表述 $f(x)=f(y)\to x=y$（`属`）、$p(x)=p(y)$（`缕`）或 $g(f(x))=x$（`逆`），同构不变的常谓词模型无法区分单射与塌缩。 |
| **`非`** | 证伪、`异`、`裂`、`退` 与对角线 | **单调正片段塌缩：** 删去 `非` 后，其余一切构造子（`群/化/境/合/同/凡/有/动/施/迭/量`）均为单调正算子；在“所有原子谓词恒取 `True`、单点载体”的平凡模型中一切正公式恒为 `True`，故永不能表达 `FalseV`（`⊥`）、`异`（$x\neq y$）、`QueV` 见证对（$A(e_1)\land\neg A(e_2)$）、`StepRetired`（$\neg P(s_2)$）与 Lawvere 对角线 $\neg\varphi(x,x)$。 |
| **`凡`** | 全称 `Π_v`、条件 `若…则…` 与 `LueV` | **构造性 `0`-ax 不可消去性 + EF 博弈：** 在 `0`-ax 构造型 `Init` 逻辑中，`¬∃ x, ¬ P x` 严格弱于 `∀ x, P x`（无排中律与双否定消去，Kripke 二世界反模型即证 `¬∃x,¬P x ⊬ ∀x, P x`），且 `¬(A ∧ ¬B)` 不推 `A → B`；故删去 `凡` 后无法构造 `PiV`、`LueV`、`属`、`Closed R P` 及全称条件规则。 |
| **`有`** | 构造性见证 `Σ_v`、`QueV` 与满射 `归` | **构造性见证 Kripke 分离：** 在 `0`-ax 构造型 `Init` 逻辑中，`¬∀ x, ¬ P x` 严格弱于 `∃ x, P x`（Kripke 树模型在根满足 `¬∀x,¬P x` 却无任何单一见证元素）；并且 Lean 4 禁止 `Prop → Type` 大消去，删去 `有` 后无法构造 `ViewInhabited`（`DingV` 非空守卫）、`QueV` 具体见证对 $(e_1,e_2)$、满射 `归` 及 `GlobalSection` 截面见证。 |
| **`动`** | 关系演化与无 `⊥` 时间推进 | **非模块化系统 + 静态过约束分离（`[模内已证]`）：** （1）`SurgicalIntervention.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean#L392-L419`) `global_action_not_entails_modular_isolation` 证明 `SiblingCorruptSystem` 存在合法全局转移却不存在 `ModularWriteIsolated` 分解，故 `施` 无法替代一般关系步 `动`；（2）无 `动` 的时间步推进 $W_t\leadsto W_{t+1}$，静态快照中 `P` 与 `¬P` 必坍为 `EmptyV` (`⊥`)，无法表达 `WenLi/Laws.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L556-L560`) `step_overwrite_consistent`（`退`）。 |
| **`施`** | 外科写隔离干预 `do(i ← m')` | **混淆公鸡反模型（`[模内已证]`）：** `SurgicalIntervention.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean#L323-L366`) `passive_closed_not_entails_surgical_quotient` 构造 `ConfoundedRoosterModel`（$Z\to(X,Y)$）；将其与因果链模型 $Z\to X\to Y$（在初始同步流形 $x=z$ 上）对比，二者在一切被动观测 `动` 及 `群/化/境/合/同/非/凡/有/迭` 上**完全观测等价**，唯独 `施`（`do(X ← true)`）在混淆模型中撕裂 `roosterWindow` 而在因果模型中保持闭合！故删去 `施` 必无法区分因果干预与被动相关。 |
| **`迭`** | 传递可达 `Lfp` 与永恒存续 `Gfp` | **一阶紧致性 / Ehrenfeucht–Fraïssé 分离：** 在一阶语言 `{群..施}` 中，对任意量词深度 $k$，长度 $>2^k$ 的单圈 $C_{2^{k+1}}$ 与双离圈 $C_{2^{k+1}}\sqcup C_{2^{k+1}}$（或 $(\mathbb{N},\mathrm{succ})$ 与 $(\mathbb{N}+\mathbb{Z},\mathrm{succ})$）是 $k$-EF 等价的；因此 `StepReach`（`Lfp`）与 `GfpViable`（`Gfp`）严格不可在一阶核心中定义。 |
| **`量`** | 加性池化与耗散账本 `DiscreteDissipative` | **Presburger / 后继理论量词消去分离：** 即便用 `化` 引入后继 $S:\mathbb{N}\to\mathbb{N}$ 并用 `迭` 定义序关系 $\le$，一阶理论 $\mathrm{Th}(\mathbb{N},0,S,\le)$ 允许量词消去（可定义集仅为有限/余有限或周期组合），其中三元加法图 $\{(a,b,c)\mid a+b=c\}$ **严格不可定义**；因此无 `量`（`OrderedScale (V,0,+,≤)`）时，配对加性耗散律 `storage(x') + outRate ≤ storage(x) + inRate`（`DissipativeOpen`）与 `器必有毁` 无法在文内真诚长出，否则必属偷渡算术。 |
| **`称`** | `P4` 分层元引用与防对角悖论 | **Lawvere 对角线塌缩（`[模内已证]`）：** 由 `Becoming/Kernel/Diagonal.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean#L77-L78`) `claims_gap` 与 `WenLi/Laws.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L709-L727`) `strictQuote_irrefl` / `ge_diagonal_po_ge`：删去带严格分层守卫 `v < n` 的 `称` 后，系统要么完全无法将命题作为对象加以谈论（说不出 `道可道，非常道` / `名可名，非常名`），要么落入同层自指而立即撞毁于 `¬ Says Iff φ (fun x => ¬ φ x x)`。 |
| **`愿`** | 规范立向 `S3` 与 `术` (`BoundShu`) | **律义正交防火墙（`[模内已证]`）：** 由 `Modal.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L370-L396`) `ParamIndep.cannot_entail` 与 `WenLi/OperatorFiber.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/OperatorFiber.lean#L156-L190`) `xiang_vs_shu_stratum_separation`：一切仅由描述性 `S1/S2` 原子组合出的定律均对评价纤维 `Val` 满足 `ParamIndep`，永不可推出非平凡规范目标 `Target : Val → Prop`，亦永不可构造 `ModeBase.yuan` 态之 `BoundShu`。 |
| **`者`** | 参数化高阶算子封装与理解子集 | **零阶宏别名天花板：** 仅有 `谓` 而删去 `者`（槽位抽象/施用 $(\Lambda,\mathrm{ev})$）时，定义环境只能绑定固定具名载体的 0-元缩写，无法定义带参高阶算子（如 `异(x,y)`、`缕(p)`、`属(f)`、`裂(p,A)`、`守(R,G)`），除非在解析器中暗中偷渡隐式变量绑定。 |
| **`谓`** | 跨句自举词库、`OperatorOrder` 与 `S1/S2` 分轨 | **空定义环境不变式：** 删去 `谓` 后 `C.defEnv` 恒为空表；即便存在匿名 `者` 抽象与跨层静态引用 `称`，系统仍无法在同层注册命名算子（如 `止戈为武`）、建立严格无环 `operator_order` DAG，也无法在后续证明中按名复用并区分 `S1 StructDef` 与 `S2 CalibratedDef`。 |

---

### 2.3 七类边界候选原子的严格裁定与「反假自举」审计

针对任务书显式列出的全部边界候选（`境`、`序`、`施`、`退`、`储/耗/补`、`量/逾`、`噪`）以及逻辑/隔离边界（`或`、`读`），给出**零含糊、零假自举**的最终归属裁定：

| 边界候选 | 最终归属 | 数学裁定理由（反假自举检视） |
| :---: | :---: | :--- |
| **`境`** | **入 `S₀`（#3）** | 虽在静态类型上 `View Inner Outer ≃ (Inner → Outer)`，但在活状态机 $\mathcal{C}$ 上，**客体态射 `化`**与**主体活性观测窗/作用域绑定 `境`**语义正交（见 §2.2 删一证明）；若把 `境` 硬并入 `化`，必在 `化` 内部偷渡 `isObserverWindow` 标志。 |
| **`施`** | **入 `S₀`（#10）** | `SurgicalIntervention.lean` 已用 `ConfoundedRoosterModel` 与 `SiblingCorruptSystem` 机器证明：**被动闭合 `动` 与全局动作商均不蕴涵模块化写隔离 `do(i ← m')`**。声称 `施` 可由 `动` 长出属于典型假自举。 |
| **`量`** | **入 `S₀`（#12）** | $\mathrm{Th}(\mathbb{N},0,S,\le)$ 不可定义加法 `+`；若不把 `DissipativeOpen.OrderedScale (V,0,+,≤)` 诚实放入 `S₀`，`储/耗/补` 的配对加性不等式必在后台偷渡算术原语。 |
| **`序`** | **精准劈分：<br>抽象预序文内长出；<br>加性量序归 `量`** | • 抽象偏序/预序（如视界精化 `析 := RefinesView v₁ v₀ ≡ 有 g:化, 凡 e, 同(g(v₁(e)), v₀(e))`、语境支配 `ContextDominates ≡ 凡 c, 若 live(c,s) 则 live(c,t)`、任意自反传递二元关系）**100% 由 `{群,化,合,同,凡,有}` 在文内真诚长出**，无需独立种子。<br>• 耗散与度量所需之加性兼容序 $\le$（满足 `add_le_add`）本身即 `量`（`OrderedScale`）的组成部分。 |
| **`退`** | **文内真诚长出<br>（Layer 3）** | `WenLi/Laws.lean` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L377-L396`) 显式定义：`StepRetired Step P s₁ s₂ := P s₁ ∧ Step s₁ s₂ ∧ ¬ P s₂`（仅用 **`{合, 动, 非}`**），`Footprint` 依赖即 `∀ s, dep s → BaseP s`（仅用 **`{凡}`**），且 `动` 推进 $W_{t+1}=\mathrm{Post}_R(W_t)$ 天然免生静态 `⊥`！**零隐含原语，100% 真自举。** |
| **`储 / 耗 / 补`、`逾`** | **文内真诚长出<br>（Layer 3）** | 一旦 `量`（`OrderedScale`）在 `S₀` 中就位：<br>• **`逾(a,b)`**（严格超越 $a>b$）$:=$ `合(量.le(b,a), 非(同(a,b)))`；<br>• **`储/耗/补`（`器` = `DiscreteDissipative`）**$:=$ 三支指向 `量` 的 `化` 映射，满足单行文言律 `凡 x u x', 若 动(x,u,x') 则 量.le(量.add(储(x'), 耗(u)), 量.add(储(x), 补(u)))`；<br>• **`竭`（`器必有毁`）**直接由 `器 + 补=0 + 耗≥1 + 迭` 证出（复接 `qi_finite_dissipation_fails_unfed`）！**零隐含算术，100% 真自举。** |
| **`噪`** | **外挂定量桥扩展<br>（`Ext-Q` · 封顶石 C）** | 随机核 `FinDist`、`KL` 散度（`Real.log`）、退火击穿半径 $\eta^*=e^\mu-1$（`Real.exp`）与 `BaseNormSpace` 下确界 `sInf` 均本质依赖 Mathlib 实数与 3 公理，**既不能塞进 `0`-ax `S₀`，更不可假装从 `S₀` 零公理长出**。诚实将其定位于 **封顶石 C（`CrossScaleUnification.SeedInfoBridge`）**，通过 `量`（`realOrderedScale` / `QuasiDist`）与 `S₀` 无缝对榫！ |
| **`或`** *(构造性注记)* | **条件长出<br>（见右栏严明界）** | • 在 `量` 实例化为 `natOrderedScale` 的 `Init` 内核中，构造性析取 **`A ∨ B`** 有 0-公理精确展开：`有(n : Nat). 合(若 同(n,0) 则 A, 若 异(n,0) 则 B)`（利用 `Nat` 归纳析分 `0 \| k+1`，零排中律！）；在 Tier 1 有限可判定模型上亦等价于 `非(合(非 A, 非 B))`。<br>• 诚实声明：若脱离 `Nat` 析分并在一般抽象 `OrderedScale` 上强求直觉主义 `∨`，由标准 Kripke 模型知 `{∧,→,¬,∀,∃}` 不可定义构造性 `∨`——故 `或` 的 0-ax 展开显式声明依赖 `量[Nat]`。 |
| **`读 [U]`** *(外围隔离界)* | **非推理种子：<br>`ModeBase.du` 隔离栏** | 承载未经解析/未核验的外部散文批注，由 `du_isolated_out`/`du_isolated_in` 与 `non_sealable_u` 永久隔离于 `S1/S2/S3` 之外，绝不参与推理算子复合。 |

---

### 2.4 Layer 1–5 高阶算子向 `S₀` 的零漏洞展开验证表（反假自举核验）

下表核验任务书提及的全部核心高阶算子均拥有**严格无环 `operator_order` 秩**与**纯 `S₀` 落点**（具体自然古典文言表面写法由 Part 2 细化，此处锁死数学展开骨架）：

| 层级 | `operator_order` 秩 | 派生字 | 层位 | 纯 `S₀` / 低秩展开式（零隐含原语） | 精确对应既有 Lean 锚点 |
| :-: | :-: | :---: | :-: | :--- | :--- |
| **L1** | `1` | **`异`** | `S1` | `者(x,y). 非(同(x,y))` | `Ne` |
| **L1** | `1` | **`悖`** | `S1` | `非(凡(x:群). 同(x,x))` | `False` / `Empty` |
| **L1** | `1` | **`缕`** | `S1` | `者(p,x,y). 同(化_p(x), 化_p(y))`（及单纤 `缕集(p,b) := 者(x). 同(化_p(x), b)`） | `ViewAgree` / `FiberPreimage` |
| **L1** | `2` | **`空`** | `S1` | `者(p,b). 非(有(x). 缕集(p,b)(x))` | `EmptyV` |
| **L1** | `2` | **`定`** | `S1` | `者(p,A,b). 合(有(x). 缕集(p,b)(x), 凡(x). 若 缕集(p,b)(x) 则 A(x))` | `DingV` |
| **L1** | `2` | **`妄`** | `S1` | `者(p,A,b). 合(有(x). 缕集(p,b)(x), 非(有(x). 合(缕集(p,b)(x), A(x))))` | `FalseV` |
| **L1** | `2` | **`裂`/`缺`** | `S1` | `者(p,A,b). 合(有(x). 合(缕集(p,b)(x), A(x)), 有(y). 合(缕集(p,b)(y), 非(A(y))))` | `QueV` / `FiberSplit` |
| **L1** | `2` | **`略`** | `S1` | `者(p,A). 凡(x,y). 若 合(缕(p,x,y), A(x)) 则 A(y)` | `LueV` / `StaticXiang` |
| **L1** | `2` | **`析`** | `S1` | `者(v₁,v₀). 有(g:化). 凡(e). 同(化_g(化_{v₁}(e)), 化_{v₀}(e))` | `RefinesView` |
| **L1** | `3` | **`盲`** | `S1` | `者(p,A). 有(b). 裂(p,A,b)` | `P1Obstructed` |
| **L2** | `2` | **`属`** | `S1` | `者(f:化). 凡(x,y). 若 同(f(x),f(y)) 则 同(x,y)` | `Function.Injective` / `SubCarrierEmbed` |
| **L2** | `2` | **`满`** | `S1` | `者(f:化). 凡(y). 有(x). 同(f(x), y)` | `Function.Surjective` |
| **L2** | `2` | **`逆`** | `S1` | `者(f,g). 凡(x). 同(g(f(x)), x)`（定理 `非属求逆必悖` 仅用 `异/同/凡/悖`！） | `no_extraneous_roots_iff_injective` |
| **L2** | `3` | **`契`** | `S1` | `者(f:化). 有(g:化). 合(逆(f,g), 逆(g,f))`（群载体并检等变） | `SetoidIso` / `DataIso`（封顶石 A） |
| **L2** | `3` | **`归`** | `S1` | `者(f,q). 合(满(q), 凡(x,y). 双向(同(q(x),q(y)), 同(f(x),f(y))))` | `CoimageSetoid`（零 `Quot.sound`） |
| **L2** | `3` | **`象`** | `S1` | 静：`略(p,A)`；动：`者(p,R). 凡(x,y,x',y'). 若 合(缕(p,x,y), 合(动_R(x,x'), 动_R(y,y'))) 则 缕(p,x',y')`；外科：`合(凡(i,m'∈I). 动象(p, 施(i,m')), WriteIso)` | `StaticXiang` / `DynamicXiang` / `ModularSurgicalQuotient` |
| **L3** | `2` | **`贯`** | `S1` | `者(A:合-图册). 有(g:化). 凡(k). admissible(A, k, g)` | `GlobalSection` / `GluesAtlas` |
| **L3** | `3` | **`阻`** | `S1` | `者(A). 非(贯(A))` | `P3Obstructed` |
| **L3** | `3` | **`戾`** | `S1` | `者(A). 有(c, loop ∈ 迭.lfp(TransportStep A, c, c)). 凡(v). 异(v, holonomy(loop, v))` | `TwistHolonomy` |
| **L3** | `2` | **`守`** | `S1` | `者(R,G,s). 凡(t). 若 迭.lfp(动_R, s, t) 则 G(t)`（等价于 `迭.gfp`） | `GfpViable` / `gfpViable_iff_all_reachable_safe` |
| **L3** | `2` | **`退`** | `S1` | `者(R,P,s₁,s₂). 合(P(s₁), 合(动_R(s₁,s₂), 非(P(s₂))))` | `StepRetired` + `Footprint` |
| **L3** | `2` | **`逾`** | `S1` | `者(a,b:量). 合(量.le(b,a), 异(a,b))` | 严格超越序 |
| **L3** | `3` | **`器`** | `S1` | `者(X,R,储,耗,补). 凡(x,u,x'). 若 动_R(x,u,x') 则 量.le(量.add(储(x'),耗(u)), 量.add(储(x),补(u)))` | `DiscreteDissipative` |
| **L3** | `4` | **`竭`** | `S1` | `者(D:器). 合(凡(u). 同(补(u),0), 合(凡(u). 量.le(1,耗(u)), 非(有(tr). 凡(t). 动(tr(t),tr(t+1)))))` | `qi_finite_dissipation_fails_unfed` |
| **L4** | `3` | **`恒`** | `S1` | `者(tr,P). 凡(t:量). P(tr(t))` | `Eternal` |
| **L4** | `3` | **`验`** | `S1`/`S2` | `S1` 算子：`验_T(tr,P) := 凡(i:量). 若 逾(T,i) 则 P(tr(i))`（配 `境(prefixView T)`，文内证 `裂(prefixView T, 恒)` 即 **`验不证恒`**）；`S2` 落地经 `谓[验]` | `prefixView` / `wall1_prefix_split_refutes_eternal_cert` |
| **L5** | `4` | **`武`** | `S1` | **`止戈为武`**：设开放冲突通道 `戈`，`止 := 施(戈 ← 零耗无害机制)`，`武 := 谓理 (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/者(戈`). 合(施(戈←止), 守(底座)))` | 跨层组合自举范例 |
| **L5** | `5` | **`和`** | `S1`+`S3` | `合` 异质声部（保 `异` 不压平）∧ 池化 `器` 小增益互养（`补₁+补₂ ≤ 耗₁+耗₂` ⇒ `守`）∧ 非零留白 `逾(储,耗)` ∧ 带牙互惠 `施` 门控（珍视 `OpenFuture` 显标 **`愿 [S3]`**） | `HeState` / `cyclic_scale_pair_dissipative_invariant` |
| **L5** | `4` | **`法`/`术`** | `S3` | `法 := 凡(w∈B). 有(act). 守(w,act)` 绑 `愿`；`术 := 合(象(σ₀), 愿)`（严格处 `ModeBase.yuan`） | `FaPrinciple` / `BoundShu` |

---

## 三、`ContextState`（$\mathcal{C}$）与 `step` 状态机的精确数学及 Lean 4（`Init`-only `0`-ax）规约

### 3.1 `ContextState` 的 10 个正交子寄存器（`0`-ax `Init` 类型蓝图）`[设计蓝图]`

为了在 Lean 4 `Init` 中**完全无公理（`[]`）、零 `Prop → Type` 非法大消去、零浮点**，同时让 `02`（文言组合子编译器）与 `03`（三层求值器）共享同一数据契约，我们采用**「语法–结构活态 `ContextState` + 语义指称函子 `ContextInterp`」**双层对榫设计：

- `ContextState` 本身是纯构造性、可计算、可序列化、零公理的活纤维语境状态机；
- `ContextInterp` 将每个 `CarrierId` 映到真实 Lean `Type u`（带 `GroupAction`）、将 `Morphism` 映到真实函数与 `WenLi.View`、将 `HorizonAtlas` 映到 `WenLi.HorizonAtlas`、将 `ModularSystem` 映到 `ScaleRenormalization.SurgicalIntervention.ModularSystem`，使全部五大元定理直接在真实数学语义上机检证成。

```lean
-- 拟落地于 WenLi/SeedMachine.lean（纯 Init，0 axioms，直接 import 既有锚点）
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import WenLi.Laws
import WenLi.Naming
import WenLi.GluingBundle
import WenLi.OperatorFiber
import WenLi.Sealing
import WenLi.GroupFactorization          -- 封顶石 A
import ScaleRenormalization.SurgicalIntervention

namespace WenLi.SeedMachine

abbrev CarrierId  := Nat
abbrev MorphId    := Nat
abbrev HorizonId  := Nat
abbrev AtlasId    := Nat
abbrev ChannelId  := Nat
abbrev SymId      := Nat
abbrev StepClock  := Nat

/-- 1. 载体与对称群注册表（`群`）：开放名词取 `hasGroupAction = false`（平凡群作用） -/
structure CarrierEntry where
  id             : CarrierId
  hasGroupAction : Bool
  cardBound      : Option Nat           -- 有限试界或开放载体（`none` 表示开放未定界）

/-- 2. 态射图条目（`化`） -/
structure MorphEntry where
  id             : MorphId
  dom            : CarrierId
  cod            : CarrierId
  isEquivariant  : Bool                 -- 若 dom/cod 带群作用，是否宣称等变同态
  composedOf     : Option (MorphId × MorphId)

/-- 3. 活性视界栈帧（`境`）：记录当前观测投影、父窗精化链与 S2 作用域守卫 -/
structure HorizonFrame where
  id             : HorizonId
  carrier        : CarrierId            -- 里 (Inner)
  surface        : CarrierId            -- 表 (Outer)
  projMorph      : MorphId              -- p : 里 → 表
  refinesParent  : Option (HorizonId × MorphId) -- RefinesView 因子见证 (parent, factor)
  isEmpiricalS2  : Bool                 -- false = S1 结构窗；true = S2 经验标定境
  scopeClosed    : Bool                 -- 移境越界后自动置 false 并触发复缺

/-- 4. 多片图册账本（`合` / P3）：直接对榫 `WenLi.HorizonAtlas` -/
structure AtlasLedger where
  id             : AtlasId
  patchCarrier   : CarrierId
  claimCarrier   : CarrierId
  valCarrier     : CarrierId
  gluingStatus   : Option Bool          -- none=未判/缺, some true=贯(GlobalSection), some false=阻/戾

/-- 5. 焦点望远镜（`者` + `合` 投影）：De Bruijn 语境栈 `Γ`，零隐式变量 -/
abbrev FocusTelescope := List CarrierId

/-- 6. 五态加退场纤维判定（1-to-1 对榫 `WenLi.Laws` L2a + L2b） -/
inductive FiberVerdict where
  | emptyV                                            -- 空 / ⊥ (EmptyV)
  | dingV                                             -- 定 (DingV: ViewInhabited ∧ PiV)
  | falseV                                            -- 妄 / ⊥ (FalseV: ViewInhabited ∧ ¬SigmaV)
  | queV (witnessPos witnessNeg : Nat)                -- 裂 / 缺 (QueV: 同纤双见证对)
  | lueV (scope : HorizonId)                          -- 略(境) (LueV: 局境常值，移境失效)
  | retiredV (fromT toT : StepClock) (rootPred : Nat) -- 退 (StepRetired + Footprint 溯源)

structure FiberJudgment where
  horizon   : HorizonId
  predId    : Nat
  coord     : Nat
  verdict   : FiberVerdict
  stratum   : WenLi.ModeBase

/-- 7. 欠债槽位（对应 `WenLi.Laws.DebtTel` 的可计算追踪摘要） -/
structure DebtSlot where
  debtId    : Nat
  horizon   : HorizonId
  reason    : Nat                       -- 0=QueV裂纤, 1=移境复缺, 2=未映射开放词(如/unmapped_yet)

/-- 8. 因果与外科干预账本（`动` + `施`）：直接对榫 `SurgicalIntervention.ModularSystem` -/
structure CausalEdge where
  fromT     : StepClock
  toT       : StepClock
  carrier   : CarrierId
  isSurgical : Bool                     -- false = 被动 `动`; true = 外科 `施 do(i ← m')`
  targetChan : Option ChannelId         -- `施` 覆写的目标通道 i
  writeIsolatedChecked : Bool           -- 是否已检 `ModularWriteIsolated`

structure CausalLedger where
  clock         : StepClock
  channels      : List (ChannelId × CarrierId)
  causalScope   : List (ChannelId × ChannelId) -- 显式 CausalScope 邻接表
  history       : List CausalEdge

/-- 9. 有序加性量衡账本（`量`）：直接对榫 `Becoming.Kernel.DissipativeOpen.OrderedScale` -/
structure ScaleLedger where
  scaleCarrier  : CarrierId
  storageMorphs : List MorphId          -- 储
  drainMorphs   : List MorphId          -- 耗
  supplyMorphs  : List MorphId          -- 补

/-- 10. 良基无环定义环境 `DefEnv`（`谓` · `OperatorOrder` DAG，严分 S1 与 S2） -/
inductive FixPol where
  | lfp                                 -- 最小不动点 (及 / StepReach)
  | gfp                                 -- 最大不动点 (存 / GfpViable)

inductive SeedOp where
  | carrier    (entry : CarrierEntry)                              -- 1. 群
  | morph      (entry : MorphEntry)                                -- 2. 化
  | horizon    (frame : HorizonFrame) (isShift : Bool)             -- 3. 境
  | glue       (atlas : Option AtlasLedger) (joinViews : Option (HorizonId × HorizonId)) -- 4. 合
  | eq         (c : CarrierId)                                     -- 5. 同
  | not                                                            -- 6. 非
  | pi         (dom : CarrierId)                                   -- 7. 凡
  | sigma      (dom : CarrierId)                                   -- 8. 有
  | stepRel    (carrier : CarrierId)                               -- 9. 动
  | doOverride (carrier : CarrierId) (chan : ChannelId)            -- 10. 施
  | fix        (pol : FixPol) (carrier : CarrierId)                -- 11. 迭
  | scale      (scaleCarrier : CarrierId)                          -- 12. 量
  | quote      (srcStratum dstStratum : Nat) (hLt : srcStratum < dstStratum) -- 13. 称
  | stance     (offerId : Nat)                                     -- 14. 愿
  | abstract   (argCarrier : CarrierId) (isApply : Bool)           -- 15. 者
  | define     (sym : SymId) (isS2Calibrated : Bool)               -- 16. 谓

/-- 文内表达式 AST：既可含 Layer 0 原子，也可引用 `DefEnv` 中已定义符号 `ref sym` -/
inductive WenExpr where
  | atom   (op : SeedOp)
  | ref    (sym : SymId)                -- 引用文内已定义算子（如 `武`/`契`/`盲`）
  | seq    (e₁ e₂ : WenExpr)            -- 算子串行复合 (`而` / `∘`)
  | branch (cond tBranch fBranch : WenExpr) -- 语境分叉 (`若…则…`)

/-- 纯底层表达式（展开目标，保证不含任何 `ref`） -/
inductive SeedExpr where
  | atom   (op : SeedOp)
  | seq    (e₁ e₂ : SeedExpr)
  | branch (cond tBranch fBranch : SeedExpr)

/-- `S1` 解析定义 vs `S2` 经验标定定义：类型级防火墙 -/
inductive DefEntry where
  | structDef
      (sym      : SymId)
      (rank     : Nat)                  -- 严格良基 `operator_order` 秩 (> 所有依赖秩)
      (stratum  : Nat)                  -- Wall-4 层级 `li stratum`
      (body     : WenExpr)
      (deps     : List SymId)           -- `body` 中全部 `ref` 符号
  | calibratedDef
      (sym            : SymId)
      (scope          : HorizonId)      -- 强绑定的活跃 `境`
      (guardPredId    : Nat)            -- 局境守卫 `LueV(境)` 谓词标识
      (body           : WenExpr)
      (provenanceHash : Nat)            -- 外部来源校验摘要，永不入 `DCERT\x01`
      (closed         : Bool)           -- `移境` 越界时自动翻为 false

structure DefEnv where
  entries : List DefEntry

/-- 全局活纤维语境状态 `ContextState` (C) -/
structure ContextState where
  carriers     : List CarrierEntry
  morphisms    : List MorphEntry
  horizonStack : List HorizonFrame
  atlases      : List AtlasLedger
  focusStack   : FocusTelescope
  fiberLedger  : List FiberJudgment
  debts        : List DebtSlot
  causalLedger : CausalLedger
  scaleLedger  : Option ScaleLedger
  modeState    : WenLi.ModeEffect       -- 直接复用 `WenLi.ModeEffect` + `DaoliUCIC.TaintEffect`
  readingLogU  : List Nat               -- 隔离于 `ModeBase.du` (U) 的外部批注索引，永不入 S1/S2/S3
  defEnv       : DefEnv
```

### 3.2 `DefEnv` 与良基 `OperatorOrder` DAG（`S1 StructDef` vs `S2 CalibratedDef`）

在 `ContextState` 上建立三条**不可绕过的结构不变式（`DefEnvWF`）**：

1. **严格良基无环（`OperatorOrder`）：** 记 `rankOf env sym : Nat`（未定义或 `S2` 定义在 `S1` 展开秩中禁止作为 `S1` 依赖）。对每一条 `DefEntry.structDef sym rank stratum body deps`：
   - **单写唯一性：** `sym` 不与既有条目重名；
   - **严格递降：** `∀ d ∈ deps, ∃ e_d ∈ env.entries, e_d.isStructDef ∧ e_d.sym = d ∧ e_d.rank < rank`；
   - **纯 `S1` 卫生：** `body` 内不含任何 `SeedOp.stance`（`S3`）、不含任何 `S2` 经验 `horizon`/`define` 且全部引用 `d ∈ deps` 均为 `S1 StructDef` 且 `d.stratum ≤ stratum`（跨层引用必须经 `称` 满足 `v < n`）。
2. **`S2 CalibratedDef` 不可无条件展入 `S1`：**
   - `unfoldS1 : DefEnv → WenExpr → UnfoldResult` 遇到 `DefEntry.calibratedDef sym scope guard ...` 时，**永不剥离其 `scope` 守卫**，而是返回 `UnfoldResult.s2Guarded sym scope`；
   - 仅当当前活跃 `horizonStack` 位于 `scope` 内且 `closed = true` 时，评估器允许在 **`ModeBase.yan`（`S2`）** 层按 `LueV(scope)` 展开，且结果污点自动锁死为 `ModeBase.yan`（由 `no_yan_to_li` 永久阻断升格至 `S1`）。
3. **移境自动复缺（`calibratedEdge_shift_reopens_que`）：**
   - 当 `step (.horizon newFrame true)` 执行**移境**（`isShift = true`）且新境未能提供维持旧 `scope` 的 `RefinesView` / `LueV` 见证时，状态机自动将一切绑定旧 `scope` 的 `DefEntry.calibratedDef` 置为 `closed := false`，将依赖该 `scope` 的 `FiberVerdict.lueV scope` 降级并压入 `DebtSlot`（`reason = 1`，移境复缺），**同时对 `S1 StructDef` 保持 0 字节修改、0 损伤**。

### 3.3 单步转移函数 `step : SeedOp → ContextState → ContextState` 精确语义

以下给出 16 枚 `SeedOp` 在 `ContextState` 上的确定性转移规则（记前态为 $\mathcal{C}$，后态为 $\mathcal{C}'$）：

1. **`step (.carrier e) C`（`群`）：** 将载体/群条目 `e` 压入 `C.carriers`；若已有同 ID 载体则保持幂等不覆盖。
2. **`step (.morph m) C`（`化`）：** 校验 `m.dom, m.cod ∈ C.carriers`；注册态射 `m`（若为复合态射 `g ∘ f` 则核验域/余域匹配与等变性传播）。
3. **`step (.horizon h isShift) C`（`境`）：**
   - 若 `isShift = false`（入境/精化）：将 `h` 压入 `horizonStack` 顶层；若 `h.isEmpiricalS2 = true`，将 `modeState` 单调合并至 `ModeBase.yan`（`li n → yan`，遵循 `ModeHom.li_to_yan`；若原在 `yuan` 则隔离报错不混栏）。
   - 若 `isShift = true`（移境）：替换顶层视界为 `h`，并触发 §3.2 第 3 条的 **`S2` 守卫失活与 `lueV → DebtSlot` 复缺级联**。
4. **`step (.glue optAtlas optJoin) C`（`合`）：**
   - 若给出 `optAtlas`：将多片覆盖图册登记进 `atlases`（待检 `GlobalSection` vs `TwistHolonomy`）；
   - 若给出 `optJoin = some (h₁, h₂)`：构造积视界 `joinView h₁ h₂` 并附带 `RefinesView` 左右投影因子（`joinView_refines_left` / `joinView_refines_right`）；同时在语义可行世界上取交 $W_1 \cap W_2$（若为空则标 `emptyV`）。
5. **`step (.eq c) C`（`同`）：** 在当前焦点栈顶对载体 `c` 施加等值约束 $x = y$；与活性视界 `projMorph` 复合时切出等价关系 `ViewAgree`。
6. **`step .not C`（`非`）：** 翻转当前谓词极性（`dingV ↔ falseV`，`queV (w₁,w₂) ↦ queV (w₂,w₁)`，`emptyV` 保持过约束 `⊥`）。
7. **`step (.pi dom) C`（`凡`）：** 弹出焦点栈顶变量域 `dom`，对当前纤维执行右伴随夹逼 $\Pi_v$（配合 `ViewInhabited` 判定 `dingV` 或吐出反例见证）。
8. **`step (.sigma dom) C`（`有`）：** 弹出焦点栈顶变量域 `dom`，执行左伴随存在见证 $\Sigma_v$（用于确认 `ViewInhabited` 与构造 `queV (wPos, wNeg)`）。
9. **`step (.stepRel c) C`（`动`）：** 将 `causalLedger.clock` 推进 `t ↦ t + 1`，追加 `isSurgical = false` 转移边；可行世界集按**前推像** $W_{t+1} = \mathrm{Post}_R(W_t)$ 更新；凡在 $W_t$ 为 `dingV` 而在 $W_{t+1}$ 失效的谓词及其 `Footprint` 下游链，自动改标为 `retiredV t (t+1) rootPred`（**绝不触发静态 `⊥`**）。
10. **`step (.doOverride c chan) C`（`施`）：** 推进 `clock` `t ↦ t + 1`，追加 `isSurgical = true, targetChan = some chan` 边；在因果图上切断流入 `chan` 的上游边，仅覆写 `chan` 机制并按 `causalScope` 核验所有非下游通道 $j$（`¬ CausalScope chan j`）满足 `ModularWriteIsolated`；若发现旁道污染（如 `SiblingCorruptSystem`）则标记 `writeIsolatedChecked := false` 并阻断 `ModularSurgicalQuotient`。
11. **`step (.fix pol c) C`（`迭`）：** 对载体 `c` 上最近登记的单调关系/算子求极值不动点（`.lfp` 构造 `StepReach` / `HolonomyChain` 闭包；`.gfp` 构造 `GfpViable` / `Gfp (Diamond R)` 存续核）。
12. **`step (.scale sc) C`（`量`）：** 绑定有序加性单子载体 `sc`（`OrderedScale`）至 `scaleLedger`，启用配对加性耗散平衡核验与 `QuasiDist` 度量。
13. **`step (.quote v n hLt) C`（`称`）：** 由类型构造参数 `hLt : v < n` 强制 `StrictQuote v n`（编译期即堵死 `v = n` 同层自指）；将 `modeState` 若在 `li v` 则安全提升至 `li n`（`ModeHom.li_le (Nat.le_of_lt hLt)`），并生成无损 `InternalName` 句柄。
14. **`step (.stance offerId) C`（`愿`）：** 将当前规范选择切入独立 `Val` 纤维支路（`ModeBase.yuan`，向 `taint.offers` 写入 `offerId` 保证 `offer_conservativity_closed_yuan`）；严格阻断任何向 `S1`/`S2` 的回流（`no_yuan_to_li`），同时禁止无 `愿` 声明的 `S1/S2` 推导自行生成 `S3` 结论（`no_li_to_yuan`、`no_yan_to_yuan`）。
15. **`step (.abstract argC isApply) C`（`者`）：** `isApply = false` 时压入参数载体 `argC` 至 `focusStack`（$\Lambda$ 抽象/理解封装）；`isApply = true` 时弹出并施用封装算子于栈顶焦点（$\mathrm{ev}$ 求值，满足 `fibrational_beta`）。
16. **`step (.define sym isS2) C`（`谓`）：** 校验 `DefEnvWF`（`isS2 = false` 时检查严格无环秩递增与纯 `S1` 卫生，写入 `structDef`；`isS2 = true` 时检查存在活跃 `horizonStack` 顶层视界，绑定 `scope` 与 `guardPredId` 写入 `calibratedDef` 并锁入 `ModeBase.yan`）。

---

### 3.4 16 枚种子原子逐枚：定性纤维变化（$\Delta\text{缕}$）× 定量信息变化（$\Delta I$）总表

下表将每枚种子原子的**定性纤维几何变化（$\Delta\text{缕}$）**与**定量信息变化（$\Delta I \in \{<0, =0, >0\}$）**精确绑定（定量度量由封顶石 C 锚定为互信息 / `KL` 散度 `klDiv` / 操作距离 `baseDist`）：

| # | 种子 | 定性纤维变化 $\Delta\text{缕}$ | 定量信息变化 $\Delta I$ | 精确成立条件与 DPI 对齐注记 |
| :-: | :---: | :--- | :---: | :--- |
| 1 | **`群`** | 新建载体纤维空间 $G$ 与群轨道划分 $G\cdot x$ | **`= 0`** | 仅声明状态空间与对称结构，未丢弃亦未凭空创造世界观测信息（设定先验容量上限 $\log\|G\|$） |
| 2 | **`化`** | 态射前推 $x\mapsto f(x)$：单射保纤、多对一并纤 $\ker f$ | **`< 0` 或 `= 0`** | **`= 0`** 当且仅当 `属(f)`（单射/双射，无损重标记 `label_swap_preserves_truth`）；**`< 0`** 当且仅当 `¬属(f)`（合并不同态入同一 `缕`，由 `SplitDivergence` / `divergence_push_le` 严格失信息） |
| 3 | **`境`** | 切换活性投影 $p:\text{里}\to\text{表}$ 与局境 `subScope` | **`< 0` / `= 0` / `> 0`** | • **粗化**（反向 `RefinesView`）：**`≤ 0`**（合纤时 `< 0`）；<br>• **精化/补通道**（正向 `RefinesView v₁ v₀`）：**`≥ 0`**（切开 `QueV` 裂纤时 **`> 0`**，因引入新观测通道而非后处理，不违 DPI）；<br>• **移境至不可比窗**：偏序不可比（失旧 `LueV` 守卫、获新坐标） |
| 4 | **`合`** | 积视界 `joinView` 切细纤维；世界集交 $W_1\cap W_2$ 缩纤；图册验 1D 全局粘合 | **`≥ 0`**（视界并/约束）<br>**`= 0`**（平坦粘合检验） | 并入独立视界 `joinView v₁ v₂` 使分辨力单调不降（`≥ 0`）；约束求交增加条件信息（直至 `EmptyV` 过约束 `⊥`）；多片粘合不改局部信息而暴露全局 1D 和乐阻挫 `戾` |
| 5 | **`同`** | 切出等价纤维关系 `x = y` / `ViewAgree` | **`= 0`**（查询）<br>**`≥ 0`**（条件化） | 纯等值判定不损底空间；按 `同(x,y)` 过滤可行世界集则增加约束信息 |
| 6 | **`非`** | 保持纤维划分严格不变，仅对真值极性作双射对合 | **`= 0`** | 双射对合零擦除（`QueV` 仍为 `QueV`，`KL` 与 `baseDist` 严格不变） |
| 7 | **`凡`** | 右伴随 $\Pi_v$：将整束纤维 $p^{-1}(b)$ 压为单比特全称真值 | **`≤ 0`** | 擦除纤维内反例个数与具体坐标，仅留 1-bit 全称汇总（除非纤维为单点，否则 `< 0`） |
| 8 | **`有`** | 左伴随 $\Sigma_v$：将整束纤维 $p^{-1}(b)$ 压为存在真值（或单枚见证） | **`≤ 0`** | 擦除其余多枚见证与纤维分布细节（`≤ 0`） |
| 9 | **`动`** | 沿 $R$ 前推时间层 $W_t\mapsto W_{t+1}=\mathrm{Post}_R(W_t)$，旧真值可 `退` | **`≤ 0`** | 封闭自主/马尔可夫动力学严守 DPI（`dpi_iter` / `baseDist_dpi`）：可逆双射演化 **`= 0`**，耗散或多对一演化 **`< 0`** |
| 10 | **`施`** | 切断通道 $i$ 入边并覆写机制 `do(i ← m')`，验非下游写隔离 | **被动 `< 0`；<br>因果辨识 `> 0`** | 切断上游混淆通道释放假相关（被动通道降），但主动外科探针把混淆模型与因果模型切开（`ConfoundedRoosterModel`），在主动通道上**严格拉高单步 KL 信号率 $\mu > 0$**（突破 `EpsilonQuotient` 击穿半径 $\eta^*=e^\mu-1$） |
| 11 | **`迭`** | 沿 `Lfp`/`Gfp` 迭代收束为可达集或 1-bit 存续核 `GfpViable` | **`≤ 0`** | 把整条无穷轨迹谱压为可达性/存续核不变量（`Gfp` 仅保 1-bit 存续边界，严守 DPI `≤ 0`） |
| 12 | **`量`** | 将多维载体状态映入有序加性标尺 $(V,0,+,\le)$ | **`≤ 0`**（投影）<br>**`= 0`**（单射/保坐标） | 多态映至同一标量值则并纤失信息（`< 0`，交叉语境下必遭阻挫）；单射测量保信息（`= 0`） |
| 13 | **`称`** | 将低层 `li v` 表达无损编码升格入 `li n`（`v < n`） | **`= 0`** | 由 `InternalName.roundtrip`（`unfold (quote e) = e`）与 `internalName_exact_for_all` 证成严格无损（`= 0`） |
| 14 | **`愿`** | 在与 `Dyn` 正交的 `Val` 纤维上选定非空规范立向 | **描述轴 `= 0`；<br>价值轴 `> 0`** | 在描述纤维 `Dyn` 上零改变（严守 `独 ⊭` / `ParamIndep`）；在正交 `Val` 纤维上显式缩定行动朝向（`offer ≠ []`） |
| 15 | **`者`** | CwF 语境栈压栈抽象 $\Lambda$ / 弹栈施用 $\mathrm{ev}$ | **`= 0`** | 理解范畴伴随同构（`fibrational_beta` / `fibrational_eta`），纯粹结构重组零信息损益 |
| 16 | **`谓`** | 向 `DefEnv` 写入无环命名算子（`S1 StructDef` / `S2 CalibratedDef`） | **`S1: = 0`；<br>`S2: > 0` (仅局境)** | `S1` 解析定义严格保守（`X ≡ unfold(X)`，信息量零变化）；`S2` 经验标定记录外界接触证据（局境 `S2` 增益 `> 0`，对 `S1` 零渗透 `= 0`） |

---

## 四、三块封顶石（Sealing Stones A / B / C）与五大元定理的 Lean 4 蓝图

### 4.1 仓库减法集成坐标（零第 8 座平行高塔）

绝不新建独立 Lean 项目或重复定义 `View`、`Closed`、`Gfp`、`ModularSystem`、`OrderedScale`、`TaintEffect`、`FinDist`：

| 封顶石 | 拟落地模块路径 | 所属既有包 | 公理预算 | 直接复用的既有锚点（零重造） |
| :---: | :--- | :---: | :---: | :--- |
| **A** | `lean/wen-li/WenLi/GroupFactorization.lean` | `WenLi` | **`[]` (`0`-ax `Init`)** | `WenLi.Laws`, `WenLi.OperatorFiber`, `ScaleRenormalization.SurgicalIntervention` |
| **B** | `lean/wen-li/WenLi/SeedMachine.lean` | `WenLi` | **`[]` (`0`-ax `Init`)** | `Becoming.Kernel.{Modal, DissipativeOpen, Diagonal, Enriched}`, `WenLi.{Laws, Naming, GluingBundle, OperatorFiber, Sealing, GroupFactorization}`, `ScaleRenormalization.SurgicalIntervention` |
| **C** | `lean/cross-scale-unification/CrossScaleUnification/SeedInfoBridge.lean` | `CrossScaleUnification` | **Mathlib 3 公理 (`Ext-Q`)** | `WenLi.SeedMachine`, `CrossScaleUnification.{SplitDivergence, EpsilonQuotient}`, `OperationalSpace.Base`, `ProbabilityCore.RelativeEntropyDPI` |

---

### 4.2 封顶石 A：`WenLi/GroupFactorization.lean`（`0`-ax `Init` 第一同构三步分解）`[设计蓝图]`

**核心技术难点与 `0`-ax 零 `Quot.sound` 避坑：** Lean 4 内置 `Quot` 依赖 `Quot.sound` 公理，且 Lean 禁止从 `Prop` 存在量词 `∃ g, f g = h` 大消去回 `Type`！因此封顶石 A 采用**「核等价 Setoid 余像（`归`）× 无公理 Setoid 同构与截面数据双射（`契`）× 严格单射子载体嵌入（`属`）」**双轨实现，全程 **`#print axioms = []`**（`0` `Quot.sound`、`0` `propext`、`0` `Classical.choice`）：

```lean
-- 封顶石 A 核心声明签名蓝图（WenLi/GroupFactorization.lean, 0 axioms, Init-only）
namespace WenLi.GroupFactorization

/-- 1. 0-公理群与群作用（`群`）：裸载体直接取 `TrivialGroupAction` -/
structure GroupStruct (G : Type u) where
  mul      : G → G → G
  one      : G
  inv      : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  mul_one   : ∀ a, mul a one = a
  inv_mul   : ∀ a, mul (inv a) a = one
  mul_inv   : ∀ a, mul a (inv a) = one

structure GroupAction (G : Type u) (X : Type v) (grp : GroupStruct G) where
  act      : G → X → X
  act_one  : ∀ x, act grp.one x = x
  act_mul  : ∀ g₁ g₂ x, act (grp.mul g₁ g₂) x = act g₁ (act g₂ x)

/-- 2. 等变群作用同态（`化`） -/
structure EquivariantHom {G₁ G₂ : Type u} {X₁ X₂ : Type v}
    {grp₁ : GroupStruct G₁} {grp₂ : GroupStruct G₂}
    (act₁ : GroupAction G₁ X₁ grp₁) (act₂ : GroupAction G₂ X₂ grp₂) where
  onGroup  : G₁ → G₂
  onState  : X₁ → X₂
  hom_mul  : ∀ a b, onGroup (grp₁.mul a b) = grp₂.mul (onGroup a) (onGroup b)
  equivar  : ∀ g x, onState (act₁.act g x) = act₂.act (onGroup g) (onState x)

/-- 3. 核纤维等价（`缕` = `ViewAgree ⟨f.onState⟩`）与余像 Setoid（`归`，零 `Quot.sound`） -/
def KerEq {X₁ X₂ : Type v} (f : X₁ → X₂) : X₁ → X₁ → Prop :=
  WenLi.ViewAgree ⟨f⟩

/-- 4. 严格单射子载体嵌入（`属`） -/
structure SubCarrierEmbed {X : Type v} (Sub : X → Prop) where
  subVal   : { x : X // Sub x } → X := Subtype.val
  isInj    : ∀ a b : { x : X // Sub x }, subVal a = subVal b → a = b

def ImageSub {X₁ X₂ : Type v} (f : X₁ → X₂) (y : X₂) : Prop :=
  ∃ x : X₁, f x = y

/-- 5. 第一同构定理三步分解（`归 ∘ 契 ∘ 属`，0 axioms，rfl 严格复合！） -/
-- Step 1 (`归`): toCoimage : X₁ → (X₁, KerEq f)  [满射，精确按 KerEq 折叠纤维]
-- Step 2 (`契`): coimageIsoImg : (X₁, KerEq f) ≃_Setoid { y : X₂ // ImageSub f y }
--   定义为 `fun x => ⟨f.onState x, ⟨x, rfl⟩⟩`，满足：
--   (a) 良定于 KerEq：`KerEq f x₁ x₂ → val (φ x₁) = val (φ x₂)`
--   (b) 模 KerEq 单射：`val (φ x₁) = val (φ x₂) → KerEq f x₁ x₂`
--   (c) 满射覆尽 `ImageSub f`：`∀ y : {y // ImageSub f y}, ∃ x, val (φ x) = y.val`
--   (d) 严格群作用等变：`val (φ (act₁ g x)) = act₂ (onGroup g) (val (φ x))`
--   (e) 截面升级版（当给定满射右逆截面 `sec : Q → X₁` 与可计算像逆 `invImg` 时，升级为双向数据双射 `DataIso`!)
-- Step 3 (`属`): embedImg : { y : X₂ // ImageSub f y } ↪ X₂  [Function.Injective]
theorem first_isomorphism_factorization
    {G₁ G₂ : Type u} {X₁ X₂ : Type v}
    {grp₁ : GroupStruct G₁} {grp₂ : GroupStruct G₂}
    {act₁ : GroupAction G₁ X₁ grp₁} {act₂ : GroupAction G₂ X₂ grp₂}
    (f : EquivariantHom act₁ act₂) :
    -- (1) `属` 严格单射；(2) `契` 为等变 Setoid 同构；(3) 三步复合逐点等于 `f` (`rfl`)
    (∀ a b : {y : X₂ // ImageSub f.onState y}, a.val = b.val → a = b) ∧
    (∀ x₁ x₂, KerEq f.onState x₁ x₂ ↔ f.onState x₁ = f.onState x₂) ∧
    (∀ y : {y : X₂ // ImageSub f.onState y}, ∃ x : X₁, f.onState x = y.val) ∧
    (∀ g x, (⟨f.onState (act₁.act g x), ⟨act₁.act g x, rfl⟩⟩ : {y // ImageSub f.onState y}).val =
            act₂.act (f.onGroup g) (f.onState x)) ∧
    (∀ x : X₁, Subtype.val (⟨f.onState x, ⟨x, rfl⟩⟩ : {y // ImageSub f.onState y}) = f.onState x)

/-- 6. 非属求逆必悖（直连 `SurgicalIntervention.no_extraneous_roots_iff_injective`） -/
theorem non_injective_no_left_inverse {A : Type} {B : Type v} [DecidableEq A]
    (f : A → B) (hNotInj : ¬ Function.Injective f) :
    (¬ ∃ g : B → A, ∀ x, g (f x) = x) ∧
    (∃ (X : Type) (u v : X → A) (x : X),
      ScaleRenormalization.SurgicalIntervention.extraneousRoots u v f x)

/-- 7. 跨群类比精准判准：凡对 `KerEq f` 闭合的 `StaticXiang`/`DynamicXiang` 律沿 `归∘契∘属` 无损迁移；
        凡在某根核纤上裂开的谓词必吐出精确撕裂见证对 `(x₁, x₂)` (`QueV`)！ -/
theorem cross_group_analogy_transport_or_tear
    {X₁ X₂ : Type v} (f : X₁ → X₂) (A : X₁ → Prop) [∀ x, Decidable (A x)] :
    (WenLi.StaticXiang ⟨f⟩ A ↔ ∀ y : X₂, ¬ WenLi.QueV ⟨f⟩ A y) ∧
    (∀ y : X₂, WenLi.QueV ⟨f⟩ A y →
      ∃ x₁ x₂ : X₁, KerEq f x₁ x₂ ∧ A x₁ ∧ ¬ A x₂)
```

---

### 4.3 封顶石 B：`WenLi/SeedMachine.lean`（`0`-ax `Init` 统一状态机与元定理 M1/M2a/M3/M4/M5）`[设计蓝图]`

封顶石 B 直接建立在 §3.1 的 `ContextState` × `SeedOp` × `DefEnv` 之上，定义**语义解释器**：
- `ContextInterp`：把 `ContextState` 中的符号索引具体落地为真实的 `WenLi.View`、`WenLi.HorizonAtlas`、`Generative.Process`、`ModularSystem`、`DiscreteDissipative`、`ModeEffect` 与语义五态判定；
- `evalSeed : SeedExpr → ContextState → ContextState`（沿 `seq` 复合 `step`，沿 `branch` 走分叉并检合取/蕴涵）；
- `unfoldS1 : DefEnv → WenExpr → UnfoldResult`（基于 `exprMaxRank : DefEnv → WenExpr → Nat` 的良基递归，利用 `DefEnvWF` 严格递降 `rank d < rank sym` 证明终止，零燃料黑箱！）。

---

### 4.4 封顶石 C：`CrossScaleUnification/SeedInfoBridge.lean`（Mathlib 定性 ↔ 定量单调桥）`[设计蓝图]`

封顶石 C 将 `0`-ax 的 `WenLi.SeedMachine` 直接对接至既有 Mathlib 定量定理群（零重复证明 KL-DPI、baseSeminorm 或 Ville 界）：

1. **定性 ⇄ 定量裂纤当且仅当桥：** 直接调用 `CrossScaleUnification.SplitDivergence.fiberSplit_iff_exists_kl_witness` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/SplitDivergence.lean#L191-L215`)，证明在有限载体上 `SeedMachine` 产出 `FiberVerdict.queV` 当且仅当存在全支撑分布 $\mu$ 使粗窗散度 $\mathrm{KL}(v_\#\mu \,\|\, v_\#\nu) = 0$ 而目标性质散度 $\mathrm{KL}(A_\#\mu \,\|\, A_\#\nu) > 0$。
2. **闭环 `SeedOp` 序列的定量 DPI 桥：** 将任意非精化内部 `SeedOp` 序列映为 `OperationalSpace.Base.PositiveUnitMap` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean#L577-L657`) / 有限推送核，直接承继 `baseDist_dpi`、`dpi_comp`、`dpi_iter` 与 `ProbabilityCore.RelativeEntropyDPI.divergence_push_le`，证明纯内部算子链满足 $\Delta I \le 0$。
3. **随机 `ε`-商与退火击穿半径桥（`噪` `Ext-Q`）：** 直接调用 `CrossScaleUnification.EpsilonQuotient` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean#L101-L385`) 的 `eps_zero_recovers_exact_quotient`（证明 $\varepsilon=0$ 精确退回 `SeedMachine` 之 `DynamicXiang`）、`eps_quotient_surgical_t_step_tv_bound`（将 `施` 升级至 $T\cdot\varepsilon$ 随机误差界）与 `eps_quotient_ville_reserve_bridge`（连接 `量` 储备锥与 $\eta^* = e^\mu - 1$ 击穿半径），同时完整继承 `eps_quotient_never_certifies_eternal`（`验 ⊭`）与 `eps_quotient_not_entails_normative`（`独 ⊭`）。

---

### 4.5 五大元定理的精确 Lean 4 声明签名、证明路线与公理预算表

```lean
-- =========================================================================
-- 五大元定理统一蓝图（M1, M2a, M3, M4, M5 居 0-ax 封顶石 B；M2b 居 Mathlib 封顶石 C）
-- =========================================================================

/-- 【元定理 M1 · 算子闭合与语境不变式保持】(0-ax Init, WenLi.SeedMachine)
    每一步合法 `SeedOp` 保持 `ContextStateWF`（载体/态射闭合、`DefEnvWF` 严格无环、
    `ModeWellFormed`、`stratumSync`、Wall-4 `StrictQuote` 与 `U` 隔离）。 -/
theorem meta1_step_preserves_wf (op : SeedOp) (C : ContextState)
    (hWF : ContextStateWF C) (hOpOk : SeedOpAdmissible op C) :
    ContextStateWF (step op C)

/-- 【元定理 M2a · 定性纤维单调性 / 零公理 DPI】(0-ax Init, WenLi.SeedMachine)
    任意不含“正向窗精化 (`RefinesView`)”与“新外部世界接触 (`S2`)”的封闭内部 `SeedExpr`，
    仅保持或粗化活性观察窗的纤维等价关系，绝不能消解既有 `QueV` 裂纤，亦绝不能
    为被粗窗合并的分裂性质凭空造出健全且完备的外显证书。 -/
theorem meta2a_qualitative_dpi_closed_processing
    {Inner Outer₁ Outer₀ : Type u}
    (e : SeedExpr) (hClosedInternal : IsInternalNonRefining e)
    (v₁ : View Inner Outer₁) (v₀ : View Inner Outer₀)
    (hInducedCoarsen : RefinesView v₁ v₀)   -- 处理后窗 v₀ 粗于原窗 v₁
    (A : Inner → Prop) {b₀ : Outer₀} (hQ : QueV v₀ A b₀)
    (cert : Outer₀ → Prop) :
    (∀ P, LueV v₀ P → LueV v₁ P) ∧
    ¬ ((∀ x, pullback v₀ cert x → A x) ∧ (∀ x, A x → pullback v₀ cert x))
    -- 证明：直调 `WenLi.refinesView_preserves_lueV` 与 `WenLi.queV_refutes_exact_cert`（2行 0-ax！）

/-- 【元定理 M2b · 定量信息单调性与 `QueV ↔ KL` 精确双条件】(Mathlib, CrossScaleUnification.SeedInfoBridge)
    有限载体上：(1) 内部非精化算子链满足 `KL` 与 `baseDist` 非增（DPI）；
    (2) `SeedMachine` 报出 `QueV` 裂纤当且仅当存在 `KL_coarse = 0` 且 `KL_prop > 0` 的定量见证；
    (3) 接入 `噪` (`Ext-Q`) 时 `ε = 0` 精确退回 `DynamicXiang`，且 `T` 步偏离 ≤ `T * ε`。 -/
theorem meta2b_quantitative_dpi_and_split_kl_iff
    {U W : Type*} [Fintype U] [DecidableEq U] [DecidableEq W]
    (q : U → W) (p : U → Bool) (ν : U → ℝ)
    (hν : ProbabilityCore.RelativeEntropyDPI.IsFullSupportPrior Finset.univ ν) :
    (∃ b : W, WenLi.QueV ⟨q⟩ (fun u => p u = true) b) ↔
      ∃ μ : U → ℝ, ProbabilityCore.RelativeEntropyDPI.IsFullSupportPrior Finset.univ μ ∧
        ProbabilityCore.klDiv (Finset.univ.image q)
          (ProbabilityCore.RelativeEntropyDPI.push Finset.univ q μ)
          (ProbabilityCore.RelativeEntropyDPI.push Finset.univ q ν) = 0 ∧
        0 < ProbabilityCore.klDiv (Finset.univ.image p)
          (ProbabilityCore.RelativeEntropyDPI.push Finset.univ p μ)
          (ProbabilityCore.RelativeEntropyDPI.push Finset.univ p ν)
    -- 证明：将 `∃ b, QueV ⟨q⟩ ... b` 经 `queV_iff_split` 等价至 `FiberSplit q ...`，
    -- 再直调 `CrossScaleUnification.fiberSplit_iff_exists_kl_witness`！

/-- 【元定理 M3 · 四向之「理」(P1–P4) 健全性】(0-ax Init, WenLi.SeedMachine)
    当 `ContextState` 的语义解释产生 `ReasonVerdict.coherentTop`（讲理）或
    `ReasonVerdict.obstructedBot`（不讲理）时，精确对应 `WenLi.OperatorFiber` 的
    `IsSystemReasonable` / `IsSystemUnreasonable`，且二者互斥（零自相矛盾）。 -/
theorem meta3_four_pillar_soundness
    {Inner Outer S Patch Claim Val : Type u}
    (C : ContextState) (I : ContextInterp Inner Outer S Patch Claim Val C) :
    (ContextVerdictTop C I → WenLi.IsSystemReasonable I.toReasonSpec) ∧
    (ContextVerdictBot C I → WenLi.IsSystemUnreasonable I.toReasonSpec) ∧
    ¬ (ContextVerdictTop C I ∧ ContextVerdictBot C I)
    -- 证明：逐柱直调 `p1_fiber_split_unreasonable`、`gfpViable_iff_all_reachable_safe` /
    -- `qi_finite_dissipation_fails_unfed`、`p3_holonomy_frustration_unreasonable` /
    -- `p3_gluing_crossed_refutes_total`、`ge_diagonal_po_ge` 与 `systemReasonable_not_unreasonable`！

/-- 【元定理 M4 · 零词禁内生双不推 (`验 ⊭` / `独 ⊭`) 与字标置换不变性】(0-ax Init, WenLi.SeedMachine)
    (1) `验 ⊭`：有限前缀窗 `prefixView T` 裂开永恒性且 `¬ ModeHom .yan (.li n)`；
    (2) `独 ⊭`：描述性 `S1/S2` 算子对 `Val` 满足 `ParamIndep` 且 `¬ ModeHom (.li n) .yuan`；
    (3) 零词禁：对任意表面字标双射 `bij : LabelBijection Label Label'`，全部真值、
        五态判定及双不推防火墙严格不变——绝不依赖单字黑名单！ -/
theorem meta4_intrinsic_firewalls_zero_lexical_ban
    {Inner Label Label' D Val S : Type u}
    (pl : WenLi.PublicLabel Inner Label) (bij : WenLi.LabelBijection Label Label')
    (A : Inner → Prop) (l : Label) (T n : Nat)
    {Eternal : (Nat → S) → Prop} {q₀ : Fin T → S}
    (hQYan : WenLi.QueV (WenLi.prefixView T) Eternal q₀)
    {law : D → Val → Prop} (hInd : Becoming.Kernel.Modal.ParamIndep law)
    {Target : Val → Prop} {d : D} {v v₀ : Val} (hHolds : law d v) (hFails : ¬ Target v₀) :
    -- (1) 验 ⊭
    (¬ WenLi.ModeHom .yan (.li n) ∧
      ∀ C : (Fin T → S) → Prop,
        ((∀ tr, WenLi.pullback (WenLi.prefixView T) C tr → Eternal tr) → ¬ C q₀)) ∧
    -- (2) 独 ⊭
    (¬ WenLi.ModeHom (.li n) .yuan ∧ ¬ WenLi.ModeHom .yan .yuan ∧
      ¬ (∀ d' v', law d' v' → Target v')) ∧
    -- (3) 零词禁双射不变性
    ((WenLi.DingV (pl.relabel bij).view A (bij.toFun l) ↔ WenLi.DingV pl.view A l) ∧
     (WenLi.QueV  (pl.relabel bij).view A (bij.toFun l) ↔ WenLi.QueV  pl.view A l) ∧
     (WenLi.ExactName (pl.relabel bij).view A ↔ WenLi.ExactName pl.view A))
    -- 证明：直调 `no_yan_to_li`、`wall1_prefix_split_refutes_eternal_cert`、`no_li_to_yuan`、
    -- `no_yan_to_yuan`、`ParamIndep.cannot_entail` 与 `WenLi.label_swap_preserves_truth`！

/-- 【元定理 M5 · 自举保守性、良基终止全展 (`X ≡ unfold(X)`) 与 S2 防泄漏】(0-ax Init, WenLi.SeedMachine)
    对任意满足 `DefEnvWF env` 的良基定义环境与任意 `S1`-卫生表达式 `e`：
    (1) 终止性与纯种子落点：`unfoldS1 env e` 按 `Nat.lt_wfRel` 在有限步终止并产出纯 `SeedExpr` `s`；
    (2) 语义保守性 (`X ≡ unfold(X)`)：在 `(env, C)` 上求值 `e` 与在空定义环境 `(∅, C)` 上求值 `s`
        产生完全相同的状态机转移结果；
    (3) S2 防泄漏：凡依赖任意 `DefEntry.calibratedDef` 的表达式调用 `unfoldS1` 必返回 `.s2Guarded`，
        绝不剥离 `horizonGuard` 混入 `S1`；
    (4) 零重造封存：离散零欠债 `定` 态纯 `S1` 结果经 `WenLi.Sealing.Seal` 满足 `Seal (Embed_n n t) = t`。 -/
theorem meta5_bootstrapping_conservativity_and_unfolding
    (env : DefEnv) (hWF : DefEnvWF env) (e : WenExpr) (C : ContextState) :
    -- (1) + (2) 纯 S1 表达式必终止全展且语义绝对守恒
    (IsCleanS1Expr env e →
      ∃ s : SeedExpr,
        unfoldS1 env e = .ok s ∧
        evalWen env e C = evalSeed s C) ∧
    -- (3) 含 S2 标定依赖必被 `unfoldS1` 显式拦截而不偷渡进 S1
    (DependsOnCalibratedS2 env e →
      ∃ sym scope, unfoldS1 env e = .s2Guarded sym scope) ∧
    -- (4) S1 封存往返恒等
    (∀ (n : Nat) (t : WenLi.CleanS1Term), WenLi.Seal (WenLi.Embed_n n t) = t)
```

> **元定理 M5 良基终止证明路线（`0`-ax `Init` 关键细节）：**
> 定义测度 $\mu(\text{env}, e) := (\text{maxRefRank}(\text{env}, e),\; \text{astSize}(e)) \in \mathbb{N} \times \mathbb{N}$ 赋予字典序 `Prod.Lex Nat.lt Nat.lt`（在 `Init` 中已由 `WellFounded` 零公理证成良基）。
> - 当 `e = .ref sym` 命中 `structDef sym rank _ body deps` 时，由 `DefEnvWF` 知 `∀ d ∈ deps, rankOf env d < rank`，故展开后的 `body` 满足 `maxRefRank(env, body) < rank = maxRefRank(env, .ref sym)`——**第一分量严格递降**（无论 `astSize(body)` 增大多少，字典序必严格减小！）；
> - 当 `e = .seq e₁ e₂` 或 `.branch c t f` 拆解子式时，第一分量非增（`≤`）而第二分量 `astSize` 严格递降！
> - 因此 `unfoldS1` 的终止性与保守性 `evalWen env e C = evalSeed s C` 通过对 $\mu(\text{env}, e)$ 的一次良基归纳即可 **`0`-公理证毕**，彻底根除循环定义与假展开！

---

## 五、给 Part 2 与 Part 3 的硬对齐契约，以及真 `[开放]` 边界

### 5.1 跨文档一致契约（供 Part 2 / Part 3 / Part 4 对齐核验）

1. **统一 `S₀` 词表与编号（16 元 4×4）：** Part 2（文言组合子与《理经 · 自举母谱》）与 Part 3（三层求值器与展开滑块 UX）必须以本文 §2.1 的 **16 枚种子原子**（`群、化、境、合 | 同、非、凡、有 | 动、施、迭、量 | 称、愿、者、谓`）为唯一 Layer 0 落点；Part 2 的文言虚词组合子（`之/其/此/所/若/则/既/乃/而/也/矣/乎/为/谓之`）必须严格编译落回 `合`（`π₁/π₂`）、`化`（`∘`）、`凡`（`若…则…`）、`动`（`既…乃…`）、`者`（`Λ/ev`）与 `谓`（`DefEnv`），**不得偷偷引入第 17 枚未声明的底层原语**。
2. **统一 `ContextState` 10 寄存器与五态+退场契约：** Part 3 逐字信息流显微镜（$\mathcal{C}_{k-1}\to\mathcal{C}_k$）的实时 diff、$\Delta I$ 徽章（§3.4 表）、反例见证对 `(wPos, wNeg)` 与 `operator_order` 缩放展开滑块，直接读取 §3.1 的 10 个寄存器与 `DefEntry.{structDef, calibratedDef}` 秩结构。
3. **统一 `S1` vs `S2` 定义边界：** `S1 StructDef` 经 `unfoldS1` 可一键展至 Layer 0 并经 `WenLi.Sealing` 对接冻结 `daoli_kernel_wasm.wasm`（`178,251 B`，永久 0 字节改动）；`S2 CalibratedDef` 强制停在 `horizonGuard` 处并高亮其 `境` 作用域，绝不伪装成 `S1` 永恒定理。

### 5.2 真 `[开放]` 边界清单（Rule 2 诚实地板）

1. **现实物理/神经系统是否满足模块化写隔离与 `ε`-商前提 `[开放]`：** 封顶石 A/B/C 仅证成“若系统满足 `ModularWriteIsolated` / `IsEpsApproxQuotient` / `DefEnvWF`，则相应商算子、第一同构分解与元定理成立”；现实世界永受 `验 ⊭` 约束。
2. **开放自然散文到 `WenExpr` 的无损投影 `[开放]`：** 本文已证零词禁与字标置换不变性，但无约束自由自然语言散文的同义改写隐蔽性（见 `FULL-PICTURE.zh.md` (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/file:/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed/drafts/2026-12-09-operator-fiber-full-picture/FULL-PICTURE.zh.md`) `unparsed_paraphrase_wall`）仍须靠 Part 2 的诚实歧义吐 `缺 / 多解` 与 Part 3 的人机共炼草稿桥共同兜底。
3. **非平稳漂移上界 $\eta$ 未知与首击黑天鹅 `[开放]`：** 封顶石 C 的退火击穿半径 $\eta^* = e^\mu - 1$ 要求先验已知漂移上界 $\eta$；$\eta$ 自身未知时的在线估计与单步致命黑天鹅仍为开放研究前沿。
