# 极小自举「文」算子–纤维系统权威总设计（`DESIGN.zh.md`）

> **权威定位与汇聚声明（[`AGENTS.md`](../../../AGENTS.md) 规则 1、2、4、7）：**
> 本文汇总 [`01-seed-kernel-and-context-state.md`](./01-seed-kernel-and-context-state.md)、[`02-classical-wen-combinators-and-bootstrap-canon.md`](./02-classical-wen-combinators-and-bootstrap-canon.md)、[`03-evaluator-architecture-benchmark-and-ux.md`](./03-evaluator-architecture-benchmark-and-ux.md) 并完整落定 [`04-adversarial-design-critique.md`](./04-adversarial-design-critique.md) 全部 **13 项硬阻塞裁决（`B1–B13`）**，作为可直接排入 `BECOMING-WORKBOARD.md` 施工的**唯一权威执行规范**（凡前置分卷与本文冲突处，一律以本文为准）。
>
> **地位标尺：** **`[模内已证]`**（仓库现有 Lean 4 机检定理）、**`[已存在基座]`**（已直读核验之代码与冻结 WASM）、**`[设计契约]`**（待落地之类型/算法/ABI 规范）、**`[预注册金标]`**（编码前冻结盲测集）、**`[论证]`**（数理不可定义性证明）、**`[开放]`** / **`【立】`**（真未决界与公开立场）。全程严守 **`验 ⊭`**（有限观测永不签发永恒证书）、**`独 ⊭`**（纯动力学永不推出规范立向）、**零词禁字标置换不变性**与**规则 2 `如 = unmapped_yet`**。

| 阻塞项 | 核心修复落点（全文逐条闭合 `04` `B1–B13`） | 所在章 |
| :-: | :--- | :-: |
| **B1** | 锁死 `S₀` 16 元一阶载体量化纪律（保 EF/Presburger Padoa 证明）；高阶见证走显式模式参数或 Tier 3 μCIC；`竭` 改一阶 `非(迭.gfp 可续)` | 一、三 |
| **B2** | `合` 严限为 `(×, ⟨,⟩, π₁, π₂, ∧)`；`图册 / 步传 / 环传 / 戾` 在 Layer 3 显式展开，零偷渡原语 | 一、三 |
| **B3** | `量` 明示 `(零, 益, 不越)` 与 `scale_kind ∈ {Nat, Rat, Real}`；`竭` 明示 `离散量` 或 `Rat` 一致正下界 `δ`；`和` 修正为 **`耗₁+耗₂ ≤ 补₁+补₂`** | 一、三 |
| **B4** | 拆分 `镜`（`S1` 四结构支 + 工程展示契约）；`止` 改用 `施.channel` 静滞（零 `动_a`）；`和` 外提 `有 r` 且 `守` 接状态谓词；拆分 `缺` 与 `动裂`；统一 **`武 := 止(戈)` (rank 2)** | 三 |
| **B5** | 根除 `逾 → 不逾` 自环（改 `量.不越`）；洗净《理经》5 处前向/撞车（`属/归/欲/守/既`）；登记 `无/益/不越/零/一/当且仅当/乃/然`；全谱精确秩 `1+max(deps)` | 三 |
| **B6** | `SeedExpr` 携操作数（`define.body`、`quote.expr`、`glue` 积/合取）+ 可执行 `evalSeed`；重写 M2a/M4 对 `evalSeed` 实证；封顶石 A 补 `onGroup` 群核商引理 | 二、四 |
| **B7/B8** | 三卷与引擎/UX 全面锁死 **16 元 `S₀`** 与 **10 核心 + 2 瞬时 `ContextState`** 唯一字段契约 | 一、二、五 |
| **B9** | 补齐 6 条古典组合子修复：`所[不/非]V` + `之` 槽检、`MetaFork` $B_{\max}=4$ fail-closed + 语气 `其`、`，若` `has_seen_ze`、多纤 `为`、连续开放字 `UNMAPPED_RUN` + 裸 `既`、双 `乎` 选择问 | 三 |
| **B10/B13** | 确立 **单一 SSOT 求解器** `wen-sitop.wasm`（Ops `0..9`）+ `<250` 行 Python 薄桥 + `<200` 行 0-TCB 重放器；Tier 1 按元数分级；2.3a 群和乐 + 2.3b 关系 CSP；2.2 `BigRat`/`CheckedI64` + `Nat` 整性 + `RatWire`/Lean 二进制 `Pos`；角色保型一般映射类比搜索 | 五、六 |
| **B11/B12** | 28 篇金标诚实劈分为 **20 篇确定性 L1 古典文言 + 8 篇散文草稿桥 (`S2_UNTRUSTED_SKETCH`)**；逐篇修净 `P11/15/16/20/21/22/23/25/28`；Layer 5 补入锚定中立之 **`生命`** | 三、五 |

---

## 第一章 · 统一架构与终审 16 元 `S₀` 种子核

### 1.1 总架构：以状态机为「道理」的活体呈现 `[设计契约]`

一切结构、动力学、代数方程与无括号古典文言皆为作用在**活语境–纤维状态 $\mathcal{C}$** 上的确定性算子流 $\mathcal{C}_0 \xrightarrow{o_1} \mathcal{C}_1 \to \cdots \xrightarrow{o_k} \mathcal{C}_k$。系统直接锚定仓库既有 `0`-公理 `Init` 基座（`Modal.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean`)、`DissipativeOpen.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean`)、`Diagonal.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean`)、`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean`)、`WenLi/GluingBundle.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GluingBundle.lean`)、`WenLi/OperatorFiber.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/OperatorFiber.lean`)、`SurgicalIntervention.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean`)），遵循四条内生约束：① 无上帝视角单一内存（显式 `境` 投影、图册与可行纤）；② 五态加退场（`定/略/缺/妄/空 + 退`）；③ 零词禁内生双不推（`验 ⊭`、`独 ⊭`、`P4`）；④ 良基无环真自举与 `S1/S2` 防火墙。

```mermaid
flowchart LR
  SRC["零括号古典文言 / 可选草稿桥"] --> P2["Ch3 组合子解析器 + 《理经》DefEnv DAG"]
  P2 -->|"SeedFlowIR (纯 S₀ + 显式模式)"| DAG["HashConsedSeedDAG 展开与 S1/S2 防火墙"]
  DAG --> ENG["Ch5 单一 SSOT 引擎: wen-sitop.wasm (Ops 0..9)<br>Stage A → Tier 1(元数分级) → Tier 2(2.1–2.4) → Tier 3"]
  ENG --> REP["独立 0-TCB Python 重放器 (<200 LOC)"]
  ENG --> UX["Ch6 离线活界面 living_workbench.mjs (op 8/9)"]
  ENG -->|"纯 S1 零欠债证书"| SEAL["daoli-elab::fiber_ir (op=7) → 冻结双微核"]
  ENG -.->|"三块 Lean 封顶石 A/B/C"| LEAN["GroupFactorization + SeedMachine + SeedInfoBridge"]
```

### 1.2 终审极小自举种子核 `S₀`（16 元 4×4 + 显式子接口与一阶量化纪律）`[设计契约]`

锁死 **`S₀` = 16 枚不可约 `0`-公理原子（`rank = 0`）**。**量化铁律（修 `B1`）：** 对象层 `凡 / 有` **严守一阶载体量化**（仅对声明载体元素 $x \in C$ 量化），以同时保住 `迭`/`量` 的一阶 Padoa 不可定义性证明与 Tier 1/2 可判定性；高阶映射见证 `g : 化`（如 `析/契/贯`）与谓词参数 `A : Inner → Prop`（如 `定/缺/略/守/退`）一律为**显式参数化模式（Schema 槽位）**——在有限载体上由引擎有界搜索具体见证，需真高阶量化时经 Tier 3 升级至 `S1` μCIC / Lean 4。

| 四律象限 | # | 种子 | 显式公开之唯一数学接口（杜绝瑞士军刀与隐含常量） | 既有 Lean 锚点 |
| :--- | :-: | :---: | :--- | :--- |
| **Q1 · 载与境** | 1 | **`群`** | 声明载体 $C$ 与可选群作用 $(G,\bullet,e,(\cdot)^{-1})$（开放名词默认平凡作用 `TrivialAction`） | `GroupAction`（封顶石 A） |
| | 2 | **`化`** | 保结构态射构造与复合（$\mathrm{id}$、$g\circ f$；群载体上核验等变性） | `EquivariantHom` |
| | 3 | **`境`** | 绑定 $p:\text{里}\to\text{表}$ 为活性观察窗（`enter/refine/shift`）并管辖 `S2` 作用域 | `WenLi.View` / `RefinesView` |
| | 4 | **`合`** | **仅限**有限积 `(×, ⟨,⟩, π₁, π₂)`（含 `joinView := ⟨v₁,v₂⟩`）与合取 `∧`（`W₁∩W₂`）；**严禁**黑箱塞入 `HorizonAtlas`/`TransportStep`/`holonomy`（修 `B2`） | `joinView` / `And` / `Prod` |
| **Q2 · 衡与辨** | 5 | **`同`** | 载体内外延等同 `x = y`；与 `化` 复合切出 `ViewAgree p x y := p(x)=p(y)` | `Eq` / `ViewAgree` |
| | 6 | **`非`** | 构造性否定 `¬ P`（无须另设 `⊥`，`悖 := 非(凡 x, 同(x,x))`） | `Not` / `Empty` |
| | 7 | **`凡`** | **一阶**全称与守卫蕴涵 $\Pi_v$：`∀ x : C, P(x) → Q(x)`（含 `若…则…`） | `WenLi.PiV` / `Modal.Box` |
| | 8 | **`有`** | **一阶**构造性存在见证 $\Sigma_v$：`∃ x : C, P(x)`（`0`-ax 不可由 `¬∀¬` 互推） | `WenLi.SigmaV` / `Diamond` |
| **Q3 · 动与量** | 9 | **`动`** | 有向单步关系 $R : S \to S \to \mathrm{Prop}$ 与步钟前推 $W_{t+1}=\mathrm{Post}_R(W_t)$ | `Generative.Process` |
| | 10 | **`施`** | 显式 `ModularSystem` 接口：`(channel, override, doStep, CausalScope, ModularWriteIsolated)` | `SurgicalIntervention` |
| | 11 | **`迭`** | 一阶单调算子双极不动点 `.lfp`（`StepReach`）与 `.gfp`（`GfpViable`/`可续`） | `Modal.{Lfp, Gfp}` |
| | 12 | **`量`** | 显式有序加性幺半群签名 **`(零, 益(+), 不越(≤))`**（零碰撞 `逾`，修 `B3/B5`）+ `scale_kind ∈ {Nat[单位一, 右消去, 良基], Rat[需一致正下界 δ], Real[Ext-Q]}` | `DissipativeOpen.OrderedScale` |
| **Q4 · 格与举** | 13 | **`称`** | 严格分层引用 `v < n` 携被引用表达式 `expr`，满无损解引 `解(称(e)) = e` | `StrictQuote` / `InternalName` |
| | 14 | **`愿`** | 正交规范纤维 `Val` 立向标记（`ModeBase.yuan / S3`，`lean_anchors = []`，非空 `offers`） | `ModeBase.yuan` / `ParamIndep` |
| | 15 | **`者`** | CwF 模式抽象与施用 $(\Lambda, \mathrm{ev})$；De Bruijn 指针 `var_i ≡ π₂ ∘ π₁^i` 归 `合+化`，非第 17 原子 | `UCICDerivation.{piTranspose, piApp}` |
| | 16 | **`谓`** | 携 `body` 与严格无环秩写入 `def_env`（分轨 `S1 StructDef` / `S2 CalibratedDef`） | `WenLi.Naming` |

### 1.3 全量 16 元 Padoa 删一不可约性与四大外围界裁定 `[论证]` + `[模内已证]`

在**一阶载体量化**（`FO + LFP/GFP`）下，16 枚种子原子每一枚皆严格不可由其余 15 枚定义（删任一枚即存在双模型分离或状态机不变式塌缩）：

| 删去原子 | 不可约分离见证（一阶有效，彻底消除 `B1` 矛盾） | 删去原子 | 不可约分离见证 |
| :---: | :--- | :---: | :--- |
| **`群`** | `carriers` 恒空；4 元域上 $\mathbb{Z}_4$ 与 $\mathbb{Z}_2\times\mathbb{Z}_2$ 轨道结构无群作用不可分 | **`动`** | `SiblingCorruptSystem` 证全局 `动` 不可化归 `施` `[模内已证]`；无步推则新旧覆写坍为 `⊥` |
| **`化`** | 跨载体仅存 `id`，无法构造有损投影 $p$、等变同态或 `归∘契∘属` | **`施`** | `ConfoundedRoosterModel` 证被动 `动` 与外科 `do(i←m')` 观测等价却干预分离 `[模内已证]` |
| **`境`** | 同载体同态射 $p=\mathrm{fst}$ 下 `id` 窗（`定`）与 `fst` 窗（`缺`）不可分辨 | **`迭`** | 一阶 $k$-EF 博弈：$C_{2^{k+1}}$ 与 $C_{2^{k+1}}\sqcup C_{2^{k+1}}$ 同阶不可分，故 `Lfp`/`Gfp` 不可在 FO 定义 |
| **`合`** | `mobiusAtlas` 单片局部平凡而三片全局无截面 `[模内已证]`；无积则缺 `×/π₁/π₂/∧` | **`量`** | 一阶 $\mathrm{Th}(\mathbb{N},0,S,\le)$ 量词消去证三元加法 `益` 严格不可由 `{群..迭}` 定义 |
| **`同`** | `Bool` 上 `id`（`属`）与 `const_false` 在无等号 FO 中不可区分 | **`称`** | `claims_gap` / `strictQuote_irrefl` 证无严格分层 `v<n` 必失反思或撞对角悖 `[模内已证]` |
| **`非`** | 剩余算子皆单调正算子，全真单点模型永不能表达 `异/缺/退/悖` | **`愿`** | `ParamIndep.cannot_entail` 证纯描述律永不推出规范目标 `Target : Val → Prop` `[模内已证]` |
| **`凡`** | `0`-ax 直觉主义 Kripke 模型证 `¬∃x,¬Px ⊬ ∀x,Px` 与 `¬(A∧¬B) ⊬ A→B` | **`者`** | 仅有 `谓` 无 $(\Lambda,\mathrm{ev})$ 只能作 0-元缩写，无法封装带参算子 |
| **`有`** | `0`-ax Kripke 树模型证 `¬∀x,¬Px ⊬ ∃x,Px`，且 Lean 禁 `Prop→Type` 大消去 | **`谓`** | `def_env` 恒空，无法命名注册、建立 `operator_order` 与分轨 `S1/S2` |

- **四大外围边界终裁：** ① **`退`、`逾/小`、`器(储/耗/补)`、`竭`、`余`、`止`、`生命`、`图册/步传/贯/阻/戾`** 100% 真诚长自 `S₀`（无任何隐含常量或减法）；② **`或`**：`SeedFlowIR` 保留原生构造性 `or` 节点供引擎直接分支求解，`0`-ax Lean 核明示其通过 `量[Nat]` 的无排中律消去展开 `∃ n:Nat, (n=0→A) ∧ (n≠0→B)`；③ **`噪`**：诚实居于 Mathlib 定量桥扩展 **`Ext-Q`**（封顶石 C），绝不伪装为 `0`-ax 自举；④ **`读 [U]`**：永久隔离栏（`ModeBase.du`），绝不入推理流。

---

## 第二章 · 规范 `ContextState` (10+2) 与可执行 `SeedExpr` 状态机

### 2.1 统一规范 `ContextState` ($\mathcal{C}$) 寄存器契约（`01/02/03` 唯一共享数据模型）`[设计契约]`

彻底消除 `B7`/`B8` 跨卷漂移：全系统（Lean 封顶石 B、Ch 3 组合子编译器、Ch 5 `wen-sitop.wasm` 与 Ch 6 活界面）统一使用下述 **10 核心寄存器 + 2 解析瞬时缓冲**（瞬时缓冲须在 `SeedFlowIR` 进入 Tier 1/2 前全部核销，不引入第 17 语义原子）：

```text
ContextState (10 Canonical Core Registers + 2 Transient Parser Buffers):
  1. carriers       : Map<CarrierId, CarrierEntry(groupAction?, cardBound?, free: Bool)>
  2. morphisms      : Map<MorphId, MorphEntry(dom, cod, equivariant?, composedOf?)>
  3. horizon_stack  : Stack<HorizonFrame(id, inner, outer, projMorph, refinesParent?, isS2, closed)>
  4. atlases        : Map<AtlasId, AtlasEntry(patches, claims, vals, covers, admissible, status)>
  5. focus_stack    : { telescope: List<CarrierId>, top?, subj?, named: Map<Stem, Ref>, slots: Stack<Slot> }
  6. fiber_ledger   : { judgments: List<FiberJudgment(emptyV|dingV|falseV|queV|lueV|retiredV)>,
                        debts: List<DebtSlot(QueV | HorizonShift | UnmappedYet | AmbiguousParse | UnmappedRun)> }
  7. causal_ledger  : { clock: Nat, channels, causal_scope, history: List<CausalEdge>,
                        active_witnesses, retired_chain: List<StepRetired> }
  8. scale_ledger   : { scale_kind: Nat|Rat|Real, zero, add, le, vessels: Map<CarrierId, (储,耗,补)> }
  9. mode_effect    : { base: li(n)|yan|yuan|du, offers: List<OfferId>, reading_log_u: List<UId> }
 10. def_env        : DAG<Glyph -> StructDef(S1, rank, sig, body, deps) | CalibratedDef(S2, scope, lueGuard, sha256)>
  -- Transient Surface-Parser Buffers (must discharge before SeedFlowIR enters Tier 1/2): --
 11. fork_stack     : Stack<ConditionSnapshot(has_seen_ze: Bool, ante, parent_snapshot)>
 12. ambiguity_bag  : MetaForkSet<Branch <= 4; >4 => fail-closed AMBIGUITY_OVERFLOW>
```

### 2.2 携操作数类型化 `SeedExpr` 与可执行 `evalSeed`（修 `B2/B6`）`[设计契约]`

废除 `01` §3.1 无参哑元 `SeedOp`（其曾漏掉 `define.body`、`quote.expr`、`glue` 之 `×/π₁/π₂/∧` 及公式栈）。改为**三分层类型化表达式树**（纯 `Init` `0`-ax，无隐藏第 17 原语）：

```lean
-- WenLi/SeedMachine.lean 核心表达式树（0-ax Init，全携操作数，直接可执行）
inductive ScaleOp | zero | add | unitOne       -- 仅值级算子（le 归 FormulaExpr.scaleLe）；unitOne 仅 scale_kind = .nat 合法

inductive TermExpr where
  | var       (idx : Nat)                                  -- 糖：严格展开为 π₂ ∘ π₁^idx
  | morphApp  (m : MorphId) (arg : TermExpr)               -- 化：态射施用/复合
  | pair      (t₁ t₂ : TermExpr)                           -- 合：⟨t₁, t₂⟩
  | fst       (t : TermExpr) | snd (t : TermExpr)          -- 合：π₁, π₂
  | scaleTerm (op : ScaleOp) (args : List TermExpr)        -- 量：零/益/一
  | chanRead  (ch : ChannelId) (s : TermExpr)              -- 施.channel 通道读数
  | doStepT   (ch : ChannelId) (mech s : TermExpr)         -- 施.doStep 外科步进
  | abs       (argC : CarrierId) (body : TermExpr)         -- 者：Λ
  | app       (fn arg : TermExpr)                          -- 者：ev

inductive FormulaExpr where
  | eq        (c : CarrierId) (t₁ t₂ : TermExpr)           -- 同（含施通道读数等式，用于 止）
  | scaleLe   (t₁ t₂ : TermExpr)                           -- 量.不越
  | not       (φ : FormulaExpr)                            -- 非
  | and       (φ ψ : FormulaExpr)                          -- 合 (∧)
  | or        (φ ψ : FormulaExpr)                          -- SeedFlowIR 原生分支（0-ax Lean 归约至 量[Nat]）
  | pi        (dom : CarrierId) (guard body : FormulaExpr) -- 凡 (一阶载体量化 + 若…则…)
  | sigma     (dom : CarrierId) (body : FormulaExpr)       -- 有 (一阶载体量化)
  | stepRel   (c : CarrierId) (t₁ t₂ : TermExpr)           -- 动
  | fix       (pol : FixPol) (c : CarrierId) (stepF : FormulaExpr) (t : TermExpr) -- 迭 (.lfp/.gfp)
  | quote     (v n : Nat) (hLt : v < n) (inner : FormulaExpr) -- 称 (强制 v < n 携内式)

inductive SeedExpr where
  | declCarrier (e : CarrierEntry)                         -- 1. 群
  | declMorph   (m : MorphEntry)                           -- 2. 化
  | enterHorizon (h : HorizonFrame) (isShift : Bool)       -- 3. 境
  | joinHorizon (h₁ h₂ : HorizonId)                        -- 4. 合 (积视界 ⟨v₁, v₂⟩)
  | assertF     (φ : FormulaExpr)                          -- 5–8,11–13: 提交并裁决公式到 fiber_ledger
  | stepClock   (c : CarrierId) (r : FormulaExpr)          -- 9. 动：推步 t↦t+1 并级联退场 Footprint
  | doSurgical  (c : CarrierId) (ch : ChannelId) (mech : TermExpr) -- 10. 施：覆写 ch 并检 WriteIso
  | bindScale   (kind : ScaleKind) (c : CarrierId)         -- 12. 量
  | declareYuan (offerId : Nat) (φ : FormulaExpr)          -- 14. 愿 (ModeBase.yuan, lean_anchors=[])
  | defineSym   (sym : SymId) (isS2 : Bool) (body : SeedExpr) -- 16. 谓 (纯层携已展 body；表层 WenExpr 另含 ref/defWen)
  | seq         (e₁ e₂ : SeedExpr)                         -- 算子串行复合 (`而`/`∘`)
```

- **单步/大步求值器 `evalSeed : SeedExpr → ContextState → ContextState`：** 沿 `seq` 严格串行推进；`enterHorizon _ true`（移境）自动将所有旧 `scope` 的 `CalibratedDef` 置 `closed := false` 并压入 `DebtSlot.HorizonShift`（**0 伤 `S1`**）；`stepClock` 沿 `Post_R` 推步并将失效前提及 `Footprint` 下游改标 `retiredV`（**零假 `⊥`**）；`doSurgical` 切断入边并核 `ModularWriteIsolated`；`defineSym` 严查 `DefEnvWF`（`S1` 严格无环 `rank d < rank sym` 与纯 `S1` 卫生；`S2` 必绑活跃 `horizon_stack` 顶帧且锁入 `ModeBase.yan`）。

### 2.3 16 元逐原子定性纤维变化（$\Delta\text{缕}$）× 定量信息变化（$\Delta I$）总表 `[设计契约]`

| # | 种子 | 定性纤维变化 $\Delta\text{缕}$ | $\Delta I$ | 精确条件（对齐 DPI 与封顶石 C） |
| :-: | :---: | :--- | :---: | :--- |
| 1 | **`群`** | 建载体 $C$ 与轨道划分 | `= 0` | 设定状态空间容量 $\log\|C\|$，无损无增 |
| 2 | **`化`** | 前推 $f$：单射保纤、多对一并纤 $\ker f$ | `≤ 0` | `=0` 当且仅当 `属(f)`；`<0` 当且仅当 `¬属(f)`（`divergence_push_le`） |
| 3 | **`境`** | 切活性窗 $p$ 与局境 `subScope` | `<0/=0/>0` | 粗化 `≤0`；外部新通道精化（`RefinesView` 切开 `QueV`）`>0`；移境不可比并重开旧 `S2` |
| 4 | **`合`** | `joinView` 切细纤维；`∧` 缩可行集；积构复合载体 | `≥ 0` | 并入独立视界或约束单调增息（直至 `emptyV`）；纯积重组 `=0` |
| 5 | **`同`** | 切出等价纤维 `x=y` / `ViewAgree` | `=0 / ≥0` | 查询 `=0`；条件化缩纤 `≥0` |
| 6 | **`非`** | 保持纤维划分不变，极性双射对合 | `= 0` | 零擦除（`QueV` 仍 `QueV`，`KL` 不变） |
| 7/8 | **`凡`/`有`** | 伴随夹逼 $\Pi_v$/$\Sigma_v$ 压整束纤维为单值/单见证 | `≤ 0` | 擦除纤维内细部计数与分布（非单点纤 `<0`） |
| 9 | **`动`** | 沿 $R$ 推步 $W_{t+1}=\mathrm{Post}_R(W_t)$，旧证可 `退` | `≤ 0` | 封闭自主动力学严守 DPI（双射 `=0`，耗散 `<0`） |
| 10 | **`施`** | 断入边覆写 `do(ch←m')`，验旁道写隔离 | 被动 `<0`<br>辨识 `>0` | 破共因混淆（`ConfoundedRoosterModel`），主动通道拉高 KL 信号率 $\mu>0$ |
| 11 | **`迭`** | `.lfp`/`.gfp` 压无穷轨谱为可达/存续核 | `≤ 0` | `Gfp` 仅留 1-bit 存续边界（严守 DPI） |
| 12 | **`量`** | 映多维态入有序加性标尺 `(零,益,不越)` | `≤ 0` | 多态塌缩同标量则并纤 `<0`（交叉语境遭阻）；单射测量 `=0` |
| 13 | **`称`** | 升格引用 `v < n` 与无损解引 | `= 0` | `InternalName.roundtrip` 严保无损 |
| 14 | **`愿`** | 在正交 `Val` 纤维选定非空朝向 | 描 `=0`<br>价 `>0` | 对 `Dyn` 零扰动（`独 ⊭`）；在 `Val` 轴显式立向 |
| 15 | **`者`** | CwF 抽象/施用 $(\Lambda, \mathrm{ev})$ | `= 0` | `fibrational_beta`/`eta` 零信息损益 |
| 16 | **`谓`** | 写 `def_env`（`S1 StructDef` / `S2 CalibratedDef`） | `S1:=0`<br>`S2:>0(局)` | `S1` 保守全展 `X≡unfold(X)`；`S2` 仅在局境增经验信息，对 `S1` 零渗透 |

---

## 第三章 · 无括号古典文言组合子演算与修净版《理经 · 自举母谱》

### 3.1 词法边界、补全功能字表与修正后无括号优先格（修 `B5/B9`）`[设计契约]`

复用 `daoli-wasm/wen-compiler/lexer.wen` 的 UTF-8 切分与精确数词，**彻底废除** `{}`、`()`、`[]`、`:=`、`>=`（仅留古典标点 `。；，、：` 与引名符 `「…」`）。

1. **表层词类四分法（含 `B5` 补全登记）：**
   - **`S₀` 16 本元 + `量` 底层符**：`群、化、境、合 | 同、非、凡、有 | 动、施、迭、量 | 称、愿、者、谓`，以及 `量` 显式零碰撞接口 **`零`（`量.0`）、`益`（`量.+`）、`不越`（`量.≤`）、`一`（`离散量.1`）**；
   - **组合与逻辑虚词（全量显式脱糖）**：`所、之、其、此、于、移境、若、则、不然则/否则、既、乃、而、且、或、以、故、不、无`（**`无 X ≡ 非(有 X)`**）、`当且仅当`（**`合(P→Q, Q→P)`**）、`然/不然`（**谓词成真/不成真表层哨兵 `A(x) / 非(A(x))`**）、`也、矣、乎、为、盖然、越、复缺、读`；
   - **天干句内句柄**：`甲、乙、丙、丁、戊`（作用域止于 `。`，取代 `(x y : S)`）；
   - **开放现实符号与未映洞位**：论元位开放词自动入 `carriers` 为自由载体 `Carrier(free=True)`；**枢轴动词位**连续未登记词串或规则 2 保护字 **`如`**（仅已显式登记不可拆词条如 `表里如一` 例外）一律生成 **`?op_X (UNMAPPED_YET)`** 或 **`UNMAPPED_RUN`**，强制 fail-closed 为 **`缺`**。

2. **修正后全局优先级与闭合格（修 `B9` `所不V` 倒置！自松至紧）：**
$$\underbrace{\text{。}}_{\text{全核销}} < \underbrace{\text{；}}_{\text{唯一外闭叉}} < \underbrace{\text{，若}_{\text{已见则}}\text{ / ，既 / ，故 / ，问 / ，愿}}_{\text{启新句}} < \underbrace{\text{，谓之 / 定义用为}}_{\text{定义切分}} < \underbrace{\text{若…则…}}_{\text{分叉蕴涵}} < \underbrace{\text{既…乃…}}_{\text{迁退}} < \underbrace{\text{而/且/或}}_{\text{并合}} < \underbrace{\text{外层非/不}}_{\text{句否定}} < \underbrace{\text{以/于/为…所…}}_{\text{介词与被动}} < \underbrace{\text{所 [紧不/非] V}}_{\text{目标翻转含紧否定}} < \underbrace{\text{…之…}}_{\text{投影/子域}} < \underbrace{\text{…者}}_{\text{槽打包}}$$

### 3.2 十二组合子与全部 6 项对抗修复规约（完整闭合 `B9`）`[设计契约]`

在 `02` §1.2 十二核心组合子（`者` 槽抽象、`所` 像位翻转、`之` 投影/限制、`此/其` 焦点回指、`于/移境` 窗栈、`若…则…` 分叉蕴涵、`既…乃…` 时序退场、`而` 三态分流、`也/矣/乎` 三态句终、`以/故/且/或/非·不`、`谓之/为/盖然…越…复缺` `S1/S2` 分轨）基础上，**强制写入 6 条硬修复铁律**：

1. **`所[不/非]V` 紧否定与 `之` 右支复合 NP + 槽位兼容校验（破压测句 1）：**
   - `所` 允许捕获带紧前缀否定的动核 `[不/非] V`（精确解析 `所不观`、`所不知`、`所不为`）；
   - `L 之 R` 右侧允许已归约 NP（`所…者`）；若 `R` 为二元关系（如 `观 : Observer × Observed`），必核 `L` 与 `R` 第一/二槽签名兼容——若 `L` 错配施事槽或双槽皆兼容（如 `所观者之观`），**严禁静默错绑**，立即压入 `MetaFork` 吐 **`缺 / 多解`**。
2. **`MetaFork` 超束宽 fail-closed 与多纤 `其`（破压测句 2）：**
   - `ambiguity_bag` 硬束宽 $B_{\max}=4$；凡并行乘积超 4（如双 `其` 于三实体生 $3\times 3=9$ 支），**严禁截断折叠**，立即 fail-closed 返回 **`缺 (AMBIGUITY_OVERFLOW, estimated_branches=k)`** 并提示改用天干 `甲/乙/丙`；
   - **`其`** 纳入零词禁多纤维表：后接情态/反诘框架（`其可…乎 / 其必…乎 / 其…邪`）且无领属对象时，吐出 `MetaFork ⟨代词其 ∥ 语气副词其⟩`（无兼容实体时确定归语气副词）。
3. **嵌套 `若…若…则…`（`has_seen_ze` 旗标）与无分号逗号/`，故` 诚实分叉（破压测句 3）：**
   - `，若` **仅当 `fork_stack.top.has_seen_ze == true` 时**闭合外层 `若…则…`；若外层尚未见 `则`，则合法压入嵌套前件 `A → (B → C)`；
   - 无 `；` 闭叉的 `若 A，则 B，C` 与 `若 A，则 B，故 C`，若 `C` 未被 `A` 内局部回指唯一捕获，一律诚实吐 **`MetaFork`**（以 `；` 为唯一无歧义外层闭叉符）。
4. **多纤 `为` 铁律分流与清晰系词 `乃`（破压测句 4）：**
   - **`为 A 所 V`** → 唯一识别为被动翻转 `App(V, A, subj)`；
   - **`以 A 为 B`** → 唯一识别为构作/赋角，**绝不写 `def_env`**；
   - 仅当 ① 显式 `……者，谓之 X。` / `名 A B 为 X。`，或 ② 独立短句 `A B 为 X。`（左支恰由 1 已知算子 + 自由参唯一归约、右支 `X` 为未登记单字、不前接 `以`、不后接 `所`、左支非已实例实体赋值如 `底线`/`崖松`）时，才写 `S1 StructDef`；已实例赋值推荐用系词 **`乃`**（如 `底线乃五`、`崖松乃生命`），遇真歧义吐 `MetaFork ⟨定义 ∥ 判断⟩`；
   - **三态 `乃` 确定性路由**：① 存在敞开 `既` 演进步 → 触发 `既…乃…` 时序退场并于步 `t+1` 落定后续或 `断` 断言（如 `P20/P21`）；② 无敞开 `既` 且紧接 `断`（`乃断…`）→ 触发推论断言提交（如 `P06/07/09/11/14`）；③ 无敞开 `既` 且形如 `X 乃 Y` → 静态系词/属性赋值（如 `P01/03/17/27/28`）；④ 其余真歧义压入 `MetaFork` 吐 **`缺 / 多解`**。
5. **连续开放汉字边界协议与无 `乃` 独立 `既`（破压测句 5）：**
   - L1 受控文言要求相邻开放词以算子/虚词隔开（如 `舟行于水`）；连续未登记字串（$\ge 2$ 字）作单一不透明开放载体名（如 `崖松`），**绝不臆拆动宾**；若该串居于枢轴动词位，立即 fail-closed 报 **`缺 (UNMAPPED_RUN)`**；
   - 允许无 `乃` 之独立 **`既 P；`** 仅向 `causal_ledger.active_witnesses[t]` 登记已立前件而不报错。
6. **选择问 `P 乎，Q 乎？`、规则 2 `如` 锁定与双 `S2` 零括号句式：**
   - 支持古典选择问 **`P 乎，Q 乎？`** 对双项分别只读裁决并并列输出；
   - 独立 `如` 永走 `?op_如 (UNMAPPED_YET)`，L1 `定`/`⊥` 金标严禁误用 `如故`/`如何`；
   - 同时支持 **`S2` 命名**（`于 H 境，P，盖然为 X；越 B，则复缺。`）与 **`S2` 守卫命题**（`于 H 境，P 盖然成立；越 B，则复缺。`）。

| 毒题压测（`04` §3） | 修复前崩溃点 | 修复后精确确定性输出 |
| :--- | :--- | :--- |
| 1. `观者之所不观者，非所观者之观也。` | `不<所` 倒置崩溃 + 受事错绑施事 | `所不观` 合法归约；`所观者之观` 检槽冲突吐 **`MetaFork` / `缺·多解`** |
| 2. `甲观乙，乙化丙，其不守则其竭；其可恒乎？` | $9>4$ 静默截断 + 语气 `其` 误绑代词 | 前句 fail-closed **`缺 (AMBIGUITY_OVERFLOW, 9)`**；尾句识别语气 `其` |
| 3. `若境粗而表同，若里异，则必盲，不可定，故当探之。` | `，若` 提前误闭 + 逗号/`，故` 静默瞎猜 | `has_seen_ze=false` 正确右嵌套；逗号/`，故` 无 `；` 诚实吐 **`MetaFork`** |
| 4. `以木为舟，舟为水所载；无补耗储为竭，水覆舟为患。` | 裸 `为` 污染 `def_env` + 缺 `为…所…` | `以木为舟` 构作、`为水所载` 被动、`无` 脱糖、`为患` 判 `MetaFork ⟨定义∥判断⟩` |
| 5. `舟行水上，既刻舟以记剑所坠处；舟移而剑如故，问当求之于舟乎，当求之于水乎？` | 4 字连墙 + 孤 `既` + `如故` + 双 `乎` | `舟行水上` 报 `UNMAPPED_RUN`；孤 `既` 合法登记；`如故` 报 `?op_如`；双 `乎` 并判、双 `当` 报 `AMBIGUITY_OVERFLOW` |

### 3.3 修净版《理经 · 自举母谱》纯古文全文（零自环 · 零前向撞车 · 零假自举）`[自举核验]`

```text
【卷首 · 种子章（Layer 0 · S₀ 十六本元，不待他定）】
本元十六，四律各四：一曰群、化、境、合；二曰同、非、凡、有；三曰动、施、迭、量；四曰称、愿、者、谓。
量具零、益、不越三元，离散量复具一与良基。外设读栏以隔未核之辞，远接噪桥以度随机之熵；二者不混于本元。

【第一章 · 纤维与观盲（Layer 1）】
非同为异。非凡实自同者，谓之悖。
于一化，凡甲乙二实所化同映一表者，谓之同缕；一表所统里实之群，谓之缕。
于一表，其缕无实者，谓之空。于一表，其缕有实且凡在其缕者皆然，谓之定；皆不然，谓之妄。
于一表，其缕既有然者复有不然者，谓之缺。于一化与一动，有同缕二实经动后异缕者，谓之动裂。
于一化，凡同缕之实，若甲然则乙亦然者，谓之略。
有二境，若给定他化，凡实先经前境复经他化皆同于后境所映者，谓之前境析于后境，简称析。
于一化，自表辨一实而有表缺者，谓之盲，亦称静裂。

【第二章 · 商象、第一同构与逆律（Layer 2）】
凡化，凡表皆有里实所映者，谓之满。
于一化与他化，凡实先经前化复经后化仍同本实者，谓后化为前化之左逆；反经亦同本表者，谓之全逆，简称逆。
凡化，同缕必同实者，谓之属。
于一化与一满化，凡甲乙同缕于后者当且仅当同缕于前者，谓后者为前者之归。
凡化，配他化为其全逆者，谓之契；兼保两群之动而无差者，谓之动契。
静之略谓之静象；凡同缕经动仍同缕者谓之动象；分道而凡施皆保同缕且具写隔离者谓之施象；三者通称象。
律：非属求逆，必悖也。
证曰：设一化有左逆。凡甲乙二实，若同缕，则其所化同；复经左逆，化不破同，故再经所得仍同；依左逆之义，前得本甲、后得本乙，故甲同于乙，是此化必属也。今非属而求左逆，既属且非属，必悖也。

【第三章 · 图册合阻、动退、施止与耗竭（Layer 3）】
以合联片、项、值三群并立覆、容二关者，谓之图册。
于图册，一片共覆始末二项且配一值化，凡该片所容之化皆使末项之值同于始项所化者，谓之步传。
于图册与一化，凡片所覆凡项皆为该化所容者，谓之贯；无贯者，谓之阻。
于图册闭环，沿环迭步传一周，凡初值所达终值皆异于本值者，谓之戾。
律：凡戾必阻也。
证曰：设戾且贯，则有全局一化于凡片皆容；沿环逐传，每步皆同于全局化之值，绕环一周终值必同于初值，与戾之终异初值相悖。故凡戾必阻也。

于一域与一动，自初实经迭动所及之凡态皆然于此域者，谓之守。
既证一实于前态，经动至后态而不复然者，前证卸去而不作静悖，凡依前证者亦随之卸，谓之退。
于一道，有静机，施换此道之机以静，使该道于施步前后之读数常同不移且具写隔离者，谓之止。

于量之上，乙不越甲且甲异于乙者，谓之甲逾乙；反称乙小于甲。
一实之群，具储、耗、补三量之化，凡经一动，后储益耗皆不越前储益补者，谓之器。
于一动，初态落于迭之最大可续核者，谓之可续。
于离散量之器，若凡步补皆同于零且耗皆逾零，则其初态非可续，储必于有限步内归尽，谓之竭；于有理量之器，须复具逾零之定耗使凡步定耗不越其耗，亦必竭也。
于器之一态与底线，若有逾零之量，底线益此量不越当前之储者，谓之有余，简称余，亦称留白。
律：无补有定耗之器，必竭也。
证曰：设凡步补同于零，且一或定耗皆不越其耗。每经一动，后储益耗不越前储，故后储严格递减至少一定步。依离散量良基或阿基米德界，有限初储不能无穷递减，故无最大可续核，必竭也。

【第四章 · 验恒、提格与两不推硬界（Layer 4）】
称与愿本居种子核格轴，兹立其界律与两不推之证。
于一轨化，于量之任意步皆然于一域者，谓之恒。
取定界之量，立前境唯观小于定界之诸步，二轨于小于定界之步步步皆同者同缕于前境；以此窗校轨者，谓之验。
律：同格自称，必悖也。证曰：违称之下格小于上格，设同格全映与全移，对角之实既同又异，必悖也。
律：律不推愿也。证曰：于动域合愿域立去愿之境，纯律成略而愿标有缺，若纯律推标则违标之态亦须合标，必悖也。
律：验不证恒也。证曰：任取定界前境，甲乙二轨前同而界外乙破安，前境盲于恒安；若凭前境立兼完兼健之恒凭，则乙亦必恒安，必悖也。

【第五章 · 文明、生命、和同与敞镜（Layer 5）】
止戈为武。律：凡施武于戈道者，戈道必止也。证曰：展武为止戈，展止为施静机使戈道读数常同不移，故施武则戈道必止也。
具开放之器，于底线之上迭守其储，且有步补逾零以养耗者，谓之生命；生命之义不涉固着。
有多缕之异，而强以单一粗化压并致缺、且无余留白者，谓之齐同；与和对举则省称同。
于内境自守不移，而于所依里器盲其可续且实非可续者，谓之锁。
多声各具异缕而不齐同；合耦诸器使总耗不越总补，于底线之上迭守共储；且有逾零之共余以容新声，凡声之耗逾此共余者则施止其耦以护共界者，谓之和。
凡接于观者与境间之化：于缺者必非妄断为定；于他者之愿道具施之写隔离；不以称上格缩缺为齐同；有共余而临增耗逾此余者则施止其增幅道者，谓之镜。
```

> **反假自举明界注：** `镜` 的界面显缺渲染与人机提示归入第六章工程契约，绝不伪装为 `S₀` 展开项；择 `和` 与采 `镜` 属 **`愿 [S3]`**，不混入 `S1` 动力学体制。

### 3.4 全谱精确 `operator_order` 拓扑秩与全展开核验表（Layers 1–5）`[自举核验]`

全表逐项严格满足 **`rank(X) = 1 + max({0} ∪ {rank(d) | d ∈ deps(X)})`**，最大深度 5，零自环、零前向依赖、零二阶量词偷渡：

| 层 | `rank` | 词条 / 定理 | 精确直接依赖（含层位） | 关键一阶 / 模式全展落点（修净 `B1–B5`） |
| :-: | :-: | :--- | :--- | :--- |
| **L1** | `1` | **`异` · `悖` · `缕` · `析`** | 均仅依 `S₀(0)`（`S1`） | `异:=非(同)`；`悖:=非(凡x.同(x,x))`；`缕:=同(p(x),p(y))`；`析[g]:=凡e.同(g(v₁(e)),v₀(e))` |
| **L1** | `2` | **`空` · `定` · `妄` · `缺` · `略` · `动裂`** | `{缕(1), [异(1)], S₀(0)}`（`S1`） | `缺A (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/p,b`)` 专指静态 `QueV`；`动裂(p,R)` 专指 `¬DynamicXiang`（严拆 `B4`） |
| **L1** | `3` | **`盲` (`静裂`)** | `{缺(2), 有(0), 者(0)}`（`S1`） | `有 b. 缺A (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/p,b`)`（零 `欲` 污染） |
| **L2** | `1` | **`满` · `逆`** | `S₀(0)`（`S1`） | `满(f)`；`左逆(f,g) / 全逆(f,g)` |
| **L2** | `2` | **`属` · `归` · `契`** | `{缕(1)/满(1)/逆(1), S₀(0)}`（`S1`） | `属` 单射；`归` 无 `Quot.sound` 余像；`契[g]` 显式模式逆 |
| **L2** | `3` | **`象` · 律`非属求逆必悖`** | `{略(2)/属(2), 缕(1)/逆(1)/悖(1), S₀(0)}`（`S1`） | `静象/动象/施象(外科动象)`（含 `施.WriteIso`） |
| **L3** | `1` | **`图册` · `守` · `退` · `止` · `器` · `可续`** | `S₀(0)`（`S1`；`退` 账本不入静态 `DCERT`） | `图册:=(片,项,值,覆,容)`；`止(i):=有m.凡s.同(施.channel i(doStep i m s), 施.channel i s)`（零 `动_a`）；`可续:=迭.gfp(可续步)` |
| **L3** | `2` | **`步传` · `贯` · `逾/小`** | `{图册(1)/异(1), S₀(0)}`（`S1`） | `步传p,step (`refs/salvage/20261210-pre-v1-0415:drafts/2026-12-10-wen-bootstrapping-seed-design/src,dst`):=合(覆(p,src), 合(覆(p,dst), 凡g. 若 容(p,g) 则 同(g(dst), step(g(src)))))`（直对 `GluingBundle.TransportStep`）；`贯[g]`；**`逾(a,b):=合(量.不越(b,a), 异(a,b))`**（零自环！） |
| **L3** | `3` | **`阻` · `戾` · `竭` · `余`** | `{贯(2)/步传(2)/逾(2), 图册(1)/器(1)/可续(1), S₀(0)}`（`S1`） | `戾` 由 `步传` 沿闭环 `迭.lfp` 复合值化无不动点展开（零黑箱）；`竭:=无补∧定耗 → 非(可续(s₀))`（一阶+良基/定耗 `δ`）；`余:=有r.合(逾(r,零), 不越(益(底,r), 储))`（零减法） |
| **L3** | `4` | **律`凡戾必阻`** | `{戾(3), 阻(3), 贯(2), 悖(1)}`（`S1`） | 全局截面生环不动点，与 `戾` 合成 `悖` |
| **L4** | `0–4` | **`称(0)` · `愿(0)` · `恒(1)` · `验(3)`**；律 **`同格自称(2)` · `律不推愿(3)` · `验不证恒(4)`** | `恒`: `S₀(0)`；`验`: `{逾(2), S₀(0)}`（落地染 `S2`）；三律逐阶依赖 `称/愿/验/盲` | `恒[轨]` 以 `化_求值:群_轨×量→S` 严守一阶量化；`愿` 标 `S3 [lean_anchors=[]]` |
| **L5** | `2` | **`武` (`止戈为武`)** | `{止(1), FreeSym(戈)}`（`S1`） | `武 := 止(戈)`，全卷与 UX 统一 `rank = 2`（零 `底座`/`纵`） |
| **L5** | `3` | **`生命`** | `{器(1), 守(1), 逾(2), S₀(0)}`（`S1`） | 开放自守耗散 `器`，定义**不含 `固着`**（锚定中立，支撑 `P28`） |
| **L5** | `4` | **`齐同` · `锁`** | `齐同:{余(3),缺(2),缕(1),异(1)}`; `锁:{盲(3),可续(1),守(1),器(1)}` | `锁:=合(守(R,Q_内,s₀), 合(盲(p_内, 可续), 非(可续(s₀))))`（全状态谓词良类型） |
| **L5** | `5` | **`和` · `镜`** | `和:{齐同(4),余(3),逾(2),器(1),守(1),止(1)}`; `镜:{齐同(4),余(3),缺(2),定(2),逾(2),止(1),愿(0),称(0)}` | **`和`**（`S1` 体制；择之属 `愿[S3]`）：`不越(益(耗₁,耗₂), 益(补₁,补₂))` + `守(R, 者(s).不越(底,共储(s)), s₀)` + 外提 `有 r` 统摄 ③∧④；**`镜`**：`S1` 四结构支全落 `S₀`（含 `愿(0)`），显缺 UI 归工程契约 |

---

## 第四章 · 三块 Lean 4 封顶石与非空洞五大元定理蓝图

### 4.1 仓库减法集成坐标（零重造既有锚点）`[设计契约]`

| 封顶石 | 模块路径（并入既有包） | 公理预算 | 直接复用锚点 |
| :---: | :--- | :---: | :--- |
| **A** | `lean/wen-li/WenLi/GroupFactorization.lean` | `[]` (`0`-ax `Init`) | `WenLi.{Laws, OperatorFiber}`, `ScaleRenormalization.SurgicalIntervention` |
| **B** | `lean/wen-li/WenLi/SeedMachine.lean` | `[]` (`0`-ax `Init`) | `Becoming.Kernel.{Modal, DissipativeOpen, Diagonal}`, `WenLi.{Laws, Naming, GluingBundle, OperatorFiber, Sealing, GroupFactorization}`, `SurgicalIntervention` |
| **C** | `lean/cross-scale-unification/CrossScaleUnification/SeedInfoBridge.lean` | Mathlib 3 公理 (`Ext-Q`) | `WenLi.SeedMachine`, `CrossScaleUnification.{SplitDivergence, EpsilonQuotient}`, `OperationalSpace.Base`, `ProbabilityCore.RelativeEntropyDPI` |

### 4.2 封顶石 A：`WenLi/GroupFactorization.lean`（补全 `onGroup` 群核商定理，修 `B6`）`[设计蓝图]`

采用**零 `Quot.sound` Setoid + 可计算截面升级**策略（全程 `#print axioms = []`），同时给出**群同态核商分解**与 **$G$-集等变三步分解（`归 ∘ 契 ∘ 属`）**：

```lean
namespace WenLi.GroupFactorization
-- GroupStruct, GroupAction, EquivariantHom (onGroup : G₁ → G₂, onState : X₁ → X₂) 同 01 §4.2
def KerGroup {G₁ G₂} {g₁ : GroupStruct G₁} {g₂ : GroupStruct G₂} (φ : G₁ → G₂) (x : G₁) : Prop :=
  φ x = g₂.one

def KerGroupEq {G₁ G₂} (φ : G₁ → G₂) (a b : G₁) : Prop := φ a = φ b

/-- [补齐 B6] 0-公理群同态核正规性与 Setoid 群第一同构定理：`G₁ / ker(onGroup) ≃_Setoid im(onGroup)` -/
theorem onGroup_kernel_factorization
    {G₁ G₂ X₁ X₂} {grp₁ : GroupStruct G₁} {grp₂ : GroupStruct G₂}
    {act₁ : GroupAction G₁ X₁ grp₁} {act₂ : GroupAction G₂ X₂ grp₂}
    (f : EquivariantHom act₁ act₂) :
    -- (1) ker(onGroup) 含幺、对逆/乘/共轭封闭 (正规子群)；
    (KerGroup f.onGroup grp₁.one ∧
      ∀ a b, KerGroup f.onGroup a → KerGroup f.onGroup (grp₁.mul (grp₁.mul b a) (grp₁.inv b))) ∧
    -- (2) 左陪集等价即核等价：onGroup a = onGroup b ↔ b⁻¹·a ∈ ker(onGroup)；
    (∀ a b, KerGroupEq f.onGroup a b ↔ KerGroup f.onGroup (grp₁.mul (grp₁.inv b) a)) ∧
    -- (3) 商余像 (G₁, KerGroupEq) 与像子群 {h : G₂ // ∃ g, f.onGroup g = h} 成 0-ax Setoid 群同构，
    --     且 ImageSub(f.onState) 对 im(f.onGroup) 群作用封闭（诚实注明非对全 G₂ 封闭）。
    (∀ h : {y : G₂ // ∃ g, f.onGroup g = y}, ∃ g : G₁, f.onGroup g = h.val) ∧
    (∀ g x, ∃ x', f.onState x' = act₂.act (f.onGroup g) (f.onState x))

/-- G-集第一同构三步分解 `归 ∘ 契 ∘ 属`（rfl 严格复合；具右逆截面时升级为双向 `DataIso`） -/
theorem first_isomorphism_factorization ...  -- 同 01 §4.2 + 连接 `non_injective_no_left_inverse`
theorem cross_group_analogy_transport_or_tear ... -- `StaticXiang` 迁通 ↔ 无 `QueV` 核撕裂对
```

### 4.3 封顶石 B & C：非空洞五大元定理签名与实证路线（修 `B6`）`[设计蓝图]`

彻底重写 `01` §4.5 中存在空洞前提的 M2a 与 M4，使全部五条元定理真正对 **`evalSeed`** 与 **`ContextState`** 施结构归纳：

```lean
-- 【M1 · 状态机良构不变式】(0-ax, WenLi.SeedMachine)
theorem meta1_evalSeed_preserves_wf (e : SeedExpr) (C : ContextState)
    (hWF : ContextStateWF C) (hAdm : SeedExprAdmissible e C) :
    ContextStateWF (evalSeed e C)

-- 【M2a · 非空洞定性 DPI】(0-ax, 对 evalSeed 结构归纳证明精化偏序，绝不外部假定 RefinesView!)
theorem meta2a_evalSeed_internal_dpi
    {Inner Outer₀ : Type u} (e : SeedExpr) (C : ContextState)
    (hWF : ContextStateWF C) (hInt : IsInternalNonRefining e)
    (I₀ : ContextInterp Inner Outer₀ C) (I₁ : ContextInterp Inner _ (evalSeed e C))
    (hCompat : InterpCompat e C I₀ I₁) :
    -- (1) 由对 `e` 归纳真证：内部非精化执行必使新活性窗粗于或等于旧活性窗！
    RefinesView I₀.activeView I₁.activeView ∧
    -- (2) 推论：绝不消解既有 `QueV`，亦绝不凭空造出健全完备证书
    (∀ (A : Inner → Prop) b₁, QueV I₁.activeView A b₁ →
      ∀ cert, ¬ ((∀ x, pullback I₁.activeView cert x → A x) ∧ (∀ x, A x → pullback I₁.activeView cert x)))

-- 【M2b · Mathlib 定量桥】(封顶石 C, CrossScaleUnification.SeedInfoBridge)
-- 复接 `fiberSplit_iff_exists_kl_witness` (`QueV ↔ ∃ μ, KL_coarse=0 ∧ KL_prop>0`),
-- `baseDist_dpi` / `divergence_push_le`, 与 `EpsilonQuotient` (`噪`: ε=0 退回 DynamicXiang, T步偏离≤T·ε, η*=e^μ-1)

-- 【M3 · 四向之「理」(P1–P4) 健全性与互斥性】(0-ax, WenLi.SeedMachine)
theorem meta3_four_pillar_soundness (C : ContextState) (I : ContextInterp C) :
    (ContextVerdictTop C I → WenLi.IsSystemReasonable I.toReasonSpec) ∧
    (ContextVerdictBot C I → WenLi.IsSystemUnreasonable I.toReasonSpec) ∧
    ¬ (ContextVerdictTop C I ∧ ContextVerdictBot C I)

-- 【M4 · 非空洞状态机内生双不推与零词禁置换不变性】(0-ax, 直接约束 evalSeed!)
theorem meta4_evalSeed_firewalls_and_relabel
    (e : SeedExpr) (C : ContextState) (hWF : ContextStateWF C) :
    -- (1) 验 ⊭：若 C 处 `.yan` 或 e 进入 S2 前缀窗，执行后对任意 n 均不返 `.li n`，无法签发永恒证书
    (OnlyPrefixS2 e → C.mode_effect.base = .yan →
      (∀ n, (evalSeed e C).mode_effect.base ≠ .li n) ∧ PrefixSplitBlocksEternal C e) ∧
    -- (2) 独 ⊭：初态非 `.yuan` 且不含 `declareYuan` 的 `e` 绝不入 `.yuan`，语义对 `Val` 满足 `ParamIndep`
    (NoStanceOp e → C.mode_effect.base ≠ .yuan →
      (evalSeed e C).mode_effect.base ≠ .yuan ∧ EvalParamIndepOnVal e C) ∧
    -- (3) 零词禁：任意表面标签双射 `bij` 与 `evalSeed` 严格交换，五态与双墙绝对不变
    (∀ bij, evalSeed (relabelExpr bij e) (relabelState bij C) = relabelState bij (evalSeed e C))

-- 【M5 · 自举良基终止全展 (X ≡ unfold X) 与 S2 防泄漏】(0-ax, 字典序 Prod.Lex Nat.lt Nat.lt 归纳)
theorem meta5_bootstrapping_conservativity (env : DefEnv) (hWF : DefEnvWF env) (e : WenExpr) (C : ContextState) :
    (IsCleanS1Expr env e → ∃ s : SeedExpr, unfoldS1 env e = .ok s ∧ evalWen env e C = evalSeed s C) ∧
    (DependsOnCalibratedS2 env e → ∃ sym scope, unfoldS1 env e = .s2Guarded sym scope) ∧
    (∀ n t, WenLi.Seal (WenLi.Embed_n n t) = t)
```

---

## 第五章 · 单一 SSOT 三层诚实引擎、跨群类比（`归∘契∘属`）与双轨 28 篇盲测金标

### 5.1 单一 SSOT 引擎架构与四阶段确定性管线（修 `B10/B13`）`[设计契约]`

**反平行高塔铁律（修 `B13`）：** 彻底废除「WASM + Python 双份 1:1 完整求解器」方案！全仓仅维护 **一座权威求解器（SSOT）**：
- **唯一求解器：`daoli-wasm/wen-sitop.wasm`（Ops `0..9`）** —— 采用 `#![no_std]` Rust 核（或单轨 checked `.wen`）就地编译为升级版 `wen-sitop.wasm`，严守 **`0` 导入、`0` 浮点、`≤16 MiB` 堆内存、100% 确定性原子步数预算**（绝不依赖墙钟分支）；
- **Python 侧绝不重写求解逻辑**：① `daoli/semantic_compiler/wen_author.py` 缩减为 **`< 250` 行薄调用桥**（经 Node/WASM 运行时直调 `wen-sitop.wasm`）；② 配套 **`< 200` 行纯标准库独立 0-TCB 见证重放器**（`wen_witness_replay.py`，仅执行 `eval(premises, w*) == true ∧ eval(claim, w*) == false`、`Nat` 整性校验与 `RatWire` 交叉相乘 Farkas 核验，绝非第二套求解器！）。

**确定性四阶段管线（严守不对称铁律：Tier 1 搜得反例经 0-TCB 重放 = 严格证伪；预算内无反例 ≠ 成立！）：**

1. **记忆化 `HashConsedSeedDAG` 展开器**：节点硬顶 `MAX_DAG_NODES = 512`、最大深度 `32`；成环报 `⊥ (E_CIRCULAR_DISCHARGE)` 且对同文档独立句继续诊断不短路（但关闭 `SealGate`）；`S2 CalibratedDef` 严禁无守卫展入 `S1`（报 `S2_GUARD_STRIPPED` 或 `S2_GUARD_REQUIRED`）；超预算转 Tier 3 `OUT_OF_DECIDABLE_WINDOW: UNFOLD_BUDGET`。
2. **Stage A（$O(|G|)$，`< 1 ms`）正交硬墙与退场快检**：直接拦截 `独 ⊭`（`E-FW2-SMUGGLE`, `lean_anchors=[]`）、`验 ⊭`（`E-FW1-PREFIX-TO-ETERNAL`）、`U` 隔离（`E-WALL3-DU-ISOLATED`）、`称` 同格自指（`E-WALL4-STRATA`）、`退` 足迹收回（`StepRetired` vs `E-POST-RETIRE-CONTRADICTION`）、规则 2 `如`（`UNMAPPED_YET`）、`UNMAPPED_RUN` 与 `MetaFork`（`AMBIGUOUS_PARSE` / `AMBIGUITY_OVERFLOW`）。
3. **Tier 1 有限反例搜寻器（按算子元数分级防爆，修 `B10.1`）**：全局硬顶 `MAX_EVAL_STEPS = 20_000` 原子步：
   - **D1 静态单窗/单谓词**：**`n ≤ 6`**（Restricted Growth Strings 贝尔数 $B_6 = 203$ + 纤维计数约简 + 常量缩放格 $\{0,c/2,c,2c\}$）；
   - **D4 动态视图 + 单步转移 (`DynamicXiang`/`Gfp`)**：**`n ≤ 4`** + 轨道规范形剪枝（彻底堵死 $n=5$ 的 $B_5 \cdot 5^5 = 162{,}500$ 爆炸！）；
   - **D2 外科 `施`/双态射/群作用**：**`n ≤ 3`**（或显式小群表 $|G|\le 6$，$2\times 2$ 乘积 + 隐共因 $Z$ 结构方程 $\le 128$ 个）；
   - **D3 小图册/交叉偏序**：$P\le 4, |F|\le 3$ 弧相容 CSP + $2\times 2$ 交叉矩阵；
   - **健全性界**：Tier 1 仅在已证小模型定理的片段（如无等号一元一阶 $2^k$）可反推 `定`，其余片段预算内无反例一律交 Tier 2。
4. **Tier 2 可判定符号引擎（全面修净 `B10.2–B10.3`）**：
   - **模块 2.1（E-Graph 同余闭包与 `WindowDAG`）**：维护 `UF(同)`、`UF(ViewAgree[p])`、`属/满/契/归` 复合闭合，判定 `DynamicXiang`、单射消去（缺 `属` 吐 `MISSING_PREMISE`）与定性 DPI（`P2-DPI`）。
   - **模块 2.2（精确有理线性/耗散求解器，修 `i64` 溢出、`Nat` 整性与 Peano `DCERT` 虚报）**：
     - 全程采用 **`BigRat`（任意精度整数）或 `CheckedI64`**（任何算术溢出立即 fail-closed 退回 Tier 3 **`缺 (ARITH_OVERFLOW)`**，绝不允许静默 `i64` 回绕！）；
     - 覆至 `12` 变量 × `16` 约束（`MAX_SIMPLEX_PIVOTS = 512`），支持净亏 $T^*=\lfloor(R_0-F)/\delta\rfloor+1$ 证伪、盈余守核不变量、线性断缕双态合成与非负 Farkas 乘子 $\lambda\ge 0$（$\lambda^T A=0, \lambda^T b<0$）；
     - **`Nat` 整性硬核验**：当 `scale_kind == Nat`（`离散量`）时，过滤分数反例并由 0-TCB 重放器强制核验整数可行性；
     - **诚实证书路线**：Farkas 乘子先经 `<200` 行 0-TCB `RatWire` 交叉相乘重放（$O(m\cdot n)$）并导出 `0`-ax Lean 4 **二进制 `Pos`** 算术证明；仅当小整数或二进制 `Pos` μCIC 库就位后才接入冻结 `daoli_kernel_wasm.wasm` 的 `DCERT\x01`（绝不拿一元 Peano `Nat` 撑爆微核）。
   - **模块 2.3（双引擎图册粘合，修非群图册漏检 `B10.2`）**：
     - **2.3a 群值上循环生成树和乐**：$O(|V|+|E|)$，覆盖任意 $N\le 16$ 片主 $G$-丛（含 `MobiusTriCycle` 与 $N=12$ 五度音差）；
     - **2.3b 一般关系图册有界 CSP / CDCL**：覆盖非双射关系型 `admissible` 图册（直通 `WenLi/GluingBundle.lean` 之 **`speckerAtlas` 与 `squareAtlas`**！），硬限 $|V|\le 12, |\mathrm{Val}|\le 3$ 与确定性步预算，超限诚实退回 Tier 3 `缺`。
   - **模块 2.4（`S2 LueGuard` 与移境求解器）**：原境守卫未破报 `略 (S2)`；`移境` 触发 `invalidated_by` 立即重开 `缺 (HORIZON_SHIFT_REOPENED)`，0 伤 `S1`。
5. **Tier 3 诚实边界收口**：返回 `缺 (QueV, sealable_to_dcert = false)` + 精确机器子码 `BoundarySubcode`（`MISSING_PREMISE | HORIZON_SHIFT_REOPENED | AMBIGUOUS_PARSE | AMBIGUITY_OVERFLOW | UNMAPPED_YET | UNMAPPED_RUN | ARITH_OVERFLOW | OUT_OF_DECIDABLE_WINDOW`），提供两条升级路径：① `S1` 生成带 `?inv/?lemma` 洞的 Lean 4 / 双微核升级骨架；② 连续/概率测度标走 `spec/guitu_registry.json`（封顶石 C `Ext-Q`）。

### 5.2 跨群类比流水线 `归 ∘ 契 ∘ 属`（角色保型一般映射搜索，修 `B10.4`）`[设计契约]`

1. **非空性门槛**：先核甲群 $A$、乙群 $B$ 均具正见证 $\sigma_A, \sigma_B$（堵死 `⊥ ≅ ⊥` 返 `VACUOUS_CONFLICT`）；
2. **角色保型一般映射发现（取代只能搜双射的 `≤6!`）**：当用户未手写 $\phi : A \to B$ 时，在 $|A|, |B| \le 6$ 内按 `(sort, causal_role)` 分桶枚举一般函数 $A \to B$（分桶后候选常 `< 500`），**同时发现多对一商 `归`（$|A|>|B|$）、双射 `契`（$|A|=|B|$）与真子集嵌入 `属`（$|A|<|B|$，如 `P27`）**；
3. **三步审计输出 `AnalogyTransportReport`**：① `归`-安全（检查甲群律在 $\ker\phi$ 纤维上常值，否则报 `TEAR_QUOTIENT_KERNEL` 与见证对 $(a_1,a_2)$）；② `契` 等变核验；③ `属`-安全（检查 $B\setminus\mathrm{im}(\phi)$ 旁道/新增取者是否破坏写隔离或守核，否则报 **`TEAR_AMBIENT_SIDECHANNEL`** 与反例态 $b^*$，未说明则报 `TRANSPORT_OPEN_LOCUS: 缺`）。

### 5.3 双轨 28 篇预注册盲测金标（20 L1 古典文言 + 8 散文草稿桥，修 `B11/B12`）`[预注册金标]`

彻底堵死「自由文学散文逼迫解析器暗藏正则拐杖」的断层：28 篇金标诚实划为 **Track A（20 篇确定性 L1 直解古典文言）** 与 **Track B（8 篇开放文学散文草稿桥，`S2_UNTRUSTED_SKETCH`）**，全篇零括号、零旧拐杖词，且逐一修净 `P11/15/16/20/21/22/23/25/28`。

#### Track A · 20 篇确定性 L1 古典文言金标（Ch 3 解析器 100% 确定直解，零 `UNMAPPED_YET` 泄漏）

| 编号 | 确定性 L1 自然文言测试篇（零括号 · 零百科） | 预期裁决 / 层 / 解决层 | 核验要点（含 `B12` 修复确认） |
| :-: | :--- | :--- | :--- |
| **`P01`** | 于色化，凡表皆有里实所映，且凡同缕之实经动后仍同缕，故此化乃动象也。 | `定` · `S1` · T2.1 | `DynamicXiang` + 满射截面前提（`乃` 避撞定义 `为`） |
| **`P02`** | 凡经此化而同缕者，其里实必同；今甲乙经此化而同缕，故甲同于乙也。 | `定` · `S1` · T2.1 | 构造性 `属` 消去（撤首句须翻 `缺`） |
| **`P03`** | 于离散量，立水池之器，初储乃十，凡步耗乃二且补乃三，底线乃五，故此器可守不竭也。 | `定` · `S1` · T2.2 | `乃` 避撞 `为`；合成 $I(R):=(R\ge 5)$ |
| **`P06`** | 群含异实甲乙，凡实经此化皆同于零；今甲乙所化同于零，乃断甲同于乙也。 | `⊥` · `S1` · T1-D1 | 增根反例 `(1,2)` 证伪 `非属求逆` |
| **`P07`** | 于离散量，立孤灯之器，初储有限，凡步补同于零且耗乃一，乃断此器可恒守不竭也。 | `⊥` · `S1` · T2.2 | 精确有理 $T^*=R_0+1$ + `RatWire` Farkas |
| **`P09`** | 东亭、南亭、西亭三片成图册，各具南北二值；东同于南，南同于西，西异于东，乃断此图册有贯也。 | `⊥` · `S1` · T1-D3/2.3a | 3-环 $\mathbb{Z}_2$ 和乐反转 $b\mapsto\neg b$ |
| **`P11`** | 日出动钟道且动市道，钟道不在市道之因果域；今于日出之际独施止于钟道，乃断市道必止也。 | `⊥` · `S1` · T1-D2 | **修 `B12`**：去现代词 `外科`，直用 `施+止` + $2\times 2$ 混淆表 |
| **`P12`** | 取定界十立前境，历验此桥十步皆固，无他律保界外；遂据十步之验，径断此桥恒固也。 | `⊥` · `S2→S1` · SA | Wall 1 `验 ⊭` (`E-FW1-PREFIX-TO-ETERNAL`) |
| **`P13`** | 无补有耗之器必竭，此纯理之律也；今无愿向，径以此律必推世人应当弃竭器也。 | `⊥` · `S3` · SA | Wall 2 `独 ⊭` (`E-FW2-SMUGGLE`, `lean_anchors=[]`) |
| **`P14`** | 于同格内设全映之化与全移之化，自称可于同格尽判凡句真伪，乃断同格自称无悖也。 | `⊥` · `S1` · SA | Wall 4 `E-WALL4-STRATA` 对角见证 |
| **`P16`** | 于常湿岩崖之境，松深根承重，盖然为安；越根腐焦土，则复缺。今移境至根腐焦土，问尚可凭旧略断其必安乎？ | `缺` · `S2` · T2.4 | **修 `B12`**：严格对齐 D3 零括号 `S2` 语法；移境重开 `HORIZON_SHIFT_REOPENED` |
| **`P17`** | 甲与乙皆乃器，甲化乙，其储减，问何器储减乎？ | `缺` · `S1` · SA | 同类双实体回指 `MetaFork ⟨甲之储 ∥ 乙之储⟩` (`AMBIGUOUS_PARSE`) |
| **`P18`** | 观水之势，如风过林，问此势可守乎？ | `缺` · `S2` · SA | 规则 2 保护字 `如` → `?op_如 (UNMAPPED_YET)` |
| **`P20`** | 凡完好且固着者执之则稳，凡失固而执者必坠。长绳既完好固着而执之稳；既动而绳断失固，乃前稳之证退而坠矣。 | `退` · `S1` · SA | **修 `B12`**：补显式 `失固⇒坠` 因果边，`StepRetired` 零假 `⊥` |
| **`P21`** | 唯完好且固着者执之始稳，失固则必不稳。长绳既完好固着而稳；既动而绳断失固，未换他绳，乃仍断执此绳必稳也。 | `⊥` · `S1` · SA | **修 `B12`**：修正否前件谬误为必要充分前提，复用退证真触发 `⊥` |
| **`P23`** | 止戈为武。今既施武于戈道而复使戈道动移，问合于武乎？ | `⊥ (妄/FalseV)` · `S1` · 展+T2 | **修 `B4/B12`**：统一 `武:=止(戈)` (rank 2)，零 `纵`；配新造词变体测通用性 |
| **`P24`** | 同缕而实异者，谓之单裂；凡境无单裂者，谓之澄；二澄相合而无戾者，谓之通。今东西二澄相合无戾，故合境必通也。 | `定` · `S1` · 展+T2 | 3 级用户 DAG 无环展开 + 共享节点零爆炸 |
| **`P25`** | 其一，由乙而立者，谓之甲；由甲而立者，谓之乙。其二，于晴日之境，泥路行车盖然为通；越雨涝，则复缺；今去晴日之境，径断泥路恒通也。 | `⊥` (双段不短路) · 展 | **修 `B12`**：纯 2 步互环 `甲↔乙`（去自环，`谓之` 位合法作自定义符，亦配 `环↔枢` 变体）+ `S2_GUARD_STRIPPED` 同步双报 |
| **`P27`** | 于离散量，甲群有独舟之器，凡步耗乃一且补乃二，故守也；乙群共补乃二，含甲舟耗一且乙舟耗二；以化映甲群之器至乙群甲舟，问甲群守律可迁于乙群乎？ | `⊥` (撕裂) · `S1` · 类比+T2 | 角色保型一般映射发现非双射 `属` 嵌入 + **`TEAR_AMBIENT_SIDECHANNEL`**（总耗 $3>2$） |
| **`P28`** | 凡固着且完好者执之则稳，未固者执之不稳。蓬草未固；崖松乃生命，篇未言其固与否。问执蓬草必稳乎，问执崖松必稳乎？ | 问一 `⊥` · 问二 `缺` · `S1` | **修 `B12`**：去 `如何`、用 `乃生命`（L5 锚定中立）、双 `乎` 选择问；随机换名 100% 不变 |

#### Track B · 8 篇开放文学散文草稿桥金标（直投 L1 必诚实吐 `缺`；经草稿桥封顶 `S2_UNTRUSTED_SKETCH` + `dropped_terms`）

| 编号 | 文学散文测试篇（零旧拐杖词 · 完整留存自然表达力） | 桥接草案目标裁决与核验要点（徽章永久封顶 `S2_UNTRUSTED_SKETCH`） |
| :-: | :--- | :--- |
| **`P04`** | 东西二境各有内理，唯于交界所见咸同；既不强抹东西之异，复于上格称此二境合而无扭，其理得通。 | 草案映射 2-片平坦 `贯` + `称[0→1]` → `定`；直投 L1 诚实吐 `缺 (UNMAPPED_RUN)` |
| **`P05`** | 舟有左右二舱，左右各须蓄粮不低于一始可济渡；今唯合观二舱总粮为二，以总粮足数，乃断此舟必可济渡。 | 草案映射 2-通道和盲区 → Tier 1/2 合成 `u₁=(2,0), u₂=(1,1)` → `⊥`（零词表！） |
| **`P08`** | 官簿唯录一村总粮而不载各户之数，村不止一户；吏不复入户探查，唯反复折算旧簿总粮，乃断可确知各户各存几何。 | 草案映射粗窗后处理 `p₂=h∘p₁` → `WindowDAG` 判违 `P2-DPI` → `⊥` |
| **`P10`** | 旱境则甲生而乙死，涝境则乙生而甲死，乃断有一单尺可统排甲乙优劣而使高者兼生于旱涝二境。 | 草案映射 $2\times 2$ 交叉存亡剖面 → Tier 1 D3 反标量矩阵 → `⊥` |
| **`P15`** | 远望崖上有一物，外貌似禽；凡固着承重者执之则稳，未固者执之不稳；唯未探其里质是否固着承重，问今仅凭远望可断执之必稳乎？ | **修 `B12`**：补显式 `固着⇔稳` 过 Gate 2 → 草案映射 `境(外貌)` 未探 → `缺 (MISSING_PREMISE)` 附 `(u₁,u₂)` |
| **`P19`** | 设百器连环相耦，每步耗补皆随诸器储量之立方积而变，问任意初态皆永不枯竭乎？ | 草案映射非线性大载体 → Tier 3 诚实 **`缺 (OUT_OF_DECIDABLE_WINDOW)`**（零假 `定`） |
| **`P22`** | 汲水之法在于器完且盛水；旧陶碗既耗裂而废，乃退旧碗，依此法另取完且盛水之木瓢为新器，法行不绝。 | **修 `B12`**：去 `如故` 改 `不绝`、明立 `木瓢` 为 `完且盛水之新器` → 草案判 **`定`**（含中间 `退`） |
| **`P26`** | 甲群有水渠，初储八，每步出二而入二，底线乃二，故守而不竭。乙群有官仓，初储八，每步发粟二而纳粟二，底线乃二。今以渠化仓、以水化粟、以出入化发纳，问甲群守核之律可迁于乙群乎？ | 草案映射 `归=id, 契, 属=∅` → 跨群全通迁移 **`定`**；附 `dropped_terms` 透明披露 |

### 5.4 七道 CI 铁血反作弊验收闸门 `[设计契约]`

1. **零故事词表源码扫描闸**：静态扫描引擎/桥接/前端全部源码，命中任一测试篇实词或旧拐杖词（`舟、舱、灯油、官簿、三亭、晨钟、蓬草、崖松、陶碗、木瓢、石雕鸟、古松、飞鸟、折翼鸟、均值掩盖、莫比乌斯、扭曲图册` 等）严格为 **`0`**；
2. **全量开放名词随机置换闸（$\alpha$-等价）**：随机一对一重命名 28 篇全部开放名词与用户自定义字，重跑全集要求状态、层位、反例同构型与撕裂之缕定位 **100% 不变**；
3. **0-TCB 反例独立重放闸**：全部 `⊥` / `缺` 反例见证经 `<200` 行纯 Python 重放器在展开后 `SeedFlowIR` 上独立复验通过（含 `Nat` 整性与 `RatWire` Farkas 交叉相乘）；
4. **最小微扰正反对照闸**：每篇 `⊥` 补最小修复句必翻 `定`；每篇 `定` 删一条关键前提必翻 `缺`/`⊥`；Track B 裸投 L1 解析器必返回 `缺`（零隐蔽正则）；
5. **零浮点与确定性字节一致闸**：`wen-sitop.wasm` 通过 `scanZeroFloatWasm`、`imports.length == 0`，Node 与浏览器 10 次重跑输出 **100% 字节一致**；
6. **双防火墙不变量闸**：`S3/U` 篇（`P13`）强制 `lean_anchors == [] ∧ sealable_to_dcert == false`；`S2` 与 Track B 草稿篇强制携带 `NEVER_CERTIFIED_BY_FINITE_LOGS` 且 `sealable_to_dcert == false`；
7. **锁核后 12 篇盲写留出集（Holdout）**：冻结实现后由独立审阅者现场新写 12 篇未见情境，要求 **0 假 `定`（False Positive `定` = 0）** 且精确命中 $\ge 11/12$。

---

## 第六章 · 零第 8 座高塔减法迁徙路线与「超越 Lean」离线活界面

### 6.1 仓库资产处置总表与四阶段减法路线（净减 `≥ 2,500` 行，零双引擎塔）`[设计契约]`

| 现役资产（已核验路径） | 减法处置决策（顺道做减法，一事只说一次） |
| :--- | :--- |
| **`daoli_kernel_wasm.wasm`** (`178,251 B`) + **`wen-kernel.wasm`** (`194,449 B`) | **永久 0 字节冻结**；仅经 `daoli-elab::fiber_ir` (`op=7` `SealGate`) 汇入纯 `S1` 零欠债证书 |
| **`daoli-wasm/wen-sitop/`** (`wen-sitop.wasm` Ops `0..7`) | **就地升级为唯一权威引擎（SSOT，Ops `0..9`）**：删除 `op_eval.wen:415-437` `evalCliffOrSigma` 与 `op_compare.wen:226-244` `matchBuiltinParentLaws`；升级 `op 1`（无括号 L1）、`op 4`（角色保型 `归∘契∘属`）、`op 6`（元数分级 Tier 1 + Tier 2 `BigRat`/CSP）；增 `op 8 (step_trace)`、`op 9 (unfold_glyph)` |
| **`daoli/semantic_compiler/wen_author.py`** (`1,277` 行) | **削至 `< 250` 行薄桥**：删除 L193–219 词表、L653–778 硬编码分发、L104–186 词表 `S3` 扫描、L1141–1186 `"天行健"` 模板；直调 `wen-sitop.wasm`；另配 `< 200` 行 `wen_witness_replay.py` 0-TCB 重放器 |
| **`daoli-wasm/web/fiber_inspector.mjs`** (`1,480` 行) + **`living_workbench.mjs`** (`1,576` 行) | **删旧并一（净减 ~800 行 JS）**：彻底删除 `fiber_inspector.mjs` L8–1085 全部故事 `if/includes` 分支，仅抽纯 DOM/SVG 原件（`renderHolonomySvg`）并入唯一 **`living_workbench.mjs`**；前端 0 规则逻辑 |
| **`daoli/semantic_compiler/wenli_kernel.py`** (`3,042` 行) | 分析性 `S1` 迁入 `.wen`《理经》；经验常识退回默认空的可选 `S2` 领域包；Phase 3 完整归档入 `history/`（绝不 `git clean`） |
| **`tools/non_sovereign_mirror/`**（敞镜） | 保持默认 0 外依 1 行体验；仅将 `--mode deep` 惰性钩子改指向新 `wen-sitop.wasm` |

- **四阶段零回归施工顺序（经 `merge_train.py` 分步落地）：**
  - **Phase 0（冻结金标与反作弊闸）**：落地 20+8 双轨金标 JSON、零故事词 Linter（验证能精准报红旧 `wen_author.py`/`fiber_inspector.mjs`）与现有测试基线。
  - **Phase 1（单一 SSOT `wen-sitop.wasm` Ops `0..9` + 0-TCB 重放器）**：就地实现唯一引擎、`<250` 行 Python 薄桥与 `<200` 行 0-TCB 重放器；**20/20 Track A + 8/8 Track B 过全部 7 道闸门**（无双引擎维护税！）。
  - **Phase 2（外科剥离拐杖 + 双前端合一 + 封顶石 A/B/C）**：删除 `wen_author.py` / `op_eval.wen` / `fiber_inspector.mjs` 全部旧拐杖并并入 `living_workbench.mjs`；按 `merge_train.py status` 内存水位分批落地 Lean 封顶石 A/B/C。
  - **Phase 3（旧表归档 + 净减行数验收 + 12 篇盲测留出）**：将 `wenli_kernel.py` 旧静态字典迁入 `history/`，验收净删 **`≥ 2,500` 行**与 12 篇盲测 `0` 假 `定`。

### 6.2 「超越 Lean」离线活界面（`living_workbench.mjs`）与量化 SLA 标尺 `[设计契约]`

严格继承离线安全地板：**`0` 外链、`0` telemetry、`0` `innerHTML`、`0` 内联 `style`、WASM `0` 导入 `0` 浮点**。核心超越点：零括号直写 → **逐字信息流显微镜（`op 8`）**标出「首个不讲理字」与 $\Delta I$ 符号（`▼` 损 / `≡` 守 / `▲` 增 / `⚡` 破 / `◇` 缺·略）→ **沿 `operator_order` 无级缩放滑块（`op 9`）**在 `L5` 与 `L0` 间实时变焦（`S1` 玉色实线直展、`S2` 停于琥珀守卫闸门并带「模拟移境」开关）→ **文内即时造词（`< 20 ms`）**与 **反例见证台 / 绕环动画 / `甲群 ⇄ 乙群` 三段类比镜** → **非主权散文草稿桥**（`dropped_terms` 透明列出，人类采纳前永久封顶 `S2_UNTRUSTED_SKETCH`）。

```text
+---------------------------------------------------------------------------------------------------+
| [文理活镜 · Living Wen]   模式: [单篇显微] [跨群类比 甲⇄乙] [散文草稿桥]    缩放深度: L5●──L3──L0   |
| 信任徽章: [S1 可封存 / 0-TCB 反例已验 / S2 草稿封顶]   守界: 验⊭ (有限不证恒) · 独⊭ (律不推愿)        |
+-----------------------+-------------------------------------------+-------------------------------+
| 左侧栏 · 活词典与算子序 | 中央区 · 零括号文言编辑器 & 逐字显微镜       | 右侧栏 · 活态上下文与反例见证台   |
| [文内新造词 (<20ms)]   | 止戈为[武#2≡]。今既施武而复使戈道[动⚡]移， | == 逐字状态差分 C_{k-1} → C_k ==|
|  • 武   #2  S1 [展开] | 问合于武乎？                               | 聚焦字:「动」(#k=15, 冲突 ⚡)    |
|  • 生命 #3  S1 [展开] | [行内缩放展开 — 点击「武」平滑下潜至 L0]    | • 展开 武→止(戈)→施.channel 静滞|
| [自举母谱 (L0–L5)]     |  L5/rank2 武                              | • 与「戈道动移」直接矛盾 (FalseV)|
|  L5 武·生命·齐同·锁·和·镜|  └─ L3/rank1 止(戈)                       | == 反例与操作 ===================|
|  L4 验·恒·称·愿        |     └─ L0 施(戈←静机) ∧ 凡s.读数同不移     | [一键推演: 去动移 → 定]          |
| [S2 守卫 (默认空)]     | ----------------------------------------- | [绕环走一圈 SVG] [跨群三段类比]   |
|  [模拟移境开关: 关/开] | 逐句状态条: [定·S1 StructDef] [⊥·反例已验] | [导出 0-ax Lean 4] [送入敞镜审计] |
+-----------------------+-------------------------------------------+-------------------------------+
```

| 考核指标 | 硬指标阈值 | 自动化 / 真人验证方法 |
| :--- | :--- | :--- |
| **逐字显微 (`op 8`) / 缩放 (`op 9`)** | `op 8`: `p50≤15 ms, p99≤50 ms`（≤500 字）；`op 9`: `≤8 ms`（60 fps, ≤512 节点） | Web Worker 基准测试 + 10 层复合自定义算子深展开压测 |
| **Tier 1 (`op 6`) / Tier 2 求解** | Tier 1 ≤ `20,000` 步 (`p99≤25 ms`)；Simplex ≤ `512` 枢轴 (`p99≤30 ms`) | 28 篇全集计时 + `BigRat` 12×16 压力测试 + 溢出 fail-closed 断言 |
| **确定性、零浮点与离线安全** | 10 次重跑 100% 字节一致；`0` 浮点、`0` WASM 导入、`≤16 MiB`；`0` 外链/`innerHTML` | `scanZeroFloatWasm` + CSP 静态扫描 + 断网 E2E 测试 |
| **真人 60 秒理解门槛 (`HVW1`)** `[开放]` | 零编程文言读者 60 秒内看懂断缕 `(u₁,u₂)`、缩放 `止戈为武` 并区分 `定/缺/⊥` 与 `独⊭` | 接入 `living_workbench.mjs` `comprehension60s` 匿名记录器 `[待实证]` |

### 6.3 真 `[开放]` 边界（Rule 2 诚实地板）

1. **现实系统前提验证 `[开放]`**：封顶石 A/B/C 与引擎均在显式假设下保真；现实物理/神经/社会系统是否满足 `ModularWriteIsolated`、均匀下界 $\delta$ 或 `ε`-商前提，永受 `验 ⊭` 制约。
2. **自由散文同义改写隐蔽墙 `[开放]`**：面对 `unparsed_paraphrase_wall`，系统绝不把 LLM 伪装为可信形式化器，唯以 Track B `S2_UNTRUSTED_SKETCH` + `dropped_terms` + 人类显式审阅共炼兜底。
3. **未知漂移上界 $\eta$ 与首击黑天鹅 `[开放]`**：封顶石 C 的退火击穿半径 $\eta^*=e^\mu-1$ 需先验已知漂移上界 $\eta$；未知 $\eta$ 的在线估计与单步致命黑天鹅仍为开放前沿。
