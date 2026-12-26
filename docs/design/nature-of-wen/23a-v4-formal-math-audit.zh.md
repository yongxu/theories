# V4 形式数学与 Lean 对应性核查报告（`23a`）

> **日期：** 2026-12-17  
> **审计对象：** [`22-blueprint-v4.zh.md`](22-blueprint-v4.zh.md)（只读核查，未改动任何代码或 Lean 文件）  
> **核查范围：** (1) 引用 Lean 路径、符号名、定理声明与五类主张对应表；(2) `lossyFaceSeal` 三律、`Handoff.Channel`、`NonVacResetsOn`、`Φ` 三段式、案例一/二推演数学严密性；(3) `DE-01..DE-33`（重点 `DE-29`、`DE-30`）。

---

## 一、总判与计数

- **发现计数：** **`2` 个 P0 / `5` 个 P1 / `3` 个 P2**
- **总判定：** V4 在 `Φ` 前置拆分、`Handoff.Channel` 空像证伪、`WallTaint` 语义、案例一（除 1 处引文错行）与案例二算术/模型拆账上均严格准确；**但 §3.2(1) 五类主张对应表（第 1、2 类）仍存在两处可构造反例的数学 unsoundness（P0），`lossyFaceSeal` 规则 2/3 与 `NonVacResetsOn` 尚余量化/方向缺口（P1），且全篇「终定无反例 / 清零」措辞触发 `DE-30`（P1）。** 修正上述 P0/P1 后可进入 `v0.1`。

---

## 二、P0 发现（数学不成立 / 存在反例）

### P0-1 · 五类主张表第 1 类（`□ Safe`）误用 `Guarantee.Simulation` 反向，非确定性下漏放坏分支且极性相反
- **出处：** [`22-blueprint-v4.zh.md#L217`](22-blueprint-v4.zh.md#L217)（引 `Guarantee.Simulation` 反向）对照 [`Guarantee.lean#L37-L60`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L37-L60)。
- **源码实态：**
  `Matches L R K s t d := ∀ a, Enabled (L.move d) s a → ∃ b, Enabled (R.move d) t b ∧ ∀ y, (R.move d).step t b y → ∃ x, (L.move d).step s a x ∧ K x y`，且 `Simulation L R K` 要求 `∀ c, L.ask c s → R.ask c t`。
- **反例与双缺陷：**
  1. **非确定性坏分支逃逸：** 若令 `L = W, R = M`（字面反向 `Simulation W M K`），当世界 `W` 同一动作 `a` 可非确定地走向 `x_good`（对应模型 `y_M`）与 `x_bad`（违背 `Safe` 且不对应任何模型态）时，`∀ y_M, M.step t b y_M → ∃ x_W, W.step s a x_W ∧ K x_W y_M` **依然为真**，`□ Safe` 却在 `W` 中失守。
  2. **原子命题极性反向：** `W.ask c s → M.ask c t` 在 `ask := Safe` 时方向相反（只能从 `W` 安全推 `M` 安全，不能由 `M` 安全推 `W` 安全；除非约定 `ask := ¬ Safe`）。
- **最小修复：** 改为全称步进提升（`∀ x d a x', (W.move d).step x a x' → ∃ s b s', (M.move d).step s b s' ∧ R s' x'`，对照 [`Unfolding.Reach.lift`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L397-L401)）并显式要求 `R s x → Safe_M s → Safe_W x`；同时标注 `TimeEnvelope`（[`#L17-L31`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L17-L31)）与 `MarginTransfer`（[`#L126-L128`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L126-L128)）仅为单系统定义，跨系统支配不等式属未证义务。

### P0-2 · 五类主张表第 2 类（`Reach` / `OpenFuture`）漏量化 `a`、缺反向约束与谓词保持，存在直接击穿 `OpenFuture` 的反例
- **出处：** [`22-blueprint-v4.zh.md#L218`](22-blueprint-v4.zh.md#L218) 对照 [`Unfolding.lean#L378-L386`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L378-L386)、[`Persistence.lean#L1003-L1006`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)。
- **缺陷与反例：**
  1. **自由变量未绑定：** 公式 $\text{step}_M(s, a, s')$ 中的 `a` 未被量词绑定（应为 `∀ a s'`）。
  2. **反例击穿 `OpenFuture`（`AG EF`）：** 即使补上 `∀ a s'`，单向步进前推仍不约束世界 `W` 的额外转移。设模型 `M = {m}` 仅有一条自环 $m \xrightarrow{a} m$ 且 `Safe_M m = Recover_M m = True`（`OpenFuture` 成立）；世界 `W = {w_ok, w_dead}` 有 $w_{\text{ok}} \xrightarrow{b} w_{\text{ok}}$ 与 $w_{\text{ok}} \xrightarrow{\text{crash}} w_{\text{dead}}$（`Safe_W w_dead = False` 且 `w_dead` 无出边），取 $R = \{(m, w_{\text{ok}})\}$。`#L218` 条件全部满足，但 `OpenFuture W Safe_W Recover_W w_ok` 为**假**。
  3. **漏列状态谓词与全路径要求：** 仅保持「特定模型见证路径」只能传 `Reach`（`EF`），传 `OpenFuture`（`AG EF`）必须同时具备：(i) 所有可达世界步的反向提升 `W → M`（或并入第 1 类前提）；(ii) 对每对相关状态 `(t, y)` 的 `M → W` 可达路径保持；(iii) `R s x → (Safe_M s → Safe_W x) ∧ (Recover_M s → Recover_W x)`。且 `Unfolding.Reach` 与 `Persistence.OpenFuture` 源码均无跨系统转移定理。

---

## 三、P1 发现（规格缺口 / 量词不严 / `DE-30` 越界）

### P1-1 · `lossyFaceSeal` 规则 2、3 存在单向 `Transfers` 不等、参照态歧义与跨空间 `D/C` 错配
- **出处：** [`22-blueprint-v4.zh.md#L229-L231`](22-blueprint-v4.zh.md#L229-L231)、[`SerialStream.lean#L297-L305`](../../../formal/Dao/Core/Communication/SerialStream.lean#L297-L305)、[`Guarantee.lean#L25-L62, L208-L210`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L25-L62)。
- **问题：**
  1. **规则 2（`#L230`）单向 vs 双向：** 写 `SameTimed / Guarantee.Transfers`（单向 `Transfers` 不等价于无损恢复；[`Guarantee.sameIff`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L208-L210) 需要双向 `Transfers M M x y ∧ Transfers M M y x`）。
  2. **规则 2「理想无损恢复态」歧义：** 在 `ScopedState` 中存在 `rollbackSeal`（恢复外帧 `f`）与 `lossyFaceSeal`（提交内态 `s_in` 至外层）两种语义；若参照 `f`，合法内算更新外态也会失败。须明确写死参照态为无损内态 `s_in`（或保留外帧的无损对 `(f, s_in)`，与案例一 `#L308` 一致）。
  3. **规则 3（`#L231`）跨空间要求：** 当 `S_in ≠ S_out` 时，[`SerialStream.lossyFaceSeal`](../../../formal/Dao/Core/Communication/SerialStream.lean#L302-L304) 本身是同空间 `S → S` 类型，需泛化为异质 `sealFn : F → S_in → S_out`；且 `Guarantee.Simulation` 要求两端共用同一请求型 `D` 与原子问句型 `C`，`#L231` 未说明方向（`M_in → M_out` 还是双向）及请求/问句适配，且 `∀ s, K s (embed (face s))` 未限缩至可达内态 `s`。

### P1-2 · `NonVacResetsOn / RelSynced` 修正（`#L243`）未绑定词字母、初始守卫与末态等式
- **出处：** [`22-blueprint-v4.zh.md#L243`](22-blueprint-v4.zh.md#L243) 对照 [`17b-v2-dynamics-completeness.zh.md#L42-L43`](17b-v2-dynamics-completeness.zh.md#L42-L43)。
- **问题：** `#L243` 仅写「初态集非空，且对任意合法词前缀，每个可达前缀均至少有一个下一步可走，且每个实际产生的后继都满足动作守卫」：
  1. 「至少有一个下一步可走」未锁定为**当前词 `ws` 的下一字母 `w_i`**（若态可走无关动作 `c ≠ w_i` 但在 `w_i` 卡死，仍可能误通过）；
  2. 漏写初态守卫 `∀ s, Ad s → guard s`；
  3. 省略了重置判定本身（对所有 `ws`-可达终态 `t`，`q t = z` 或 `q₁ t₁ = q₂ t₂`）。

### P1-3 · 五类主张表第 3 类与第 4 类对 Lean 定理前提存在过度转述（`DE-04` 边界）
- **出处：** [`22-blueprint-v4.zh.md#L219-L220`](22-blueprint-v4.zh.md#L219-L220) 对照 [`Guarantee.lean#L43-L46`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L43-L46)、[`Handoff.lean#L55-L57`](../../../formal/Dao/Core/Kernel/Handoff.lean#L55-L57)、[`ShengshengSkeleton.lean#L160-L168`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L160-L168)。
- **问题：**
  1. **第 3 类（`#L219`）：** `Guarantee.matchesIff` 是单态 `(s, t)` 点态刻画，不含信念集 `X` 上的「观测一致」；`Handoff.Covers` 仅定义在**同物理状态空间 `S`** 上，不能直接作 `S_M ≠ S_W` 桥接。
  2. **第 4 类（`#L220`）：** `dueFloorForcesDischargeByDeadline` **并不使用**「有界秩/进度函数」，而是直接把 **`hDue : ∀ n, dueFloor spec b (r.state n)`** 与无限运行 **`r : Run P`** 当作输入前提（[`ShengshengSkeleton.lean#L162-L163`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L162-L163)），从而将无死锁串行性与期限门控（对照 [`waitRestorePerpetualDeprivationSeparation`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L263-L270)）置于外部前提而非证明结论（递减 `Nat` 秩实为 [`CoproductAndCovering.rankedExecPromotesToTotal`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)）。

### P1-4 · `DE-30` 违规：对未机械证明且未过实验 C 的 `[构造/规范]` 宣称「终定无反例 / 彻底闭合 / 清零」
- **出处：** [`22-blueprint-v4.zh.md#L1, #L45, #L54, #L171, #L383`](22-blueprint-v4.zh.md#L1) 对照 [`dead-ends-and-retractions.zh.md#L144`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L144)（`DE-30`）。
- **问题：** `SameTimed`、`Migrate`、`ReconciliationCut` 及五类表均为 `[构造/规范]`，且本审已于 P0-1/P0-2 检出新反例、实验 C 交错浏览器尚未运行。在无穷尽分母与机器验证前使用「终定无反例规格」「零已知反例」「逐一清零」违背 `DE-30`（应降为「V4 候选无已知反例草案，待实验 C/Lean 落证」）。

### P1-5 · `Φ` 前置 `D` 轨迹不变性与 `ExternallyAssumed` 放行规则未显式闭环
- **出处：** [`22-blueprint-v4.zh.md#L95-L98, #L111-L112, #L259`](22-blueprint-v4.zh.md#L95-L98)。
- **问题：**
  1. `universalInitCover`（`#L97-L98`）要求 `I(x, s)` 沿可达轨迹保持，但若 `D` 是状态谓词而非轨迹谓词，未要求 `Invariant_W D`（否则后继态可跳出 `D` 而逃避保持检查）；
  2. `FENCE`（`#L259`）要求 `RecomputeUseState(u, seq_now) == Valid`，但未定义 6 态 `slotStatus`（`#L111-L112`）中 `ExternallyAssumed` 是否算 `Valid`（若不算则含 `IdempotentHost` / `WriteGraph` 完备性假设的 `Cut` 全部阻塞；若算则须明记需 `M4` 授权且保留在审计包）。

---

## 四、P2 发现（引文精度、未定符号与 `DE-29` 提示）

1. **P2-1 · 案例一引文错位与 `M3` 幽灵符号：**
   - [`22-blueprint-v4.zh.md#L315`](22-blueprint-v4.zh.md#L315) 称第一分支不依赖 `hYes` 并链接 [`AgreeRefutesClosedCert.lean#L158-L159`](../../../wen/bridges/AgreeRefutesClosedCert.lean#L158-L159)，但该两行实际是透传 `hYes` 的 `wenFromDao`；真正不使用 `hYes` 的第一分支证明在 [`01_c1_four_laws.wenz#L158-L159`](../../../wen/wen-native/01_c1_four_laws.wenz#L158-L159) 与 [`Observation.lean#L264`](../../../formal/Dao/Core/Kernel/Observation.lean#L264)。
   - [`22-blueprint-v4.zh.md#L69, #L134`](22-blueprint-v4.zh.md#L69) 列 `SameState` 为 `M3` 组件，但 `formal/` 内无 `SameState` 声明（仅有 `Continuation.Same` 与 `[构造/规范]` `SameTimed`）。
2. **P2-2 · 其余 Lean 标注微瑕：**
   - `#L7` 称 `formal/Dao/` 经 `Axioms.lean` 核验 `#[]`，实则 [`Axioms.lean#L34-L36, #L2670-L2675`](../../../formal/Dao/Test/Axioms.lean#L34-L36) 允许除 4 个严格模块外的零公理模块中 `*.injEq` 依赖 `[propext]`；
   - `#L221` 链向布尔函数 `checkRatEpsQuotient`（`L441-443`），对应 `[已证 · Mathlib 标准公理]` 定理实为 [`ratEpsQuotientCheckSound`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L449-L467)（公理 `[propext, Classical.choice, Quot.sound]` 已在 [`Axioms.lean#L1485-L1489`](../../../formal/Dao/Test/Axioms.lean#L1485-L1489) 核实；`QuantumExactSlice` 同见 `#L1505-L1528`）；
   - `#L237` 写被动读出为 `move d = id`，类型上应为恒等过程 `⟨fun s _ t => t = s⟩`（对照 [`Handoff.sensor`](../../../formal/Dao/Core/Kernel/Handoff.lean#L119-L120)）；
   - `#L225` `SameTimed` 复用全函数 `Continuation.Same` 时须约定 `ask` 显式编码 `budget_ok ∧ clock ≤ deadline`，否则预算归零后的停滞态会被误判同答。
3. **P2-3 · `DE-29` 单检查器防线（`v0.1b` 前瞻）：**
   [`22-blueprint-v4.zh.md#L63, #L403`](22-blueprint-v4.zh.md#L63) 将 `S1 Φ_check` 纳入运行时 TCB 且 `v0.1` 依托单核 Lean 4，实验 B 尚未给 `Φ_check` 写明负面语义变异测试或双实现差分检查（`DE-29`：`dead-ends-and-retractions.zh.md#L143`）；建议纳入实验 B 验收项。

---

## 五、经核查确认成立的条目（已核对源码无误）

- **路径与行号全部精准核实（除 P2-1/P2-2 处）：** `Handoff.lean#L20-26, L55-57`、`Refinement.lean#L1060-1064, L1075-1077, L1092-1100`、`TimeEnvelope.lean#L17-31`、`MarginTransfer.lean#L126-128`、`Unfolding.lean#L378-386`、`Persistence.lean#L1003-1006`、`Guarantee.lean#L43-46, L58-62, L208-210`、`ShengshengSkeleton.lean#L103-104, L160-168`、`Continuation.lean#L27-79, L101-105`、`Observation.lean#L751-775, L803-814`、`TimelyObservation.lean#L241-251`、`ShengshengBoundary.lean#L2018-2035`、`CoproductAndCovering.lean#L557-621, L671-712, L913-921`、`SerialStream.lean#L272-386`、`JointKernel.lean#L79-80`、`MultiSeasonRegen.lean#L99-116, L229-447`、`docs/LOOP.md#L24`，且 `formal/Dao/` 确无 `ControlReach` 声明。
- **`Φ` 与 `Handoff.Channel` 核心修补：** `WallTaint.pureS1` 四位全清与 `dischargeEff` 保留 `hasS2/hasS3/hasU`（[`CoproductAndCovering.lean#L678-L712`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)）精准吻合；`Handoff.Range.witness` 决定空像 $B' = \emptyset$ 无后继 `Range`，外置 `ModelRefuted (悖)` 逻辑完备。
- **案例一（`#L301-L315`）：** 1A 矛盾隔离、1B `CoverSite`（`chartCovers` 与 `North/South` 之 `localRespects` 均成立）唯一粘合 `[T,F,T,T]` 与分裂 `g'=[T,F,F,F]`、阶段 2 组合预算 `0+(1+1+1+1+1+2)=7 ≤ 8` + `pushPopRollbackExact`、阶段 3 A1/A2/B 三组 `lossyFaceSeal` 反例、阶段 4 10 绑定器清单均严密成立。
- **案例二（`#L317-L332`）：** `BayTraj` vs `FisheryParams` 区分、`toBayTraj` 前提、反例 `(6,10,5,2,2,5) → 6→4→2→0→0`、`MultiSeasonRegen.lean` 确无跨季求和引理（而 `S₀ ≤ Sₙ + ∑_{k<n} H_k` 在 `BayTraj` 上数学成立且规避 `Nat` 截断减法）、全部有理算术（`2477/20`, `25523/20`, `28000/2477 ≈ 11.3040`, `25523/2477 ≈ 10.3040`, `25523/28000 ≈ 0.9115`），以及 [`mirror/receipt_adapters.py#L418`](../../../mirror/verifiers/receipt_adapters/__init__.py#L418) + [`mirror/thermometer.py#L113-L124`](../../../mirror/thermometer/operational.py#L113-L124) 尚未闭环 `P0-4` 实态均核实无误。
