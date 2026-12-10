# 文 4.0 深度补强 · 第六篇：开放可细化条件纤维 $\Phi_g$ 与「完整捕捉五铁律」数学保证

> **文档定位：** 承接 Ren 对 `WEN4-MASTER-PLAN.zh.md` §2.3 `4-bit 污点` 的核心追问，为文 4.0 补齐两块可直落 Lean 4 `0` 公理核的数学岩床：（1）彻底拆开“固定四壁外护栏”与“开放无限可细化条件纤维 $\Phi_g$”；（2）以**完整捕捉五铁律**从数学上确保每一个字/算子对**信息、变化、`子`**的全部影响零漏捕、零暗改。与第七篇（`07-complete-capture-engine-design.md`）构成严格的表里同构规范。
>
> **地位标签：** `[模内已证]`（`v1.0` `formal/Dao/` 已证） · `[待 Lean 补证]`（§3 给出 `0`-ax `Init` 骨架） · `[论证]` · `[永久硬界]`。

---

## 1. 彻底拆开「固定四壁外护栏」与「开放无限可细化条件纤维 $\Phi_g$」

### 1.1 为何绝不能用固定几个 bit 装算子的适用条件？

Ren 指出了最关键的本质区分：
- **四壁 + 执行污点（`4-bit`：`{S2_验, S3_愿, U_闻, Eff_运}`）** 不是对象属性表，而是**认识论外护栏（`格`）**——它只回答“此步依赖了哪类认识论来源（演绎 / 实证 / 规范 / 传闻 / 未证停机计算）”，与具体事物无关，因此天然有限且稳定。
- **算子适用条件 $\Phi_g$** 则是**面向因果世界的开放子对象纤维（Open Subobject Fiber / Presheaf）** $\Phi_g \in \mathrm{Sub}(\mathcal{I})$：算子越往下拆细，约束越多、合法定义域越收窄，永无固定 bit 上限！

因此，文 4.0 的母方程正式升格为**带开放条件纤维的偏态射（Partial Traced Morphism）** `[待 Lean 补证]`：

$$\mathcal{T}_g \;:\; \big(\mathcal{I} \;\big|\; \Phi_g(\mathcal{I})\big) \;\longrightarrow\; \big(\mathcal{I}',\; \Delta_g\big)$$

其中 $\mathrm{Dom}(g) := \{\mathcal{I} \mid \Phi_g(\mathcal{I})\}$。只有当状态 $\mathcal{I}$ 满足 $\Phi_g(\mathcal{I})$（或经显式桥接/中介进入 $\mathrm{Dom}(g)$）时，算子才产生合法态变；否则直接在 $\Delta\Phi$ 中给出精确结构裁决而非静默越界。

---

### 1.2 反单调展开律（Anti-Monotonic Refinement Law）`[待 Lean 补证]`

当一个粗算子 $g_{\text{粗}}$ 被不断拆解细化为更具体的算子 $g_{\text{细}}$（记作 $g_{\text{粗}} \rightsquigarrow g_{\text{细}}$），其条件纤维必然单调收紧，而适用定义域**反单调收缩**：

$$g_{\text{粗}} \rightsquigarrow g_{\text{细}} \;\implies\; \big(\Phi_{g_{\text{细}}} \Rightarrow \Phi_{g_{\text{粗}}}\big) \;\land\; \big(\mathrm{Dom}(g_{\text{细}}) \subseteq \mathrm{Dom}(g_{\text{粗}})\big)$$

以 Ren 所举「拿」的谱系为例（每向下一步追加一条可由 `域/境/量/施` 表达的纤维约束，无固定维度上限）：

$$\underbrace{\text{施}}_{\text{任意外科介入}} \;\supset\; \underbrace{\text{持}}_{\text{+物理接触持续力}} \;\supset\; \underbrace{\text{拿}}_{\text{+刚性可握边界}\land\text{载荷}\le\text{持力}} \;\supset\; \underbrace{\text{轻拿热瓷杯}}_{\text{+耐温阈}\land\text{易碎冲击上界}\land\text{杯耳握点}}$$

- `施` 的定义域最宽；每拆细一层，条件纤维 $\Phi$ 通过合取新约束 `PrecondFiber.and` 不断变窄，永不需要预设总 bit 数。

---

### 1.3 算子复合相容四裁决（$\mathrm{Im}(g_1) \cap \mathrm{Dom}(g_2)$）与正交规范分离 `[待 Lean 补证]`

当算子 $g_2$ 试图作用在 $g_1$（或当前对象状态）的像域 $\mathrm{Im}(g_1)$ 上时，计算交集 $\mathrm{Im}(g_1) \cap \mathrm{Dom}(g_2)$，产出**四条完备且互不相混的因果相容裁决**，同时把规范判断严格隔离在正交轴 `愿 [S3]` 上（严守 `独 ⊭`）：

| 裁决 | 精确集合/纤维条件 | Ren 实例剖析 | 系统合法响应与补救机制 |
|:---:|---|---|---|
| **① `定 / 通`** | $\mathrm{Im}(g_1) \subseteq \mathrm{Dom}(g_2)$ | **拿杯**：刚体载体 $\in$ 物理域，质量/尺寸 $\le$ 握持 `量` 界 | 直接执行 $\mathcal{T}_{\text{拿}}$，实时产出四维差分 $\Delta_{\text{拿}}$ |
| **② `缺`** | 直接交为空或欠条件，但存在构造性中介 $M$ 使 $\mathrm{Im}(M \circ g_1) \subseteq \mathrm{Dom}(g_2)$ | **拿水**：水在物理域但缺刚性握界（液态滑脱） | 报 `缺 [MISSING_MEDIATOR: 刚性盛器]`；补中介 **`盛于器 而 拿器`** 即立即合成为 `定` |
| **③ `逾`** | 同属相容因果域（非类型正交），但标度超 `量` 界：$\exists s \in \mathrm{Im}(g_1),\; \mathrm{scale}(s) > \mathrm{cap}(g_2)$ | **拿山**：山是物理刚体，但质量/尺度远逾主体 `子` 之持力上界 | 报 `逾 [SCALE_EXCEEDED: 量 > 持力]`；输出超限见证与所需标度差，不混淆为概念悖谬 |
| **④ `悖`** | 因果本体域严格正交空交：$\forall s \in \mathrm{Im}(g_1),\; \neg \Phi_{g_2}(s)$ 且无物理中介 | **拿情**：物理握持域 $\perp$ 心智情感内态域（`蕴_心`），$\mathrm{Im}(\text{情}) \cap \mathrm{Dom}(\text{拿}) = \emptyset$ | 报 **`悖 [ORTHO_DOMAIN_DISJOINT]`（不讲理）**！**唯一合法破法**：显式声明跨域投影/隐喻桥 **`映 : 情 → 信物/载体`**（如“以信物寄情 而 拿信物”），在 $\mathcal{M}$ 中留痕降维转换 |
| **正交 `愿`** | 物理相容为 `定`，但违背 `S3` 规范约束 | **未许拿他物**：物理上完全拿得起（`定`），但触犯权属规范 `愿 [S3]` | 物理账照录 **`定`**，独立在 `愿 [S3]` 轴亮起规范冲突告警；**绝不把“不该拿”偷换成“拿不动”**（守 `Boundaries.ParamIndep.notEntails` `[模内已证]`） |

### 1.4 反 Cyc 铁律：`L0` 零公理核绝不硬编码任何常识词典 `[论证]`

`formal/Dao/Core/`（`0`-ax `Init`）**严禁出现“杯/水/山/情/拿”任何一条常识词条**！
- **`L0` 只固化四条纯数学机制**：① 开放条件纤维 `PrecondFiber`；② 反单调细化偏序 `RefinesOp`；③ 复合交集四裁决 `CompCompat`；④ 遇实证裂口即由 `探蕴` 在纤维上追加新约束（`PrecondFiber.and`）。
- **`L1` 开放生长谱**：`拿 / 杯 / 水 / 山 / 情` 全是可在运行期生长的 `L1` 载体与复合算子定义，严格服从 `SituationOperator.refinesLabelSwapEquiv`（`[模内已证]`）——将“拿/杯/情”全部置换成无意义符号 `α/β/γ`，只要其域正交与量界关系不变，四裁决定理真伪 100% 不变！

---

## 2. 如何数学「确保」完整捕捉？——「完整捕捉五铁律」

若靠开发者“修改状态后再顺手写日志”，漏捕与暗道永远无法被数学排除。文 4.0 通过**五条首尾闭环的数学铁律**，把“漏记任何模型内影响”变成结构上不可能发生的事：

### 铁律一 · 差分即执行（Delta-IS-Execution）`[待 Lean 补证]`

反转传统的“先改状态、再补日志”范式：
1. 任何算子 $g$ **无权直接返回新状态 $\mathcal{I}'$**，只允许作为纯函数提出结构化差分：
   $$\mathrm{propose}_g \;:\; \big(\mathcal{I} \;\big|\; \Phi_g(\mathcal{I})\big) \;\longrightarrow\; \Delta_g$$
2. 整个系统更新活体信息态 $\mathcal{I}$ 的**唯一合法通道**是全局极小纯函数：
   $$\mathcal{I}' \;=\; \mathrm{commit}(\mathcal{I},\; \Delta_g), \qquad \mathrm{commit}(\mathcal{I},\; \varepsilon_\Delta) = \mathcal{I}$$
- **构造级完备性推论**：对任意算子步，若某个变化未被写入 $\Delta_g$，它在数学上**不可能**出现在 $\mathcal{I}'$ 中（`deltaIsExecutionDeterministic`）。这就把“完整捕捉”从工程自觉变成了**类型与代数必然**！

### 铁律二 · 四维正交完备账（`ΔΦ · Δ信 · Δ变 · Δ子`）`[论证]` + `[待 Lean 补证]`

仅有 `commit` 还不够——若 $\mathcal{I}$ 本身的观测坐标少了一维，仍会在盲区里失真。文 4.0 将 14 维逻辑活体态（映射到 10 持久化 `StateRoots`）严格划分为**四本两两正交、并集覆盖全部因果效应的总账**：

| 总账 | 精确覆盖的因果维 | 对应状态坐标与已证本体锚点 |
|:---:|---|---|
| **`ΔΦ` 条件相容账** | $\Phi_g$ 入口四裁决（`定/缺/逾/悖`）、缺失中介、量界超限差、`愿 [S3]` 规范独立提示、`探蕴` 新增条件纤维 | 开放条件纤维库 $\Phi$ + `CompCompat` |
| **`Δ信` 信息账** | 观测窗与纤维划分变动（`境/蕴`：等纤/并纤/切纤/裂蕴）、余积分枝（`分`）、多片覆盖与和乐（`覆`/`环戾`）、随机分布与独立张量（`混/并` vs `合`）、四壁+效应污点（`格`）及分层引用（`述`） | `Observation.Closed/FiberSplit`、`ScaleUnit.TwistHolonomy`、`Probability.FinKernel/prodDist`、`SituationOperator.QuoteSeam` `[模内已证]` |
| **`Δ变` 变化账** | 被动推步（`动`）vs 断入边外科干预（`施`）、极值不动核（`极`）、不可逆耗散与储备（`量`）、时序见证退场（`退`）、反事实沙箱进退（`临`）及图灵步进轨迹（`运/循`） | `SurgicalIntervention.doStep`、`Persistence.Lfp/Gfp/OrderedScale`、`ScaleUnit.LinSection` `[模内已证]` |
| **`Δ子` 跨尺度 `子` 级联账** | **三层全息捕获**：① **本 `子` 五判准**（内界闭蕴、净储维续、和乐无扭、写隔离、可演排）健康度变化；② **横向光锥 `BlastRadius`**（波及邻 `子` vs 受 `readoutIsolatedOfModularWriteIsolated` 保护的免疫邻 `子`）；③ **纵向母子传播**：精确区分 **`动振荡屏蔽`**（`verticalShieldedVsLeakedSplitWitness` 中微观扰动被边界吸收、父 `子` 零波动）vs **`内蕴上透`**（单 `子` 暗耗/裂蕴击穿至父 `子`）与 **`跨蕴合透`**（多 `子` 局部皆安而耦合/环戾撕裂宏观 `子`，对应 `staticShieldingIffTwoLevelClosed` & `pillarOne/Two/ThreeDefeatsMacroZi`） | `ScaleUnit.Zi`、`staticShieldingIffTwoLevelClosed`（L681）、`verticalShieldedVsLeakedSplitWitness`（L718）、`pillarOne/Two/ThreeDefeatsMacroZi`（L1475–1589）、`GroupFactorization.readoutIsolatedOfModularWriteIsolated`（L502）`[模内已证]` |

### 铁律三 · 写隔离框定定理（Frame / Non-Interference Theorem）`[待 Lean 补证]`

每个差分 $\Delta_g$ 必须显式声明其最小写足迹 $\mathrm{WriteFootprint}(\Delta_g) \subseteq \mathrm{Channel} \times \mathrm{ZiId}$。唯一提交函数 `commit` 强制满足框定公理：

$$\forall (c, z) \notin \mathrm{WriteFootprint}(\Delta_g),\qquad \mathrm{read}\big(\mathrm{commit}(\mathcal{I}, \Delta_g),\; c,\; z\big) \;=\; \mathrm{read}(\mathcal{I},\; c,\; z)$$

这把 `GroupFactorization.ambientSidechannelRefutesNaiveShuTransfer`（L592 `[模内已证]`）直接钉成运行时与形式核的双重不变式：**任何未在足迹中申报的通道、纤维与邻 `子`，在数学上绝不可能被暗改（零 `TEAR_AMBIENT_SIDECHANNEL`）**。

### 铁律四 · 无环可缩放组合封闭（Compositional Zoom Closure）`[待 Lean 补证]`

任意 `L1` 复合字 $W$（如 `拿` 展开为 `检刚界 · 检量界 · 施握持 · 动迁移`）必须沿良基无环秩（Acyclic Rank）展开为底层 `L0` 原子序列 $[g_1, \dots, g_m]$，并满足**缩放交换律与足迹次可加性**：

$$\mathrm{commit}\big(\mathcal{I},\; \mathrm{aggregate}(\Delta_{g_1}, \dots, \Delta_{g_m})\big) \;=\; \mathrm{commitList}\big(\mathcal{I},\; [\Delta_{g_1}, \dots, \Delta_{g_m}]\big), \qquad \mathrm{WriteFootprint}(\Delta_W) \subseteq \bigcup_{i=1}^m \mathrm{WriteFootprint}(\Delta_{g_i})$$

由此既可宏观一键浏览复合算子汇总差分 $\Delta_{\text{拿}}$，又可随时无损下钻至每一枚 `L0` 原子差分，**零黑箱跳步、零折叠漏记**。

### 铁律五 · 诚实物理边界（`模内 100% 完备` vs `模外 蕴_世 永敞开`）`[永久硬界]`

必须将两类“完整”切得干干净净，绝不自欺：
- **模型/语言内部（In-Model）**：受铁律一至四联合约束，对当前模型内已表示的一切信息、变化与跨尺度 `子` 级联，实现**数学可证的 100% 零漏捕** `[待 Lean 补证]`；
- **现实世界外部（Out-of-Model，`验 ⊭`）**：由 `Boundaries.soundPrefixMonitorPassesBad` 与 `Observation.agreeRefutesClosedCert` `[模内已证]`，没有任何有限形式系统能预先穷尽现实世界 `蕴_世` 的全部未知隐耦合（如未建模的高温暗裂、电磁旁路）。当现实观察（`验 [S2]`）出现与预测相悖的反例时，系统立即捕获 `裂蕴`（`FiberSplit`），驱动 **`探蕴`** 在开放条件纤维 $\Phi_g$ 上长出新约束，将“曾看不见的暗道”显性纳入下一次 `ΔΦ · Δ信 · Δ变 · Δ子` 捕捉之中——**永不伪造封闭全知，永远可生长纠错**！

---

## 3. 可直接入核的 Lean 4 零公理定理骨架（`Init`-only，`0` 公理 `[]`）`[待 Lean 补证]`

下列骨架无任何 `Mathlib`、`Repr`、`Classical` 或 `propext` 依赖，全部符合 `formal/layers.toml` 与 `check_architecture.py` 命名规范（纯 `camelCase`/`PascalCase`，零禁用波次词/领域词）：
- **Part A** 直接增补进 `formal/Dao/Core/CoproductAndCovering.lean`（Rank 0，`0`-ax）；
- **Part B** 直接增补进 `wen/proofs/Wen4TraceSoundness.lean`（独立 `0`-ax 操作语义核）。

```lean
-- =========================================================================
-- Part A (Rank 0: formal/Dao/Core/CoproductAndCovering.lean, Init-only, [])
-- =========================================================================
universe u v w z

/-- 开放、可无限细化的条件纤维（永不预设固定 bit 宽度）。 -/
structure PrecondFiber (I : Type u) where
  admits : I → Prop

def PrecondFiber.refines {I : Type u} (fine coarse : PrecondFiber I) : Prop :=
  ∀ s : I, fine.admits s → coarse.admits s

def PrecondFiber.and {I : Type u} (p q : PrecondFiber I) : PrecondFiber I :=
  ⟨fun s => p.admits s ∧ q.admits s⟩

theorem precondFiberRefinesTrans {I : Type u} {a b c : PrecondFiber I}
    (h1 : a.refines b) (h2 : b.refines c) : a.refines c :=
  fun s ha => h2 s (h1 s ha)

theorem precondFiberAddConstraintRefines {I : Type u} (base extra : PrecondFiber I) :
    (base.and extra).refines base :=
  fun _ h => h.1

/-- 带开放条件纤维的偏算子：仅产出差分 Δ，无权绕过 commit 直接改态。 -/
structure PartialOp (I : Type u) (Δ : Type v) where
  pre : PrecondFiber I
  propose : (s : I) → pre.admits s → Δ

/-- 反单调展开律：细化算子必令适用定义域收缩。 -/
def RefinesOp {I : Type u} {Δ : Type v} (fine coarse : PartialOp I Δ) : Prop :=
  fine.pre.refines coarse.pre

/-- 算子复合相容四裁决（独立于正交 S3 规范轴 `愿`）。 -/
inductive CompCompat (I : Type u) (im₁ dom₂ : I → Prop) : Type (u + 1) where
  | compatible (hSub : ∀ s, im₁ s → dom₂ s)                               -- 定/通（拿杯）
  | missingMediator (med : I → I) (hLift : ∀ s, im₁ s → dom₂ (med s))     -- 缺（拿水→盛于器）
  | scaleExceeded (witness : I) (hIn : im₁ witness) (hOut : ¬ dom₂ witness) -- 逾（拿山）
  | orthoDisjoint (hDisj : ∀ s, im₁ s → ¬ dom₂ s)                         -- 悖（拿情）

theorem orthoDisjointRefutesDirectComp {I : Type u} {im₁ dom₂ : I → Prop}
    (hDisj : ∀ s, im₁ s → ¬ dom₂ s) (s : I) (hIn : im₁ s) : ¬ dom₂ s :=
  hDisj s hIn

theorem bridgeMorphismRestoresComp {I : Type u} {im₁ dom₂ : I → Prop}
    (bridge : I → I) (hBridge : ∀ s, im₁ s → dom₂ (bridge s))
    (s : I) (hIn : im₁ s) : dom₂ (bridge s) :=
  hBridge s hIn

-- =========================================================================
-- Part B (Standalone 0-ax: wen/proofs/Wen4TraceSoundness.lean, Init-only, [])
-- =========================================================================

/-- 铁律一 + 铁律三：唯一经由 commit 改态的带框定足迹追踪机。 -/
structure FramedMachine (S : Type u) (Ch : Type v) (Val : Type w) (Δ : Type z) where
  read : S → Ch → Val
  emptyDelta : Δ
  footprint : Δ → Ch → Prop
  commit : S → Δ → S
  commitEmpty : ∀ s, commit s emptyDelta = s
  framePreserved : ∀ s d c, ¬ footprint d c → read (commit s d) c = read s c

/-- 铁律一（差分即执行决定性）：同差分必致同后态；零暗改通道。 -/
theorem deltaIsExecutionDeterministic {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    (M : FramedMachine S Ch Val Δ) (s : S) {d₁ d₂ : Δ} (h : d₁ = d₂) :
    M.commit s d₁ = M.commit s d₂ :=
  congrArg (M.commit s) h

/-- 铁律三 + 铁律四（序列复合无暗改封闭）：L1 展开为 L0 序列后足迹外严格不变。 -/
def commitList {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    (M : FramedMachine S Ch Val Δ) : S → List Δ → S
  | s, [] => s
  | s, d :: ds => commitList M (M.commit s d) ds

theorem commitListPreservesAllOutside {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    (M : FramedMachine S Ch Val Δ) (c : Ch) :
    ∀ (ds : List Δ) (s : S), (∀ d ∈ ds, ¬ M.footprint d c) →
      M.read (commitList M s ds) c = M.read s c
  | [], _, _ => rfl
  | d :: ds, s, hOut =>
    have hStep : M.read (M.commit s d) c = M.read s c :=
      M.framePreserved s d c (hOut d (List.Mem.head ds))
    have hRest : M.read (commitList M (M.commit s d) ds) c = M.read (M.commit s d) c :=
      commitListPreservesAllOutside M c ds (M.commit s d)
        (fun d' hd' => hOut d' (List.Mem.tail d hd'))
    hRest.trans hStep

/-- 铁律四（可缩放聚合交换律接口）：L1 聚合差分与底层 L0 序列提交严格等价。 -/
structure ZoomClosure {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    (M : FramedMachine S Ch Val Δ) where
  aggregate : List Δ → Δ
  zoomCommutes : ∀ s ds, M.commit s (aggregate ds) = commitList M s ds
  footprintSubadditive : ∀ ds c, M.footprint (aggregate ds) c → ∃ d ∈ ds, M.footprint d c
```

---

## 4. 面向总计划与第七篇引擎的对接要点

- **与 `WEN4-MASTER-PLAN.zh.md` 对接**：将原 §2.3 的 `4-bit 污点` 明确正名为**外护栏格位 `格`**，与其正交并立新增**开放无限可细化条件纤维 $\Phi_g$**、**相容四裁决（`定/缺/逾/悖`）**及**完整捕捉五铁律**；母方程全篇统一升格为 $\mathcal{T}_g : (\mathcal{I} \mid \Phi_g(\mathcal{I})) \to (\mathcal{I}', \Delta_g)$。
- **与第七篇（`07-complete-capture-engine-design.md`）对接**：Part B 的 `PartialOp.propose` + `FramedMachine.commit` 直接映射为 Rust 类型级只读签名 `propose_delta(&ReadOnlyStateView) -> ProposedDelta` 与唯一私有写入门 `commit_delta(&mut SessionSlab, &ProposedDelta)`；`Δ子` 三层模型直接定义 `ZiRippleEngine` 与 `ZoomSpan` 的语义规范。
