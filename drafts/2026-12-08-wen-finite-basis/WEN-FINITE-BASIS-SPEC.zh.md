# 《文之有限基底与组合情境精化规范》（`WFB1` · Phase 0 权威中文规格）

> **状态声明（`AGENTS.md` 规则 1 & 2）：** 本规范系 `WFB1` Phase 0 理论与架构基准，与机器可读基底表 [`basis_table.json`](basis_table.json)、[`sources/15-codex-theory-conversations/2026-12-08-wen-finite-basis-and-compositional-refinement.md`](../../sources/15-codex-theory-conversations/2026-12-08-wen-finite-basis-and-compositional-refinement.md) 及原型验证场 `experiments/wen-finite-basis-lab/` 协同建立。所有动力学锚点严格限定在 `S1/S2` 层；**`愿` / `生[S3]` / `义[S3]` 保持 `lean_anchors = []`**（`独 ⊭`），有限检验结论标定为 **`NEVER_CERTIFIED_BY_FINITE_LOGS`**（`验 ⊭`），Phase 1 Lean 蓝图（§4）于 `EXACT_LEAN=0` 纪律下冻结规格，待上游合并列开放 Light 槽位后实装。

---

## 1. 理论基础：组合精化、差分条件损失与三分系统

### 1.1 文本作为逐步收紧的情境筛子（`S₁ ⊓ S₂`）

自然文本或形式化文句不是指涉单一孤立点的静态标签，而是一连串**可组合的约束筛子（refinement sieve）**。设 $\Sigma$ 为可能情境空间，每条子句 $c_i$ 诱导出情境子集 $\llbracket c_i \rrbracket \subseteq \Sigma$：

$$\llbracket c_1 \mathbin{\text{而}} c_2 \rrbracket \;=\; \llbracket c_1 \rrbracket \sqcap \llbracket c_2 \rrbracket \;=\; \llbracket c_1 \rrbracket \cap \llbracket c_2 \rrbracket \;\sqsubseteq\; \llbracket c_i \rrbracket.$$

随着组合条件增多，允许的情境范围单调收窄（monotone narrowing）：
1. **合取精化（`而` / `⊓`）：** 对称交集收缩，$S_1 \sqcap S_2 \sqsubseteq S_1$ 且 $S_1 \sqcap S_2 \sqsubseteq S_2$；
2. **非对称偏正精化（`之` / `▷`）：** $A \triangleright B$ 以 $B$ 为主体载体、以 $A$ 施加纤维约束（`蜂蜜 ≠ 蜜蜂`），满足序列不可交换性；
3. **冲突与假性精确（`⊥`）：** 当条件堆叠导致 $\llbracket c_1 \rrbracket \sqcap \llbracket c_2 \rrbracket = \emptyset$ 时，并非“极其精确”，而是触发**过约束冲突（false specificity）**，必须显式报错并请求指导，绝不能继续当作有效陈述放行。

### 1.2 语言压缩下的三类差分条件损失（Differential Loss）

语言之所以必然丢弃条件，是因为有限表达式无法穷尽连续展开的因果网；但不同条件在语言压缩中的去向截然不同，呈现三类差分模式：

1. **可省可组合类（Omitted-Composable）：** 在当前有效情境框 $\sigma$（`境`）内，条件 $c$ 对所关心的判别性质 $P$ 呈纤维常值（`ContextEq`：`∀ x y, obs_σ x = obs_σ y → (P x ↔ P y)`）。此时语言省略 $c$ 并不造成判定失明，记为 **`略`（`SafelyOmitted`）**。
2. **活索引类（Live-Indexical）：** 条件依赖展开流中的当下立场（`此/彼/今/己`）或局部边界（`储/耗/补`）。当情境维持在原框架 $\sigma$ 内时看似稳定，一旦发生**情境迁移 $\sigma \to \sigma'$**（例如从「抓扶手」迁至「抓活鸟」、或两湖生态从甲湖迁至乙湖），原本常值的纤维在新情境 $\sigma'$ 中裂解（`FiberSplit`），原先的 **`略` 必须立即失效并升格为 `缺`（`NeedsGuidance`）**。
3. **未框定结构欠规约类与未映字类（Unframed-Structural & `unmapped_yet`）：**
   - **已知字的结构欠规约：** 即使每个单字都已收录（如「抓则稳」中的 `抓`、`则`、`稳`），只要句式抽空了必需的角色槽或前置条件（如 `抓之体` 是固定扶手还是活体、`动之余` 是否可撤回），在裸语境下就**绝不能判定为无缺（`INTACT`）**，而必须显式标注为 **`缺`（`NeedsGuidance / OPEN_LOCUS`）**；
   - **未映之字（`unmapped_yet`）：** 如「如」及含「如」框架（`假如`、`如果`、`如何`）在有限语料窗口下仍保留为 `依然未知`，统一路由至 **`缺`（`OPEN_LOCUS`）**，绝不强行编造闭合规律或丢弃。

### 1.3 四象限与三态系统：`(Preserved | SafelyOmitted | NeedsGuidance)`

将**条件在情境 $\sigma$ 中的结构地位**与**文本表层显隐/可核状态**正交交叉，得到四象限分析与三态操作返回类型：

| 文本状态 \ 情境结构地位 | 纤维分裂 / 承重必保（Load-Bearing in $\sigma$） | 纤维常值 / 可归约（Fiber-Constant in $\sigma$） | 不可共存（$\llbracket S_1 \sqcap S_2 \rrbracket = \emptyset$） |
| :--- | :--- | :--- | :--- |
| **文本显式给出（Explicit）** | **象限 I · `定`（`Preserved`）** — 锁入约束，禁止下游省略 | 可简化或降维为 `略`（经 `ContextEq` 验证） | **象限 IV · `⊥`（`Conflict`）** — 假性精确矛盾，转 `缺/探` 裁决 |
| **文本省略或未知（Omitted / Unknown）** | **象限 III · `缺`（`NeedsGuidance`）** — 包含已知字结构欠规约与 `unmapped_yet`（如「如」），触发 `OPEN_LOCUS` | **象限 II · `略`（`SafelyOmitted`）** — 附带 `境(σ)` 守卫；一旦 `σ → σ'` 立即失效升格为 `缺` | （依赖显式指导 `探` 补全后再检验一致性） |

> **为什么三态不可塌缩为二态？** 若把系统强行压成二态 `(Keep | Drop)`，则「未核验的欠规约 / 未知项（`缺`）」只能被并入 `Drop`（导致如「抓则稳」放行成 `INTACT` 的致命漏检）或并入 `Keep`（摧毁合法的情境压缩 `略`）。因此 **`(定 | 略 | 缺)` 三态划分与 `境`（作用域守卫）+ `探`（单调指导探针）是最小一等结构**（对应 Phase 1 定理组 3 与组 4）。

### 1.4 生成基底完备性与开放世界不完备性的精确界线

- **基底内生成完备（Inside `B_0` + Wall 3）：** 仓库既有 `83` 个零公理 `Init` Lean 模块、`Wall 3` 正交代数（`K_1..K_5` + `K_6a/b/c`）、`MinGen11 + 2`、`Tier B0`（`化反成坏体用立`）、`30` 词根与 `431` 闭合词表，均可无歧义收缩映射至 `34` 元基底 `B_0`、派生宏 `Macro` 与域外开放锚点 `OpenAnchor`（附 `unmapped_yet = ["如"]`）。
- **开放世界永不封顶（`验 ⊭` 与 `gap_unsaid`）：**
  1. **有限前缀不可证永真（`验 ⊭`）：** 任何有限检验通过均只给出 `.u`（未决）或已见反例，标定 `NEVER_CERTIFIED_BY_FINITE_LOGS`；
  2. **Lawvere/对角未言之缝（`gap_unsaid`）：** 任何封闭有限符号集在面对自指谓词与新涌现载体时必遗留对角缝隙（`Becoming.Kernel.Diagonal.gap_unsaid`），唯有保持 `缺/探`（`OPEN_LOCUS`）与 `展`（`P4.Unfold`）敞开，系统才能接纳新情境而不锁死；
  3. **强单字盲测实证边界（`experiments/strong-character-blind-trial/RESULTS.md`）：** 在 `1,885` 条零泄漏盲测句（`29,291` 汉字）中，单字结构解析虽显著高于随机置换零假设（`p = 0.0005`），仍明确撞上四道实测墙——繁体未归一（`53.67%`）、无上下文锚定裸多义字弃权（`66.53%`）、未登记古典习语漂移（`idiom_drift` 召回仅 `3/42`）以及自然古文混用 `S1/S3` 偷渡（`22.07%`）。这些实测败绩恰恰证明：**必须把 `境/略/缺/探` 与 `守界` 四闸门直接写入基底，而不是幻想单靠静态字典就能自动读懂一切文本。**

---

## 2. 极小有限基底 `B_0`（34 元）推导、四簇正交性与非冗余证明

`B_0` 共含 **`34`** 个不可约原语，严格组织为 **4 个正交簇**：

| 簇 ID | 簇名 | 计数 | 原语列表 | 对齐基准 |
| :--- | :--- | :---: | :--- | :--- |
| **`C1_he`** | **合 · 结构组合与精化算子** | `11` | `不 而 或 凡 之 者 以 同 分 迭 量` | `82eaf163` `structural_relators`、`Wall 3 (K_1..K_5)`、`MinGen11`；彻底废除旧式对象中心分类标签 |
| **`C2_dong`** | **动 · 四柱极小过程原语与流中坐标** | `14` | `体 际 观 使 储 耗 补 合 化 展` + `此 彼 今 己` | 一动生四柱：`一动(体/际) → P1(观/使; 盲=宏) · P2(储/耗/补; 存=宏) · P3(合; 阻/和=宏) · P4(化/展; 开=宏)` + `G4` 流中四坐标 |
| **`C3_mingque`** | **明缺 · 一等自反三分与指导原语** | `5` | `定 境 略 缺 探` | `(Preserved=定 | SafelyOmitted=略 | NeedsGuidance=缺)` + 作用域 `境` + 探针 `探`（`锁/定` 统一归 `定`） |
| **`C4_shoujie`** | **守界 · 二不推、分层与读隔闸门** | `4` | `验 愿 称 读` | `K_6a`（`验 ⊭`, `S2`）、`K_6b`（`独 ⊭`, `S3`, `lean_anchors=[]`）、`K_6c`（`称[n]`, Wall 4）、`U`（`读`, 隔离非导入） |

### 2.1 四簇逐元非冗余与 Padoa 分离见证

1. **簇一 `合`（11 元）：**
   - `不`（`K_1.Not`, `G0`）：`core_not_independent`（`Bool.not` vs `const true`）；收缩 `非/无/莫/否(via 不然则)`。
   - `而`（`K_3.Meet`, `G0`）：`core_and_independent` 与 `wall3_k3_prod_sym_independent`（`&&` vs `||` 及双载体积）；收缩 `且/与/并/亦/互/相_sym/虽/然`。
   - `或`（`K_3.Join`, `G0`）：在零公理构造性 `Init`（无排中律 `LEM`）中，`P ∨ Q` 不可由 `¬, ∧, Π, =` 定义（2-世界 Kripke 模型分离）。
   - `凡`（`K_1.Pi`, `G0`）：`core_forall_independent`（`∀` vs `∃`）与 `wall3_k1_app_pi_independent`；非依值箭号 `则/乃/故_S1` 作为 `凡(_:A), B` 收缩。
   - `之`（`K_2.Refine`, `G3`）：`wall3_k2_sigma_refine_independent`（单载体子型 `A ▷ B` 不可由 `K_1/K_3` 替代，`蜂蜜 ≠ 蜜蜂`）。
   - `者`（`K_1.Lam`, `G0`）：`core_zhe_independent`，动态角色绑定与载体提取（统摄 `所/能/函/有`）。
   - `以`（`K_1.App`, `G0`）：`wall3_k1_app_pi_independent`（`fun f x => f x` vs 常值坍缩），收缩 `于/从/由/至/在/为_role/施/令(Let)`。
   - `同`（`G0.Eq`, `G0`）：`core_eq_independent`（`==` vs 全关系 `const true`）。
   - `分`（`K_4.Quot`, `G3`）：`core_factor_independent` 与 `wall3_k4_quotient_fiber_independent`（精细商 `Prod.fst` vs 平凡商）。
   - `迭`（`K_5.Fix`, `G1`）：`wall3_k5_fixpoint_independent` 与 `core_reach_independent`（无界 `Lfp/Gfp` vs 单步极限）；收缩 `及/递/循/环/复/续/叠词(AA)`。
   - `量`（`G2.Measure`, `G2`）：`core_measure_independent`（Presburger 加法阈值计数 vs 存在见证），不含乘法公理；收缩基数词与序阶比较 `序/距/率`。

2. **簇二 `动`（14 元，含四柱极小动基与流中四坐标）：**
   - `体`（载体 `Carrier / Obj(dyn)`）：引入动力学边界载体域，不可还原为纯命题算子。
   - `际`（一步关系 `R : α → α → Prop`）：`core_step_independent` 证明其独立于静态 `G0` 算子。
   - `观`（`P1` 被动观测 `obs : S → O`）：`merged_reads_alike`，诱导商纤维；而 **`盲`** 作为派生宏 `有 x y, 同(观 x, 观 y) 而 P x 而 不(P y)` 导出，不占原语名额。
   - `使`（`P1` 主动干预 `do : Act → S → S`）：Pearl Rung-2 干预严格独立于被动观测 `观`（Rung-1）。
   - `储`、`耗`、`补`（`P2` 开放耗散三元 `storage, draw, supply`）：在 `DissipativeOpen` 方程 `储 x' + 补 ≤ 储 x + 耗` 中三者互为独立变量（固定其余二者、改变任一即可翻转 `neutral_pair_invariant` vs `falls_end`）。而 **`存`** 作为派生宏 `迭_Gfp(储 ≥ 限 而 凡后继步维持)` 导出，实现减法折叠。
   - `合`（`P3` 跨界通道粘合 `⊗_∂`）：区别于静态布尔积 `而`（`A × B`），`合` 耦合跨边界交互反馈，产生 `total_refutes_crossed_relations`；由此导出派生宏 **`阻`**（局部皆安而全局不合）与 **`和`**（异质组件共生而不流 `不(同) 而 存(合)`）。
   - `化`（`P4` 跨载体态射 `f : A → B`）：突破单载体 `际 : α → α → Prop` 局限。
   - `展`（`P4` 载体展开与升维 `Unfolds : α ↪ α'`）：由 `Diagonal.gap_unsaid` 驱动，闭载体算子无法内生升维；派生宏 **`开`**（`展 而不闭`）。
   - `此`、`彼`、`今`、`己`（`G4` 流中四坐标）：`此`（焦点立场 `core_indexical_independent`）、`彼`（他者立场，在 `≥3` 主体模型中不能由 `此` 推出）、`今`（当下时间坐标 `t = now`，与空间/主体正交，收纳 `当@今`）、`己`（反身主体坐标 `self`，因主体 `己` 可观测外部 `此 ≠ 己` 而独立）。

3. **簇三 `明缺`（5 元）：**
   - `定`（`Preserved`，别名 `锁`）、`境`（`Scope σ`）、`略`（`SafelyOmitted`）、`缺`（`NeedsGuidance / OPEN_LOCUS`）、`探`（`Query`）。`定 / 略 / 缺` 三态在三分塌缩定理（§4.3）下互不可约；`境` 为可变适用域框，独立于静态商映射 `分`；`探` 为单调消解 `缺` 的主动动作，独立于静态孔洞 `缺` 与被动观测 `观`。

4. **簇四 `守界`（4 元）：**
   - `验`（`K_6a` / `S2` 有限前缀监护，`wall3_k6a_fw1_gate_independent`）；
   - `愿`（`K_6b` / `S3` `∅_dyn` 规范立向，`wall3_k6b_fw2_gate_independent`，**硬锁 `lean_anchors = []`**，`独` 为其不可推元定理，保持 `生[S3]`、`义[S3]` 零锚点）；
   - `称`（`K_6c` / Wall 4 `称[n]` 严格降层引用，`wall3_k6c_wall4_gate_independent`）；
   - `读`（`U` / `界读` 隔离阅读层，`join(U, non-U) = none`，无法在 `{S1 ≤ S2 ≤ S3}` 单调格内表达，**硬锁 `lean_anchors = []`**）。

### 2.2 既有体系向 `Basis (B_0) -> Macro -> OpenAnchor` 的精确收缩映射

1. **`daoli-kernel` 7 个 μCIC 构造子：** `Sort(Level) → 体 + 称`、`Var → 者`、`Const → 宏/开放锚点（带 验/愿/读 污点）`、`Pi → 凡`、`Lam → 者`、`App → 以`、`Let → Macro(以(者, val))`。
2. **`Wall 3` 8 个正交生成元：** `K_1 → {凡,者,以,不}`、`K_2 → 之`、`K_3 → {而,或}`、`K_4 → {分,境}`、`K_5 → 迭`、`K_6a → 验`、`K_6b → 愿`、`K_6c → 称`。
3. **`MinGen11 + 2 OpenSlot`：** `不/凡/同/者/际/分/量/此/称` 各自直映 `B_0`；`且 → 而`、`及 → Macro(迭, 际, 同)`、`宜 → Macro(愿, 境)[S3]`、`OpenSlot.乘 → OpenAnchor(乘法, host_lean_only)`。
4. **`Tier B0`（`化反成坏体用立`）：** `化/体` 直映 `B_0`；`反 → Macro(不,同,化)`、`成 → Macro(合,迭,体)`、`坏 → Macro(不,合,体)`、`用 → Macro(以,体,观) | 验(S2)`、`立 → Macro(凡,观,定)`。
5. **`30` 词根与 `431` 闭合词表全量收缩（详见 `basis_table.json`）：**
   - `30` 词根中 `10` 个直映 `B_0`（`际/合/同/分/量/储/耗/补` `8` 个属 `S1` + `验` `1` 个属 `S2` + `读` `1` 个属 `U`），`14` 个收缩为 `Macro`，`6` 个归 `OpenAnchor`（含 `S1` 域桩 `正/距/率/熵` 与 **`S3` 零锚点 `生/义`**，`10+14+6=30`）。
   - `431` 闭合词表（`162` 底词 + `30` 词根 + `239` 衍生词）实现 `431/431` 零遗漏覆盖：`Basis=31`、`Macro=331`、`OpenAnchor=68`、`UnmappedYet=1`（`如`）；`B_0` 中仅 `["境", "称", "缺"]` `3` 字居于旧 `431` 闭合词表之外（`称` 来自 `OpenSlot.称` / 18 句法头，`境` 与 `缺` 为 `WFB1` 簇三新晋一等原语）。

---

## 3. 12 个典型域词与歧义结构向 `B_0` 展开示例

（完整机器可读记录见 [`basis_table.json#macro_expansions`](basis_table.json)）：

1. **`抓则稳`（结构欠规约）：** `以(使, 抓) · 凡(则) · 以(定, 存) · 缺(抓之体) · 缺(动之余)` —— 绝不放行为 `INTACT`，必须产出 `NeedsGuidance`。
2. **`盲`（`P1` 纤维分裂）：** `有 x y, 同(观 x, 观 y) 而 P x 而 不(P y)`。
3. **`存`（`P2` 最大守卫核）：** `迭_Gfp(者 s, 储 s ≥ 限 而 凡 s', 际 s s' → 储 s' + 补 ≥ 耗)`。
4. **`阻`（`P3` 粘合阻障）：** `(凡 i, 局安(分 i)) 而 不(可合(合_i c_i))`。
5. **`和`（`P3` 和而不流）：** `不(同(c_1, c_2)) 而 存(合(c_1, c_2))`。
6. **`蜂蜜` vs `蜜蜂`（`C1` 非对称精化）：** `蜂 之 蜜 ≠ 蜜 之 蜂`（`K_2` 保头非交换）。
7. **`爱情[S1]` vs `爱情[S3]`（`C2` FW2 隔离）：** `非占(合(此, 彼)) 之 情`（`S1`）vs `愿 以 (非占 之 情)`（`S3`, `lean_anchors=[]`）。
8. **`生生[∅_dyn]`（`C7` 迭代保污点）：** `愿(迭_Gfp(展(向〔生〕)))`（`S3`, `lean_anchors=[]`）。
9. **`储耗`（`C6` 耗散平衡）：** `凡 x x', 际 x x' → 储 x' + 补 ≤ 储 x + 耗`。
10. **`否则`（`P1-12` 闭词归约）：** `不 + 然 + 则 := 凡(_ : 不(P)), Q`（零词汇外逸 `否`）。
11. **`假如`（Rule 2 保留未知）：** `unmapped_yet_frame(假, 如[OPEN_LOCUS])`（路由至 `缺`）。
12. **`东西`（`T1–T4` `idiom_drift` 原子绑定）：** `Term.Const(器物载体)`，强拆 `东之西` 触发 `E_IDIOM_SPLIT`。

---

## 4. Phase 1 形式化定理蓝图（`DaoliGrammar/FiniteBasisRefinement.lean` · `0` 公理 `Init`-only）

Phase 1 将在 `DaoliGrammar/FiniteBasisRefinement.lean`（严守 `import Init` + `Becoming.Kernel.*`、`0` 公理 `[]`、`0` `sorry`、`EXACT_LEAN=0` 解锁后入队）中形式化以下 **5 组缺失定理**：

### 定理组 1：`BasisSpanningAndBoundary`（基底生成、语义迁移、原子无关性与开放边界）
- **核心构造：** `inductive Basis34`（34 元原语）、极小 6 构造子 `Basis34` 索引项语言 `inductive B0Term`（零重复布尔构造子）、`def evalB0`、`def evalB0Rel`、非平凡元数/角色校验 `def SpanB0`（`spanB0_rejects_ill_typed_arity` 拒收错元应用）。
- **目标定理：**
  1. `b0_spans_wall3_and_mingen11` + `translateWall3AST_preserves_evalWall3`：`K_1..K_6c`、`MinGen11` 与 `daoli-kernel` 7 构造子均在 `SpanB0` 内有构造性翻译，且对任一兼容模型 `Wall3Compatible I` 严格保持 `evalWall3` 语义无损；
  2. `b0_pairwise_padoa_minimal`：在统一 `ParamIndep` 模板下证明 34 个自由 `Basis34` 原子的语法无关性（atom-level freeness）及 4 簇间独立性，并将 `Wall 3` 全部 8 个正交生成元（`K_1..K_6c`）的语义 Padoa 分离见证直接迁移至 `B0Term` + `evalB0Rel`（逐原语完整语义见证留待 Phase 2）；
  3. `b0_open_world_incompleteness_boundary`：直连 `Becoming.Kernel.Diagonal.gap_unsaid` 与 `Firewall 1`，证明任何有限基底无法封闭自指真理谓词（Wall 4）也无法由有限样本签发永恒安全证书（`验 ⊭`）。

### 定理组 2：`SituationRefinementLattice`（组合情境精化格与联合作用域必要性）
- **核心构造：** `def SitSet (α : Type u) := α → Prop`、`def sitRefine (S₁ S₂ : SitSet α) := fun x => S₁ x ∧ S₂ x`（`S₁ ⊓ S₂`）、`def Narrower (S₁ S₂ : SitSet α) := ∀ x, S₁ x → S₂ x`（`S₁ ⊑ S₂`）、`def FalseSpecificity (S₁ S₂ : SitSet α) := ∀ x, ¬ sitRefine S₁ S₂ x`。
- **目标定理：**
  1. `refine_narrower_left` / `refine_narrower_right` / `refine_greatest_lower_bound`：`⊓` 构成满足交换、结合、幂等的半格精化；
  2. `false_specificity_detects_empty_meet`：显式有限见证展示过约束交集坍缩为空集 `⊥`；
  3. `no_emergent_split_under_shared_scope` 与 `composition_requires_scope_join`：共享同一精确观察 `obs` 时 `⊓` 绝不涌现分裂；而分别在单通道 `obsFirstChan` / `obsSecondChan` 上精确的子句 `c₁, c₂`，其组合 `c₁ ⊓ c₂` 会劈裂任一单通道投影证书（直连 `Becoming.Kernel.Modal.agree_refutes_closed_cert`），必须升级为乘积联合作用域 `(obs₁, obs₂)`。

### 定理组 3：`TriPartitionNecessity`（三分必要性与双墙塌缩）
- **核心构造：** `inductive TriState | preserved | safelyOmitted | needsGuidance`（`定 | 略 | 缺`）；`def SoundState obs P`（要求 `.safelyOmitted` 必具 `FiberConstInScope obs P`）；`def trackedDimCount`；`structure CollapseMap`（任意向二值 `Keep | Drop` 的映射）。
- **目标定理：**
  1. `binary_collapse_loses_soundness_compression_or_certainty`：任何将 `TriState` 压入二值 `{Keep, Drop}` 的静态编码必然混淆两个不同认知态，至少失守其一：稳健性（`定=drop` 或 `缺=drop`）、有效情境压缩（`略=keep`）或 `定/缺` 确定性区分（`定=缺`，如 `(keep, drop, keep)`）；
  2. `fiberSplit_refutes_sound_safelyOmitted` 与 `underspecified_known_glyphs_require_guidance`：构造 `抓则稳` 有限反例模型（固定扶手 vs 活鸟不可撤回），证明由 `FiberSplitInScope` 任何稳健的非 `preserved` 判定必输出 `TriState.needsGuidance`，绝不可能是 `safelyOmitted`。

### 定理组 4：`SituationShiftInvalidation`（情境迁移失效门与单调指导消解）
- **核心构造：** `structure ScopeGuard`（绑定条件 $c$、基线观察 `baseObs`，且仅在 `state = .safelyOmitted` 时要求 `FiberConstInScope`，使带分裂的 `缺` 守卫可合法表出）；`def revalidateOnShift`；`def TriOrder`（`needsGuidance ≤ preserved / safelyOmitted`）与 `def applyProbe`（`探`）。
- **目标定理：**
  1. `situation_shift_elevates_omitted_to_guidance`：若在 $\sigma$ 下成立 `SafelyOmitted` 守卫，但迁移后的情境 $\sigma'$ 缺不变性见证或触发 `FiberSplitInScope`（非平凡双通道见证 `zhuaHabitatObs` $\to$ `zhuaReversibilityObs`），则 `revalidateOnShift` 严格升格为 `.needsGuidance`（严禁保留旧省略缓存）；
  2. `monotone_guidance_resolution_respects_fw1`：证明 `TriOrder st (applyProbe st out)` 序理论单调性，并将 concrete `applyProbe` 前缀轨迹 `probePrefixTrace T` 直接连至 `Firewall 1`（对未观测前缀严格维持 `MonitorVerdict.undecided` / `NEVER_CERTIFIED_BY_FINITE_LOGS`）。

### 定理组 5：`AtomicRoutingSoundness`（`unmapped_yet` 与 `idiom_drift` 抽象路由规格及 `独 ⊭`）
- **核心构造：** `inductive LexRouting | compositional | atomicIdiom (calibrated : Bool) | openLocus`；`def routeToken`；`def routingToTriState`；`def splitCompositeToken`（本组给出路由器抽象规格引理，非 Python 词库实现可靠性）。
- **目标定理：**
  1. `unmapped_yet_routes_strictly_to_open_locus`：对 `unmapped_yet` 词元（`如`）路由恒为 `openLocus`（`TriState.needsGuidance`），绝不返回 `safelyOmitted` 或 `preserved`；
  2. `idiom_drift_atomic_rejects_compositional_split` 与 `exemplar_tokens_routing_spec`：满足 `T1–T4` 漂移判据的复合词（`东西`、`马上`、约数 `左右`）走 `atomicIdiom calibrated`（未校准 `false -> needsGuidance`、已校准 `true -> preserved`），对强行施加 `之`/`而` 分拆返回 `E_IDIOM_SPLIT`；且 `b0_dynamics_never_entails_s3_stance` 在非平凡 `S1/S2`-clean `B0Term × SitSet` 律上证成 `独 ⊭`。

---

## 5. 《文之基底自述》

以下正文**严格仅使用 `B_0` 中的 `34` 个原语与标点符号书写**，零基底外汉字混入；各句形式义与对照解析见紧接其后的结构对照表。

```wen-b0
体之际，以观、以使、以化而展。
凡此而彼、今而己，合之境，分以观。
凡体之储，以补而耗；迭际而量定。
观同而不分，合或不同；凡此之不合，缺以探之。
凡境之分者，定而不略；境之同者，以境而略；境之化者，略化缺，缺以探之。
凡不观、不探、不合者，定以缺；以探化缺，或定或略，以验而分。
凡验，以今观而分之；今之验，不化凡定。
凡愿，不以体、不以验而合；称以分之，读不合此。
```

### 《文之基底自述》结构对照表

| 句序 | `B_0` 原文 | 结构义与对应原理 |
| :-: | :--- | :--- |
| 1 | `体之际，以观、以使、以化而展。` | **一动展开：** 载体（`体`）间之一步因果关联（`际`），通过被动观测（`观`）、主动干预（`使`）与跨载体转换（`化`）而不断升维展开（`展`）。 |
| 2 | `凡此而彼、今而己，合之境，分以观。` | **流中坐标与商观测：** 凡焦点（`此`）、他者（`彼`）、当下（`今`）与自身（`己`），必于情境框（`境`）中跨界粘合（`合`），并依等价切分（`分`）来观测（`观`）。 |
| 3 | `凡体之储，以补而耗；迭际而量定。` | **P2 存耗平衡：** 凡载体储备（`储`）经外源补给（`补`）而受步耗（`耗`）；沿递归步进（`迭际`）守住定量边界（`量定`）。 |
| 4 | `观同而不分，合或不同；凡此之不合，缺以探之。` | **P1 盲区与 P3 阻障：** 观测相同却实未分辨（`盲`）或跨界粘合产生冲突（`阻`），凡此类不合之处，均显式标为待指导缺口（`缺`）并施以探询（`探`）。 |
| 5 | `凡境之分者，定而不略；境之同者，以境而略；境之化者，略化缺，缺以探之。` | **三分系统与境移失效：** 凡在当前情境下造成纤维分裂者锁定保留（`定`）而不省略；纤维常值者依当前情境框安全省略（`略`）；一旦情境改变（`境之化者`），原省略立即失效转为待指导缺口（`略化缺`），重新探询。 |
| 6 | `凡不观、不探、不合者，定以缺；以探化缺，或定或略，以验而分。` | **欠规约与单调消解：** 凡未经观测、未经探询或结构未闭合的欠规约项（含 `抓则稳` 与 `如`），一律固定标为缺口（`缺`）；通过指导探询单调消解为保留（`定`）或省略（`略`），并由经验检核（`验`）分辨。 |
| 7 | `凡验，以今观而分之；今之验，不化凡定。` | **模世之界（`验 ⊭`）：** 凡经验检验仅基于当下有限观测做分辨；当下的有限通过永不能普遍化为永恒锁定（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。 |
| 8 | `凡愿，不以体、不以验而合；称以分之，读不合此。` | **律义之界（`独 ⊭`）、分层（`称`）与读隔（`U`）：** 规范立向（`愿`）不从物理载体（`体`）与经验规律（`验`）中合取推得；通过分层引用（`称`）严格区分元语言层级，而孤立阅读层（`读`）绝不混入当前形式链。 |
