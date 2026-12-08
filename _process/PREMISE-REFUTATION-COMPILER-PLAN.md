# 前提与反驳编译器 × 最高信息密度「文」语言：收敛施工总纲（v2.1）

> **历史阶段计划/快照（非现行指令，2026-12-06 标注）：** 本文件保留作过程溯源与历史链接锚点，不代表当前方向或活跃约束。现行原则、方向与实时任务请看 [`AGENTS.md`](../AGENTS.md)、[`DIRECTION.md`](DIRECTION.md) 与 [协同看板](BECOMING-WORKBOARD.md)。

# Premise & Refutation Compiler & Highest-Information-Density Formal Language — Converged Specification (v2.1)

> **状态**：Phase 0 收敛冻结版 `v2.1`（2026-12-03，`Primer v1` 与 `20+5+5` 黄金/盲测基准已根据实证挑战修补并冻结；严格遵守 Rule 7 纯本地运行）  
> **实施触发门禁**：`HC-TRAIN-1`（`c8b4ba473f`）与 `HC-TRAIN-2`（`4e815f96ca`，含 `PP1/2/4`, `MC4+MC5`, `SF1/2`, `DL6`）已于本地 `main` 合流；当前由 `HC-TRAIN-3`（`47a9e2a19c`，`JD1 + PP5 (Paper 8) + JD2`）持有 `head`。待 `HC-TRAIN-3` 合流稳态后，[`PRC1`](BECOMING-WORKBOARD.md)（`order: 123`，按队列归属 `HC-TRAIN-4` 随 `OF1–OF6`、`EA1` 依次合流）通过 `python3 -B tools/machine/worktree.py new ... --lake` 在独立 APFS CoW worktree 启动 Phase 1–3 与 Phase 4A/4B 实施，绝不重翻 605 个历史 Lean 模块。  
> **来源锚点**：[Ren 2026-12-03 原话记录（Messages 1–8）](../sources/15-codex-theory-conversations/2026-12-03-premise-refutation-compiler-and-high-density-language.md) · [Native Glyph×Math Kernel 原话](../sources/15-codex-theory-conversations/2026-12-03-native-glyph-math-kernel.md) · [Not All Written Wisdom Is Real Wisdom](../sources/15-codex-theory-conversations/2026-12-01-not-all-written-wisdom-is-real-wisdom.md) · [MultiLevelCodes 原话](../sources/15-codex-theory-conversations/2026-12-03-multilevel-optimal-symbol-kernel.md)  
> **纪律约束**：严格遵守 [AGENTS.md](../AGENTS.md) 全部规则（Rule 1 先证后言、Rule 2 经验谦逊、Rule 4 单源不重复、Rule 6 协同隔离、Rule 7 纯本地绝不外推）。

---

## 一、完整的概念理解（我们究竟在造什么）

### 1.1 历史回望：为什么 2026 年 5 月的「文 / 字文」编译器会卡住

2026 年 5 月的早期尝试（[wen-handoff.md](../sources/08-jian-wen-language/downloads-2026-05/wen-handoff.md)、[ziwen-spec.md](../sources/07-shengsheng-buxi/ssbx-repo/ziwen-spec.md)、[ssbx-repo/README.md](../sources/07-shengsheng-buxi/ssbx-repo/README.md)，归档复盘见 [jian-and-wenyan-as-formal-language crosswalk](../theories/becoming/results/atlas/crosswalk/jian-and-wenyan-as-formal-language.md)）指向了一个极深的直觉——**「代码可以同时是哲学与规律论述，因为能跑、能检」**——但当时四块地基尚未打穿：

1. **把特定载体当成了通用定律**：当时试图用 `R₀..R₈`（$\mathbb{F}_2^n$ / 六十四卦 / `Cell256`）和 9 个古文虚词（历史 `Claim Z` 提法，现重定为域无关结构/关系算子）承托一切形式系统（`Claim Z`）。今天 `Core Kernel I`（`Becoming.Kernel.*`）、`Core Kernel II`（`OperationalSpace`）与 `«码易律不异»` 已经证明：不变的是关系、商盲、耗散、对角与竞争时钟结构，而不是某一种有限载体或某套特定字符。
2. **缺少两道防火墙**：当时希望类型系统直接把「格物先于诚意」或「仁义礼智信」编译成必真定理。今天我们已严格证明 **Firewall 1（`«窗验不证全»` / Rule 2）** 与 **Firewall 2（`«独不推义»` / `ParamIndep`）**——任何纯形式编译器既不能从有限运行发永恒绿灯，也不能从无价值前提的纯动力学推导出规范“应当”。
3. **把「读法」混同为「证明」**：[第六章 06-CLASSICAL-TEXTS.md](../theories/becoming/chapters/06-CLASSICAL-TEXTS.md) 对近四千条古文语料的逐句审计表明，自然语言到形式命题之间必然隔着一层建模与定域选择；证明核验证的是*给定读法下的推导*，不是原文无条件为真。
4. **从零重复造编译器前端而脱离证明核**：`ziwen-spec.md` 用 775 行写词法/缩进/归一化却将 IR 与 Lean 形式化划出范围，最终与真实定理证明脱节。

### 1.2 范式翻转：从「竹简时代」到「计算机时代」

> *「文是为写在竹签上设计的，我们可是有计算机。」*

- **竹简时代**是一维、昂贵、单字符集的物理媒介，迫使古文把概念、逻辑连接、变量占位、句法角色全部挤压进同一组汉字里，把消歧成本转嫁给读者的长期训练先验，而且竹简只能静态断言，无法执行、无法自动寻反例、无法实时证伪。
- **计算机时代**彻底重写了语言设计公理，赋予我们四项竹简不可能拥有的能力：
  1. **多通道正交字符集**：让结构概念、数学逻辑算子、绑定变量、阈值/策略参数各占一条视觉正交通道，一眼看穿整棵语法树，彻底终结“一字多职”的被动歧义；
  2. **编译期结构防火墙**：把 Stratum 1（纯机制）、Stratum 2（经验与条件工具工程）、Stratum 3（开放价值承诺）及 `[U]`（非可信读法）直接写进类型与污点系统；
  3. **一源多视图无损投影**：以脚本中立的带类型 AST / IR 为唯一事实源，同时无损投影为最高信息密度的四通道「文」、国际通用 `EN ASCII` / Lean 视图、以及交互式图/证明目标视图；
  4. **活执行 + 即时反驳 + 实时经验探针**：同一份定义既能被证明、又能被自动寻反例击穿并导出 `0`-axiom Lean `Fin n` 见证、又能编译执行推演（`行`）、还能直接降维成挂载在真实系统或 AI 管线上的证伪监控器（`监`）。

### 1.3 长期立意：造一门「更好地代替 Lean 的最高信息密度语言」——精确拆解

| Lean 的两副面孔 | 它的真正角色 | 我们的定位与策略 |
|---|---|---|
| **面孔 A：底层可信证明核**（数千行 CIC 类型检查器） | 国际数学界与形式化社区公认的无守卫裁判（`公`），本质上是**“证明世界的 LLVM / 字节码验真机”** | **绝不轻率从零重写，绝不放弃其公信力。** 在 Phase 1–3 编译到 Lean 4（`v4.30.0-rc2`）的 `0` 公理内核之上，直接继承全库 27,874+ 条已证定理 |
| **面孔 B：表层思考、书写、反驳、执行与部署语言** | 人类与 AI 日常构思理论、写系统、查漏洞、跑实验、落工程的媒介 | **这正是我们要超越并替代的层面！** 解决英文标识符冗长、学科范式污染、无原生四盾/两道防火墙、无自动非退化见证与最小反例搜索、无 `读` 层防洗白护栏、无统一 `行/监` 语义等痛点 |

**Optimal Effective Information Density（最高有效信息密度）的帕累托公式**：
$$\text{高拓扑语义密度（零英文范式噪声）} \;\times\; \text{作用域零歧义与低启蒙成本} \;\times\; \text{编译期内置四盾防伪} \;\times\; \text{一源覆盖证/驳/行/监} \;\times\; \text{新数学零摩擦扩展}$$

### 1.4 内核机制的翻转：从「真道确证器」到「前提与反驳编译器」

`DL6` 已证明 **`«四盾判真伪»`**（`«无实皆可推»` 空前提坍塌、`«自指无全言»` 对角不完备、`«窗验不证全»` 有限窗不证永恒、`«独不推义»` 机制不推价值）。因此编译器核心工作不是替文字背书“这是真道”，而是强迫任何命题与系统交出四张底牌：
1. **逼出全部隐含前提与层级归属**（`[S1]` / `[S2]` / `[S2@V]` / `[S3]` / `[U]`）；
2. **目标 B（自动见证与最小反例）**：先检非退化见证与前提消融，再在有限核内寻找反例并导出可机检 Lean 4 `0`-axiom `Fin n` 见证（永不输出 `VALID`）；
3. **目标 A（Lean 4 `0`-axiom 核证明与定域）**：编译至冻结的 `CompilerTarget.lean` 公共门面（`0 sorry`、核心 `0` 公理 `[]`），输出普遍证明、缺失前提定域、机检反例定理或 `独不推义` Firewall 2 阻断；
4. **原生执行（`行`）与目标 C（`监` / Rule 2 现实证伪探针）**：统一步进语义执行轨迹推演，并通过显式 `映[obs] obs : S → Obs` 降维至 [tools/daoli.py](../tools/daoli.py)（禁止静默 `ARCH_ENFORCED`）。

---

## 二、收敛后的工程架构与跨层硬契约（v2.1）

本节冻结 Phase 0 全部 5 项微雕课题与 6 项跨层整合缺口，并在 `lean +leanprover/lean4:v4.30.0-rc2` 实测探针上消除了 8 类翻译/类型陷阱与 `Fin n` `propext` 泄漏。

### 2.1 四通道正交规范、`307` 词表物理隔离与 `DL6 / JD1` 同形字消歧

#### A. 四通道正交分工与词表边界
1. **通道 ①（结构原语与关键字）**：极简汉字，在**句法槽位与 AST 节点 ID 空间**（而非原始汉字字符集）严格切分两个不相交命名空间：
   - **编译器表层关键字集合** `K_surface = {系, 耦, 映, 律, 测, 愿, 行, 监, 读, 策}`：仅以命令/构造槽位节点 ID（`cmd:*`，如 `cmd:读`、`cmd:律`）存于表层词法器、Typed IR、`CompilerTarget.lean` 门面与独立 `Daoli.DSL`。
   - **`307` 封闭内核词表**（`theories/becoming/results/data/daoli-glyph-dag.json`：`30` 根 + `203` 派生 + `74` 严格胶水 = **`307`**：其中作为原始汉字，`6/10` 个表层字亦在 `307` 内——`律/读` 为 `root:map`、`耦/测` 为 `derived:map`、`策` 为 `derived:construction`、`愿` 为 `derived:orientation`（且属 `STRATUM3_GLYPHS`），其余 `4/10` 个字 `系/映/行/监` 在 `307` 中为 OOV）：**保持 `Δ|ROOTS|=0, Δ|GLYPHS|=0` 零改动**；表层 `cmd:读`（非可信解释块）与内核 `glyph:读`（观测坐标）在**句法槽位 / AST ID 空间**严格不相交（`cmd:* ∩ glyph:* = ∅`），确保 `DaoliNative*` 的 `0 OOV` 与 `392` 恒定签名不受任何破坏。
   - **词法 Firewall 2 护栏**：禁止把 `STRATUM3_GLYPHS ∪ {道, 善, 仁, 义}` 用作**新的无限定 `[S1]` 机制原语**；同时保留完整限定名 `«见道».«道»` 与 `307` `root:map` 抽象结果槽位变量 `«义» : D → V → Prop`（用于 `«独不推义»` / `ParamIndep.cannot_entail_dep`）。
   - **枚举字面量**：统一带点前缀（如 `.hub / .good / .trap_in / .collapsed` 或 `.稳 / .危 / .崩`），永不与通道 ① 算子碰撞。
2. **通道 ②（逻辑、集合与显式尺度算子）**：`∀ ∃ → ↔ ∧ ∨ ¬ = ≠ ≤ < + - · ∘ ↦ ∈ ⊆ ∅ ℕ ℤ ℚ ℝ` 及显式下标尺度算子 `+[M]`、`≤[M]`、`零[M]`（`M.zero`）。
3. **通道 ③（载体、关系与绑定变量）**：大写 `S U A D V R P C M X Y` = 载体/关系/谓词/尺度；小写 `x y s u t a d v` = 态与局部绑定变量。**同一作用域严禁单字母多义复用**。
4. **通道 ④（阈值、窗口、策略与分布参数）**：希腊字母 `δ ε θ τ κ λ π σ φ ω`，**同一作用域严格唯一绑定**（如禁止 `π` 同块既作策略又作投影）。

#### B. Canonical Disambiguation Table（`Daoli.Target` / `Daoli.EN.Target` 单一作用域）

解决 `DL6` (`Daoli.Native`) 与 `JD1` (`«见道»`) 联立打开时的 7 处实测歧义与优先级反转陷阱：

| 冲突来源 | 历史歧义形式 | 收敛标准写法（`文`） | 标准 `EN ASCII` | 标准 Lean 4 目标（`Becoming.*` / `CompilerTarget`） | 迁移与消歧硬规则 |
|---|---|---|---|---|---|
| `DL6` vs `JD1` | `同[R]` vs `同[L]` | `同[R] u₁ u₂`（二元关系）<br>`界同[L] s t`（语境等价） | `agree[R](u1, u2)`<br>`ctx_eq[L](s, t)` | `Daoli.Target.agree R u₁ u₂` (`R u₁ u₂`)<br>`Becoming.Kernel.Modal.ContextEq L s t` | 废弃 `JD1` `同[L]`；按**已解析声明 ID** 迁移（严禁文本正则替换）。 |
| `DL6` vs `JD1` | `拟确[L, q]` vs `通[q, L]` | `拟确[L, q]` | `exact_summary[L, q]` | `Becoming.Kernel.Modal.ExactSummary L q` | IR 存储命名字段 `{live: L, summary: q}`；导入旧 `通[q, L]` 时一次性交换参数次序 `(q, L) → (L, q)`。 |
| `JD1` vs Ch.② | `承[R] P x` | `□[R] P x` | `box[R](P, x)` | `Becoming.Kernel.Modal.Box R P x` (`∀ y, R x y → P y`) | 仅在旧 `JD1` 输入保留 `承[R]` 别名；Primer 明示死端（dead-end）空真性质。 |
| `DL6` vs `JD1` | `核[F] x` vs `核[F]` | `核[F] x`（谓词版自动 η 展开） | `gfp[F](x)` | `Becoming.Kernel.Modal.Gfp F x` | AST 中将无参 `核[F]` 规范化为 `fun x => 核[F] x`。 |
| `JD1` 优先级反转 | `前[H] ⊩ C` | `前[H₁; H₂; ...] ⊩ (C)` | `pre[H1; H2; ...] \|- (C)` | 有序依值 telescope：`∀ (h₁ : H₁) (h₂ : H₂ h₁), C`（`前[] ⊩ (C) := C`） | **修复 Lean 实测优先级 bug**：`JD1` 原 `scoped notation:25` 会把 `前[H] ⊩ P ↔ Q` 错解析为 `(H → P) ↔ Q`（`↔` 优先级为 `20 < 25`）。改为绑定松于 `↔`（`term:10`）且规范打印对复合 `(C)` 强制加括号；回归固定夹具 `前[False] ⊩ (True ↔ False)`。 |
| `JD1` 记录域 vs 命令 | `映`, `行` | 顶层命令头 `映[...]` / `行 ...` | `map[...]` / `run ...` | 记录域 `.«映»` / `.«行»`（`.isoMap` / `.act`）保持不变 | 解析器仅在顶层声明头识别 `映/行` 关键字；`映[obs] obs` 中 `[obs]` 为 tag 词元，绑定名 `obs` 保持自由。 |
| `0[M]` 解析冲突 | `0[M]` | `零[M]` | `zero[M]` | `M.zero` | Lean 4 拒绝 `"0["`（`invalid atom`）并把 `0[M]` 解析为 `GetElem` 索引；仅允许 `文` 词法器在输入期把 `0[M]` 立即归一为 `M.zero`，规范打印恒为 `零[M]` / `zero[M]`。 |

**强化双向往返不变式（AST α-等价）**：
取代脆弱的字符串往返，Phase 3 强制校验解析→打印→再解析在类型化 AST 语义下保持 α-等价（包含已解析声明 ID、绑定顺序/种类、`scale_id`、`map_kind`、`Allowed`、`V_set` 污点集合、`读` 溯源）：
```text
resolve(parse文(print文(A)), Γ)       ≡α A
resolve(parseASCII(printASCII(A)), Γ) ≡α A
```
在确定性规范打印器下，该不变式自动蕴含 `toASCII(to文(AST)) == toASCII(AST)`。

---

### 2.2 最小正交语言核与 Topic 2：`耦 / 映` 及多态 `OrderedScale`

顶层正交构造收敛为 **`系 / 耦 / 映 / 律 / 测 / 愿 / 行(监)`（6 可信构造）+ `读`（1 非可信解释层）**：

1. **`系`（System）**：抽象参数化系统或具体有限可执行系统（携带显式载体与 `scale_sort`）。
2. **`耦`（Composition · `CompilerTarget.lean` `0` 公理）**：
   - 底层 `Becoming.Kernel.DissipativeOpen.Network.pooled` 输出类型为 `X₁ × X₂` 而非 `Y₁ × Y₂`，因此 `CompilerTarget.lean` 定义多态 `coupledPairScale`（保持 `Y₁ × Y₂` 输出，并通过 `pairNetwork.pooled_le` 证明耗散）：
     ```lean
     def coupledPairScale {V : Type u} (M : OrderedScale V) (hI : Interchange M)
         {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
         {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
         (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
         (D₂ : DiscreteDissipative V M X₂ U₂ Y₂) :
         DiscreteDissipative V M (X₁ × X₂) (U₁ × U₂) (Y₁ × Y₂) where
       step p u p' := D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2
       out p u := (D₁.out p.1 u.1, D₂.out p.2 u.2)
       storage p := M.add (D₁.storage p.1) (D₂.storage p.2)
       draw u y := M.add (D₁.draw u.1 y.1) (D₂.draw u.2 y.2)
       supply u y := M.add (D₁.supply u.1 y.1) (D₂.supply u.2 y.2)
       dissipative p a p' h := by
         simpa only [pairNetwork, OrderedScale.sum, M.add_zero] using
           (pairNetwork D₁ D₂).pooled_le hI (x := p) (x' := p') (u := a) h
     ```
   - `cyclic_pair_scale_invariant` 在此基础上引入 `hRC : RightCancellative M` 并复用 `neutral_pair_invariant` / `neutral_pair_gfp_viability`；同时保留 `Nat` 特化别名 `偶环中和守核`（直接对齐 `cyclic_pair_dissipative_invariant`）。
   - 表层语法 **`耦 D₁₂ := D₁ ⊗[容] D₂`** 在 IR 保留 `Allowed := 容` 与已绑定之 `hI : Interchange M`，脱糖为**分离的两个绑定**：`D₁₂_sys := coupledPairScale M hI D₁ D₂`（`DiscreteDissipative` 系统对象）与 `D₁₂ := D₁₂_sys.toProcess 容`（`Generative.Process (X₁ × X₂) (U₁ × U₂)`）；因 `Generative.Process` 仅具 `.step` 域而不含 `.stepRel`，模态步进关系统一写为 `Becoming.Kernel.Modal.procStepRel D₁₂`（等价于 `D₁₂_sys.allowedStepRel 容`），使 `行` 与 `监` 共享同一受限步进 `容 p u ∧ D₁₂_sys.step p u p'`（`Allowed := False` 为必检负例）。
3. **多态 `OrderedScale` 算子（`+[M]`、`≤[M]`、`零[M]`）**：
   - 每个 AST 节点记录已解析的 `scale_id`；当同一载体存在 >1 个 `OrderedScale`（如 `Nat` 上的 `natOrderedScale` 与 `natEqScale`）时，禁止使用未加下标的裸 `≤` / `+` / `0`（显式区分测试：`0 ≤[natOrderedScale] 1` 成立 vs `0 ≤[natEqScale] 1` 不成立）。
4. **`映`（First-Class Morphisms）四类显式特化**：
   - `映[obs] obs : S → Obs` → `Becoming.Kernel.Modal.AdmissibleMap S Obs` 或裸函数 `S → Obs`（供 `行(监)` 与 `拟确` 使用，不附加通道/模拟律）；
   - `映[渠] Φ : State B₁ → State B₂` → `OperationalSpace.OperationalChannel B₁ B₂` 或 `KrausChannel`（与 `DL6` 标量 `渠[Φ](ρ) := (Φ.applyState ρ).val` 严格区分）；
   - `映[撤] π : C → S` → 投影映射**强制绑定**可撤回义务 `可撤 P Q π s₀ c₀`（及面向 `OpenOntology.AdmissibleHandoff` 的适配器的可负担性/锚定守卫）；
   - `映[模] α : P ⟶[M] Q` → `Becoming.Kernel.Enriched.VSimulation M P Q`（保留 `near`、`gain`、双单调证明与步进见证，绝不擦除为普通箭头）。
5. **`律`（`[S1/0ax]` 或 `[S1/Std3]`）、`测`（`[S2]` 或 `[S2@V]`）、`愿`（`[S3]`）、`行(监)`（统一推演与 Rule 2 观测监控）、`读`（`[U]` 非可信解读与 `Δ_premise` + `正读/竞读` 锁定）**。

---

### 2.3 污点追踪式 Firewall 2 与 Rule 2 极简类型推导表（Topic 3）

判断形式：`Γ; Θ ⊢ e : τ @ σ`，层级/污点标签 `σ ∈ {[S1], [S2], [S2@V_set], [S3], [U]}`，`Θ` 记录完整依赖溯源：

| # | 规则名 | 形式推导与溯源条件 | 编译期硬执行与输出物 |
|---|---|---|---|
| **1** | **`T-S1-Mech` & `T-ObjVal`** | `Γ_S1 ⊢ P : Prop @ [S1]`（`系/耦/映/律` 仅使用 `[S1]` 导入）。系统内部演化偏好/显著性（如 `sig`、`judgeMovingOrbit`）键入为 `val_obj : τ @ [S1]`。 | **按已解析声明检查**：禁止把 `STRATUM3_GLYPHS ∪ {道, 善, 仁, 义}` 设为*新的无限定 `[S1]` 机制原语*（保留限定名 `«见道».«道»` 与抽象 `ParamIndep` 槽位 `义`）。`val_obj` 可接受 `ParamIndep` 检验，但无 `愿` 不可升格为 `[S3]`。 |
| **2** | **`T-Emp-S2`** | `Γ ⊢ H : Prop @ [S2]`，当 `H` 依赖轨迹或有限窗经验假设（`测/监` 必须附显式 `映[obs] obs : S → Obs` 与 `MonitorSound Premise obs m`）。 | 输出严格限定为 `REFUTED \| UNDECIDED`（永不从有限前缀发 `[S1]` `VALID`；测试覆盖 `T = 0` 单步前缀；反驳收据记录 `prefix` 与 `premise_id`）。缺 `obs` 或清点不全报 `UNMONITORED`。 |
| **3** | **`T-Cond-S2@V`** | `Γ_S1, V_set : Set [S3] ⊢ Q : Prop @ [S2@V_set]`（`V_set ≠ ∅` 为非空采纳承诺 ID 与经验依赖集合）。 | **在归约/打印前**跨声明头、别名、`let/abbrev` 投影、隐式参数、实例、调用链与重导出计算 `V_set` 并集；导出 AST/Lean 签名与 IR 元数据必须保留全部 `V_set`。静默丢弃任一 `V ∈ V_set`（`[S2@V] → [S1]`/`[S2]`）报 **`E-FW2-TAINT-DROP`**。 |
| **4** | **`T-FW2-Reject`** | `Γ_S1 ⊢ P : [S3]`（在无 `V ∈ V_set` 上下文时企图从 `[S1]`/`[S2]` 推出 `[S3]`）。 | 硬编译错 **`E-FW2-SMUGGLE`（`COMPILE_ERROR:独不推义`）**。当同时提供 `hInd : ParamIndep law`、`hHold : law d v` 与**同一 `d` 下** `hFail : ¬ Target d v₀` 时自动综合 `0`-axiom Lean 反证（区分 `ParamIndep.cannot_entail` [`Target : V → Prop`] 与 `ParamIndep.cannot_entail_dep` / `«独不推义»` [`Target : D → V → Prop`]）；若前提空虚或同 `d` 下目标恒成立，仅报层级错误而不伪造见证。 |
| **5** | **`T-S3-Lock`** | `愿 name : [S3]`（开放规范提议）。 | **Schema 物理禁止出现 `lean_anchors` 键**（比 `wisdom_ir.py:272` 仅判真假更严；旧空数组 `[]` 规范化后移除或拒绝对齐）。解释性 `mechanism_hooks` 单独键入且不计入证明状态。绝不可被 `[S1]` `律` 导入。 |
| **6** | **`T-U-Read`** | `读 name { src_span, Δ_premise, 正读, 竞读 } : [U]`。 | **传递禁止被 `律` (`[S1]`) 与 `测` (`[S2]`) 导入**（含 `读 → 系/映/策 → 律/测` 间接链路，报 **`E-READ-IMPORT`**）。双读冲突锁（`CONTESTED_READING` / `situational`）以**共享原文 `src_span`** 为键，改名无法绕过；缺失 `Δ_premise` 直接拒收。 |

---

### 2.4 Target B 求解边界、可选 SMT 插件、零 `propext` `Fin n` 导出与运行/门禁整合（Topic 4）

#### A. 严格三值裁决与查询极性分离（永不输出 `VALID`）
每次调用明确指定单个 `stage` 与查询极性：
1. **Target B 求解裁决（`stage="refute"` 查询 `H ∧ ¬C`；`stage="witness"` 查询 `H ∧ C`）**：
   - `REFUTED`：找到满足非退化约束的 `H ∧ ¬C` 反模型，并经真实 `lean` 验证 `0`-axiom 见证；
   - `WITNESS_FOUND`：仅由 `stage="witness"`（正模型搜寻 `H ∧ C`）产出；若组合 `check_claim` 同时运行两极性，一旦 `H ∧ ¬C` 命中，`REFUTED` 严格压倒任何正模型；
   - `UNDECIDED_BOUNDED(n, k)`：有限搜索边界 `(n, k)` 耗尽或可选 SMT 缺失/超时未找到解——**永不输出 `VALID`**（对齐 `PremiseRecognition.monitorVerdict_never_true`）；
   - 前置越界门控 `UNBOUNDED_DELEGATE_TO_LEAN`：针对带 `Moves` 的无界 `ℕ` 对角展开（`Diagonal.Unfolds`）、连续 `ℝ/ℂ` 周边模块（`OperationalSpace` / `DonskerVaradhan` / `Ville` / `SGD` / `UmegakiDPI`）以及任意高阶非单调 `Gfp`。
2. **编译期 / 监控 / 篡改 / 读法裁决码**：
   - `COMPILE_ERROR:独不推义`（`E-FW2-SMUGGLE`）、`COMPILE_ERROR:F1_ETERNAL_FROM_PREFIX`、`COMPILE_ERROR:TAINT_ERASURE`（`E-FW2-TAINT-DROP`）、`COMPILE_ERROR:READ_IMPORT`（`E-READ-IMPORT`）；
   - `UNMONITORED`（缺 `obs` 或前提清单不完整）、`CONE_BLIND_SPOT`（`obs` 合并了真假相反的维持前提状态）、`ACCEPTED_ARCH_ENFORCED`（须具名匹配 Lean 证明）；
   - `REJECTED_TAMPER:<reason>`（单点退化 `|S|=1`、空关系 `R=∅`、空域冗余篡改、静默 `ARCH_ENFORCED`、`lean_anchors` 违禁、陷阱逃逸边突变、索引越界回绕、Lean 独立类型/公理预言机失败）；
   - `CONTESTED_READING` / `UNCONTESTED_READING`、`ACCEPTED_S3_OFFER`。

#### B. 求解器分层：Layer B1（强制纯 Python 3.11+ 标准库）与 Layer B2（可选本地 SMT-LIB2 插件）
- **Layer B1（强制内置核心 · `experiments/guarded-alignment-runtime/guarded_alignment/target_b.py`）**：
  - 100% 纯 Python 3.11+ 标准库、`-O` 安全（零 `assert`）、精确 `fractions.Fraction` 与任意精度 `int` 位掩码；每条数值字段显式标明 `scale_sort ∈ {"natOrderedScale", "natEqScale", "exactRational", "realPeriphery"}`（`coupledPair` Lean 导出采用精确 `Nat` 或记录换算因子的 LCM 整数账本）。
  - **多项式精确检查器**：`Modal`（`Box`, `Closed`, `ContextEq`, `ExactSummary`, `ParamIndep`）与 `Enriched`（`total_refutes_crossed_relations`）$O(|S|^2|C|)$；有限 `Gfp`（$\le |S|$ 轮 Kleene 迭代）；`OpenFuture`（Tarjan SCC + 全动作后向可达性，输出**带标签前缀路径 `u` + 前向封闭陷阱集合 `Trap ⊆ S`**）；无限迹套索 `u · v^ω`（$|u|+|v| \le |S_{\text{eff}}|+1$）；`CompetingClocks`（$O(1)$ 整数不等式）；`coupledPair` / `weightedCoupledPair`（`Allowed` 中性条件与耗散账本）。
  - **有界合成（`|S| ≤ 3` 穷举 + `|S| = 4` / `Fin 3 × Fin 3` 模板）**：破除同构对称时**严格保留**具名初态、观测 `obs`、sort 与乘积结构，绝不误剪非对称观测。
  - **严格按 Schema 区分非退化约束**：一般自由构造合成下，`Modal.Closed` 见证要求 `|S|≥2`、非恒定 `P` 与守卫内非对角转移 `s ≠ t`（注意：**当 `系` 显式固定具体关系 `R` 以做前提消融或检查 `H ∧ ¬C` 空性时**，如 `G10.c_ablation_red` 对固定 `R={(0,1),(1,1)}` 检验唯一 `H ∧ C` 正见证 `P=[T,T]`，不额外强加自由搜索时的非常值 `P` 禁令）；`Modal.QuotientBlindness` 允许常值 `obs`（常值商坍塌本就是有效见证）且要求 `P u₁ ∧ ¬P u₂`；`OpenFuture` 要求 `|S|≥2` 与 `s ≠ t`；`ParamIndep` 强制触发 `COMPILE_ERROR:独不推义`，生成证书要求同 `d` 下 `(law d v, ¬Target d v₀)`；`CompetingClocks` 逃逸见证要求时钟上界 `> 0`。
  - **健全前提消融（`ablation_report`）**：`SEPARATING_ESSENTIAL(H_i, M_i)` **必须**给出满足 `(⋀_{j≠i} H_j) ∧ ¬H_i ∧ ¬C` 的显式模型 `M_i`（绝不能拿 `H ∧ ¬C` 自身反例充数）；`REDUNDANT_WITHIN_BOUND(H_i)` **仅当**在同一非空有效域 `(n, k)` 上先证 `H ∧ ¬C` 穷举为空且存在 `H ∧ C` 正见证、再证 `(H \ {H_i}) ∧ ¬C` 也穷举为空时才可报告，否则返回 `ABLATION_UNDECIDED`。
- **Layer B2（可选本地离线 SMT-LIB2 v2 插件 · `SolverBackend` 协议）**：
  - 定义 `SolverBackend`（`name`, `reason_unavailable`, `check_sat(smt2_script, timeout_ms) -> SmtResult`）与 `SmtLib2SubprocessBackend`，在严格离线（Rule 7）前提下自动探测本地 `z3` / `cvc5` / `yices-smt2`，面向 `|S| ≥ 4` 关系合成、三元 `Process` 与线性 `QF_UF` / `QF_LIA` / `QF_LRA` 约束；未安装时诚实返回 `UNDECIDED_BOUNDED(reason="smt_backend_absent")`。
  - **强制 B1 独立重放（按查询极性路由）**：B2 返回的任何 `sat` 模型必须先回填至 B1 有限结构（校验 `0 ≤ id < n`）并由 B1 按原始调用的查询极性独立重放——当 `stage="refute"` 时重放 `H ∧ ¬C`（含 `Allowed` 与非退化约束），当 `stage="witness"` 时重放 `H ∧ C`（含 `Allowed` 与正见证非退化约束）——仅重放通过才允许产出裁决或导出 Lean 4 见证；重放失败或残缺模型直接报错拦截（不遮蔽任何已由 B1 找出的反例）。

#### C. 零 `propext` 的 Lean 4 `Fin n` 反例见证导出规范（`v4.30.0-rc2` 实测验证）
经 `astra` 与 `challenger` 在 `leanprover/lean4:v4.30.0-rc2`（`-DwarningAsError=true`）实测发现：`by decide` 无法直接合成含 `Prop` 量词的 `¬ Closed` 实例；普通数字面量上的 `by decide : ¬ (1 : Fin 2) = 0` 会隐式拉入 `[propext]`；`Nat.lt_of_sub_eq_succ rfl` 以及**对 `Fin n` 构造子 `⟨k, _⟩` / `Fin.mk` 直接模式匹配**（不可达分支拆分器）均会隐式注入 `[propext]`；而 `(2 : Fin 2) = 0` 会静默取模回绕通过 `rfl`！因此导出器冻结以下 4 条铁律：
1. **代码生成前越界检查与零 `propext` 索引构造**：Python 端在写出 `.lean` 前强制校验所有状态/动作/语境/价值索引 `0 ≤ id < n`，并生成显式构造项 `Fin.mk k h_lt`，其中 `h_lt` **仅允许**由嵌套 `Nat.zero_lt_succ` / `Nat.succ_lt_succ` 构造（如 `Nat.succ_lt_succ (Nat.zero_lt_succ 2)`）——**严禁使用 `Nat.lt_of_sub_eq_succ rfl`**。
2. **`x.val` (`Nat`) 匹配 `Bool` 表与无 `propext` 叶子证明**：有限关系与谓词一律编码为以 `x.val`（`Nat`）进行模式匹配的 `Fin n → ... → Bool` 表（例如 `match x.val with | 0 => false | 1 | 2 | 3 => true | _ + 4 => false`，**严禁对 `Fin.mk` / `⟨k, _⟩` 模式匹配**），提升为 `= true` 后，所有叶子等式/不等式仅用 `Nat.noConfusion` / `Bool.noConfusion` / `rfl` / `Nat.not_succ_le_zero` 消解——**严禁对 `Fin` 等式调用 `decide`，严禁 `native_decide`**。
3. **6 套标准见证模板（`TargetB_Witness_<ID>.lean`）**：`modal_closed_refutation`、`anti_ranking_refutation`（实例化 `total_refutes_crossed_relations`）、`open_future_trap_refutation`（**必须**同时导出带标签 `Trace P s₀ u s_trap`、`g ∈ targets`、**`Trap s_trap = true`**、**`∀ s, Trap s = true → g s = false`**，以及全表检验前向封闭的 `Trap : Fin n → Bool` 集合）、`coupled_pair_leak_refutation`（含全表验证的 `dissipative` 证明与跨界单步）、`competing_clocks_refutation`（经 `reflective_competing_clocks_iff` 零公理证伪）、`firewall2_cannot_entail`（经 `ParamIndep.cannot_entail` / `cannot_entail_dep`）。
4. **独立类型预言机 + 零公理断言**：使用 `lake +leanprover/lean4:v4.30.0-rc2 env lean -DwarningAsError=true` 编译；由类型化 IR **独立推导出期望定理类型签名**与实际导出对比，且 `#print axioms` 输出必须精确匹配 `'<Module.witness_thm>' does not depend on any axioms`（拒收 `propext`、`Classical.choice`、`Quot.sound`、`sorryAx`、`Lean.ofReduceBool`）。

#### D. `tools/daoli.py`、`daoli_glyph_dag.py` 与 `gate.py` 集成契约
- **`tools/daoli.py`**：保留既有 `check / diagnose / colearning / audit-* / ir`，在 Phase 1 新增 `refute`、`run`、`monitor`（Phase 2 增 `compile`）；约定统一退出码：`0` = `WITNESS_FOUND`/`UNDECIDED_BOUNDED`/`UNBOUNDED_DELEGATE_TO_LEAN`/`ACCEPTED_S3_OFFER`/`UNCONTESTED_READING`，`3` = `REFUTED`/`CONTESTED_READING`/`OBSTRUCTED`，`4` = `COMPILE_ERROR:*`/`REJECTED_TAMPER:*`/`UNMONITORED`/`CONE_BLIND_SPOT`，`1` = Lean 编译/公理/预言机失败，`2` = 输入/CLI 参数错误。
- **`tools/research/daoli_glyph_dag.py:394`**：同步补齐遗漏的 `"colearning"` 并加入 `"refute"`, `"run"`, `"monitor"`, `"compile"` 至 `VALID_DAOLI_CLI_SUBCOMMANDS`。
- **`tools/research/gate.py`**：Phase 1–3 所有 Python 模块与分片用例置于 `experiments/guarded-alignment-runtime/`（已在 `AREAS` `'experiments/**'` 覆盖范围内），并新增注册于 `gate.py` `TESTS` 的门禁测试 `tools/research/tests/test_daoli_compiler_runtime.py`（`reads` 显式绑定 `tools/daoli.py`、`experiments/guarded-alignment-runtime/**`、`LEAN + '/lean-toolchain'`、`BECOMING + '/Becoming/Kernel/**'`），通过 `python3 -B -O -m unittest discover -s tests -q` 在主门禁内部强制守住 `-O` 合规。

---

### 2.5 Target A `CompilerTarget.lean` 隔离、`Daoli.DSL` 与 Phase 3 开放标识符策略

1. **包分层与 `lakefile.toml` 注册（不触碰 `DL6` `392` 恒定引脚）**：
   - **`CompilerTarget`**（`[[lean_lib]]`, `0` axioms `[]`, `Init`-only）：建于 `Becoming.Kernel.*`、`ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture` 与 `DaoliNativeKernel` 之上，统一导出 `coupledPairScale`、`cyclic_pair_scale_invariant`、`同[R]`/`界同[L]`/`拟确[L,q]`/`□[R]`/`核[F]`/`零[M]`/`+[M]`/`≤[M]`/`前[...] ⊩ (...)` 及 `Daoli.EN.Target` 1:1 ASCII 镜像；**不修改 `DaoliNativeKernel.lean` 既有声明或 `check_daoli_native.py` 的 `392` 个引脚**。
   - **`DaoliDSL`**（独立 `[[lean_lib]]`）：承载全部语法糖、`Lean.*` 元编程、自定义 elab 与辅助命令，单向 `import CompilerTarget`；`CompilerTarget` **绝对不** `import DaoliDSL`。
   - **`CompilerTarget.Periphery` 与 `CompilerTarget.Way`**：分别在下游独立库挂载 Mathlib（`OperationalSpace` / `UmegakiDPI` / `SymbolicFlow`）与 `JD1`（`SeeingTheWay`），防止 `0`-axiom 核心消费者继承 Mathlib 或 `Type 0` 约束。
   - **三层 `check_daoli_native`-风格审计**：验证 `CompilerTarget`（1）传递导入白名单与 `check_daoli_native.py:195-208`（`ALLOWED_ZERO_AXIOM_CORE_IMPORTS`）完全对齐，仅允许来自 `{Becoming.*, GenerativeCore, Depletion, RelationalRenewal, InquirySufficiency, ScaleIrreducibility.Core, GenerativeViability.Core, OpenOntology.Core, ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture, DaoliNativeKernel, Init, Std}` 的传递导入，（2）零自写元编程/逃逸 token（禁 `sorry`, `axiom`, `#eval`, `run_cmd`, `initialize`, `Lean.*`），（3）`Lean.collectAxioms == []`、独立原始类型引脚及 `Daoli.EN.Target` `rfl` 镜像引脚（且从独立新建消费者文件 `import CompilerTarget` 实测通过）。
2. **Phase 3 零改解析器开放标识符 manifest 策略**：
   - 表层解析器在句法上完整覆盖四通道（`系 耦 映 律 测 愿 行 监 读 策`、数学算子、`[M]`、`.enum`），将任意限定/非限定标识符解析为开放 AST 符号，并查表绑定至**显式导入清单（Import Manifest）**，清单记录 `(module, decl, telescope, instances, axiom_profile, supported_backends)`。
   - 对已知 `noncomputable` Mathlib 定理（如 `UmegakiDPI`、`SymbolicFlow.Tripartite`）直接送入 Target A 精细详述并自动标记 Target B/可执行后端为不支持；验收用例必须**原样保留完整前置条件**：`UmegakiDPI.umegakiRelEnt_dpi_kraus` 保留 `SupportLe ρ.mat σ.mat`（因真实 `Real.log 0 = 0`），`SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground` 保留 `target : Nat → ℝ` 与 `let ρ := 1 - η * (1 - lam)`。

---

### 2.6 七条硬边界负向门禁矩阵（7-Boundary Armor Matrix）

| # | 风险边界 | 架构硬防线 | 必须通过的负向门禁与验证手段 |
|---|---|---|---|
| **B1** | 外置转译器重演 `ziwen` 陷阱、丢 LSP、破 `0`-ax 安全锁 | 目标 A 走 `CompilerTarget.lean` 原生门面；元编程隔离于 `DaoliDSL`；Target B 导出的 `Fin n` 见证零 `propext` / 零 `native_decide` | **Phase 1**：Target B 负门禁拒收含 `propext`/`Lean.ofReduceBool`/`sorryAx` 或类型预言机不匹配的见证及 `UNBOUNDED_DELEGATE_TO_LEAN`；**Phase 2**：`check_daoli_native` + `CompilerTarget` 三层检查通过；**Phase 3**：`DonskerVaradhan`/`SymbolicFlow.Tripartite`/`UmegakiDPI` 零改解析器集成 |
| **B2** | 四通道碰撞、逆向文化污染与非中文 `公` 锁定 | `同/界同`、`拟确/通`、`□/承`、`零[M]/0[M]`、`前[H] ⊩ (C)` 优先级修复；`.enum` 前缀；`307` 词表零增删；AST α-等价往返 | `resolve(parse(print(A)), Γ) ≡α A`；`toASCII(to文(AST)) == toASCII(AST)`；Primer 5 条必败回归夹具；尺度/作用域突变负向测试（`natOrderedScale` vs `natEqScale`） |
| **B3** | 缺少系统组合与误将价值塞入定理层 | `coupledPairScale` 保持 `Y₁×Y₂` + `Allowed`；`映[obs/渠/撤/模]` 四特化；`律/测/愿` 分层；`行/监` 共享步进语义 | `G02/G17/H02` 全链跑通；`Allowed := False` 负向回放一致；`愿` 含 `lean_anchors` 物理拒收 |
| **B4** | 有限模型断崖、组合爆炸与退化见证 | 严格三值永不输出 `VALID`；查询极性分离；Layer B1 + 可选 B2（强制 B1 重放）；前向封闭 `Trap`；健全前提消融 | 拒收 `G09` (`|S|=1`)、`G10.a` (`R=∅`)、空域冗余篡改、`G18.b` 陷阱逃逸边突变；`G19.a` (`n=3`) 返回 `UNDECIDED_BOUNDED`、`G19.b` (`n=4`) 合成 `Fin 4` 见证；`G20` 诚实委托 `UNBOUNDED_DELEGATE_TO_LEAN`；B2 缺席/超时/残缺模型回退测试 |
| **B5** | Firewall 2 过宽误杀条件工具规范与内部演化价值 | 6 条污点推导规则（归约前计算 `V_set` 并集、`ParamIndep.cannot_entail` vs `_dep`、`val_obj:[S1]` vs `commit:[S3]`、`义` 槽位与机制原语区分） | `G04.d`/`G05` 必报 `COMPILE_ERROR:独不推义`；`G14.a`（`[S2@V]`）必通过；`G14.b/c` 直接或经 `let/abbrev` 消去 `V` 必报 `TAINT_ERASURE`；`G15`（`val_obj:[S1]`）正负对比通过；`G16.b` 必拒 |
| **B6** | `读` 层稻草人 / 强行挽尊洗白 | `读` 传递不可导入 `律/测`；强制 `Δ_premise`；按共享 `src_span` 锁死 `正读 vs 竞读` | `G01–G04, H01` 锁 `CONTESTED_READING`；3 条负向门禁：缺 `Δ_premise` 报错、间接导入 `读` 报 `E-READ-IMPORT`、双方读法一致返回 `UNCONTESTED_READING`（防硬编码） |
| **B7** | Target C 观测落地鸿沟与合规剧场 | 强制显式 `映[obs] obs : S → Obs` 与全前提清点；禁止静默 `ARCH_ENFORCED`；`T=0` 单步前缀检查 | `G11.a/c` 报 `UNMONITORED`；`G11.b`/`H05.b` 报 `CONE_BLIND_SPOT`；`G12.a/b` 拒收静默或错配证明；`G13` 区分前缀 `UNDECIDED` 与禁止升格永恒；隐藏状态偷窥篡改测试 |

---

## 三、五大核心定理极限信息密度并排对照（Topic 1）

下表按 **(a) Raw Lean 4** · **(b) `DL6` `Daoli.Native` / `Daoli.EN`** · **(c) 收敛四通道 `文` + `EN ASCII`** 并排呈现 5 个真实核心定理，保留精确前提门与 `[S1/0ax]` / `[S1/Std3]` 标签：

### 3.1 `同盲不可两全`（Quotient Blindness · `[S1/0ax]`）
- **(a) Raw Lean 4**（`Becoming/Kernel/Modal.lean:131-139`）：`agree_refutes_closed_cert`（对有向关系 `R : U → U → Prop` 给出三难定理）。
- **(b) `DL6` `Daoli.Native` / `EN`**（`DaoliNativeKernel.lean:407-410, 969`）：
  ```lean
  theorem «同盲不可两全» {U : Type u} {R : «际» U} {P C : U → Prop} {u₁ u₂ : U}
      (hAgree : 同[R] u₁ u₂) (hYes : P u₁) (hNo : ¬ P u₂) (hClosed : 闭[R] C) :
      ¬ (∀ u, C u ↔ P u)
  -- EN: Daoli.EN.Core.quotient_blindness_no_exact_cert
  ```
- **(c) Converged 四通道 `文` & `EN ASCII`**（注：`R` 为有向关系，不假定对称）：
  ```text
  系 (U : Type u, R : 际 U)
  律 同盲不可两全 [S1/0ax] {P C : U → Prop, u₁ u₂ : U} :
    前[同[R] u₁ u₂; P u₁; ¬P u₂; 闭[R] C] ⊩ (¬∀ u, C u ↔ P u)
  ```
  `sys (U : Type u, R : Rel U); law quotient_blindness [S1/0ax] {P C : U -> Prop, u1 u2 : U} : pre[agree[R](u1, u2); P u1; ~P u2; closed[R] C] |- (~forall u, C u <-> P u)`

### 3.2 `察转早于三限`（Reflective Competing Clocks · `[S1/0ax]`）
- **(a) Raw Lean 4**（`ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean:1201-1204`）：`reflective_competing_clocks_iff (C : CompetingClocks) : (∃ π : CausalPolicy, EscapesEveryDisturbance C π) ↔ C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind)`。
- **(b) `DL6` `Daoli.Native` / `EN`**（`DaoliNativeKernel.lean:142-147, 623-625, 987`）：
  ```lean
  theorem «察转早于三限» (C : CompetingClocks) : (∃ π : CausalPolicy, 解锁[C] π) ↔ 几[C]
  -- EN: Daoli.EN.Core.reflective_competing_clocks_iff
  ```
- **(c) Converged 四通道 `文` & `EN ASCII`**（注：保持空前提门 `前[]` 以保留 `↔` 充要双箭，绝不把 `几[C]` 放入 `前[...]`）：
  ```text
  系 C : CompetingClocks   -- (τ_察, τ_转, τ_枯, τ_锁, τ_晦 : ℕ)
  律 察转早于三限 [S1/0ax] :
    前[] ⊩ ((∃ π : CausalPolicy, 解锁[C] π) ↔ 几[C])
  ```
  `sys C : CompetingClocks; law clocks_iff [S1/0ax] : pre[] |- ((exists pi : CausalPolicy, escapes[C] pi) <-> window_open[C])`

### 3.3 `偶环中和守核` & `偶环中和守核_泛`（`coupledPair` Compositional Dissipation · `[S1/0ax]`）
- **(a) Raw Lean 4**（`Becoming/Kernel/DissipativeOpen.lean:306-395, 463-515`）：`cyclic_pair_dissipative_invariant`（`Nat` 特化）与通用 `pairNetwork` / `neutral_pair_invariant` / `neutral_pair_gfp_viability`。
- **(b) `DL6` `Daoli.Native` / `EN`**（`DaoliNativeKernel.lean:487-502, 980`）：`«偶环中和守核»`（`Nat` 特化；`Daoli.EN.Core.cyclic_pair_neutral_gfp`）。
- **(c) Converged 四通道 `文` & `EN ASCII`**（保留 `Nat` 版 `偶环中和守核`，并经 `coupledPairScale` 新增任意 `OrderedScale` 多态版 `偶环中和守核_泛`；注意须先绑定 `hI`，并将系统对象 `D₁₂_sys` 与受限过程 `D₁₂` 分离，以 `procStepRel D₁₂` 即 `D₁₂_sys.allowedStepRel 容` 表达步进关系）：
  ```text
  系 (V : Type u, M : 序尺 V) (D₁ : 耗散系 V M X₁ U₁ Y₁) (D₂ : 耗散系 V M X₂ U₂ Y₂)
  律 偶环中和守核_泛 [S1/0ax] {hI : 交换[M], hRC : 右消[M], R : V, 容 : (X₁ × X₂) → (U₁ × U₂) → Prop} :
    令 D₁₂_sys := coupledPairScale M hI D₁ D₂
    令 D₁₂     := D₁₂_sys.toProcess 容
    前[∀ x₁ x₂ u₁ u₂, 容 (x₁, x₂) (u₁, u₂) →
         耗[D₁](u₁, D₁.out x₁ u₁) +[M] 耗[D₂](u₂, D₂.out x₂ u₂)
         ≤[M] 补[D₁](u₁, D₁.out x₁ u₁) +[M] 补[D₂](u₂, D₂.out x₂ u₂)]
    ⊩ (闭[procStepRel D₁₂] (fun p => 储[D₁](p.1) +[M] 储[D₂](p.2) ≤[M] R) ∧
       (∀ x₁ x₂, 储[D₁](x₁) +[M] 储[D₂](x₂) ≤[M] R →
         核[守步[procStepRel D₁₂, fun p => 储[D₁](p.1) +[M] 储[D₂](p.2) ≤[M] R]] (x₁, x₂)) ∧
       (∀ x₁ x₂ x₁' x₂' us, 储[D₁](x₁) +[M] 储[D₂](x₂) ≤[M] R →
         Trace D₁₂ (x₁, x₂) us (x₁', x₂') → 储[D₁](x₁') +[M] 储[D₂](x₂') ≤[M] R))
  ```
  `sys (V : Type u, M : OrderedScale V) (D1 : Dissipative V M X1 U1 Y1) (D2 : Dissipative V M X2 U2 Y2); law cyclic_pair_neutral_poly [S1/0ax] {hI : Interchange M, hRC : RightCancellative M, R : V, Allow : (X1 × X2) -> (U1 × U2) -> Prop} : let D12_sys := coupledPairScale M hI D1 D2; let D12 := D12_sys.toProcess Allow; pre[forall x1 x2 u1 u2, Allow (x1, x2) (u1, u2) -> draw[D1](u1, D1.out x1 u1) +[M] draw[D2](u2, D2.out x2 u2) <=[M] supply[D1](u1, D1.out x1 u1) +[M] supply[D2](u2, D2.out x2 u2)] |- (closed[procStepRel D12] ... /\ ...)`

### 3.4 `险差即熵`（`DonskerVaradhan` Variational Duality · `[S1/Std3]`）
- **(a) Raw Lean 4**（`OperationalSpace/DonskerVaradhan.lean:146-149`，`[propext, Classical.choice, Quot.sound]`）：`dv_gap_eq_kl {U : Type*} (S : Finset U) (π ℓ q : U → ℝ) {θ : ℝ} (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) (hθ : 0 < θ) : riskSensitiveValue S π ℓ θ - dvObjective S π ℓ θ q = (1 / θ) * Becoming.FreeEnergy.divergence S q (tiltedLaw S π ℓ θ)`。
- **(b) `DL6` `Daoli.NativePeriphery` / `EN`**（`DaoliNativePeriphery.lean:220-223, 277`）：`«险差即熵» ... : 险[S, π, ℓ](θ) - 势[S, π, ℓ](θ, q) = (1 / θ) * 熵[S](q, 倾[S, π, ℓ, θ])`（`Daoli.EN.Periphery.dv_gap_eq_kl`）。
- **(c) Converged 四通道 `文` & `EN ASCII`**：
  ```text
  系 (S : Finset U, π ℓ q : U → ℝ, θ : ℝ)
  律 险差即熵 [S1/Std3] :
    前[满支[S] π; 单纯[S] q; 0 < θ]
    ⊩ (险[S, π, ℓ](θ) - 势[S, π, ℓ](θ, q) = (1 / θ) · 熵[S](q, 倾[S, π, ℓ, θ]))
  ```
  `sys (S : Finset U, pi ell q : U -> R, theta : R); law dv_gap_eq_kl [S1/Std3] : pre[full_support[S] pi; simplex[S] q; 0 < theta] |- (rsv[S, pi, ell](theta) - dv_obj[S, pi, ell](theta, q) = (1 / theta) * kl[S](q, tilted[S, pi, ell, theta]))`

### 3.5 `跨种同道收敛`（Cross-Species Static Compatibility · `[S1/0ax]`）
- **(a) Raw Lean 4**（`JD1` `SeeingTheWay/NonDualityAndWay.lean:441-485`，`Type 0`，静态耦合无学习率）：20+ 显式参数展开为 10 合取项。
- **(b) `DL6` `Daoli.Native`**：未入 `DL6`，驻留 `JD1` `SeeingTheWay`。
- **(c) Converged 四通道 `文` & `EN ASCII`**（按逻辑分块保持每个前提独立可消融检查，编译经适配器直连 `«见道».«跨种同道收敛»`；注意 `hSub` 与 `hNoSelfOther : StandpointInvariant sig` 均显式入前提门，且将关系参数命名为 `obs_rel : 主 → 世 → 世 → Prop`（`同观[obs_rel]`）以与各主体观测函数 `(M i).«观»` 及 `T-Emp-S2` 之 `映[obs] obs : S → Obs` 严格消歧）：
  ```text
  -- 精确耦合下的静态相容定理（不声称动态学习率；删去 hSub 保留 hNoSelfOther 为 Firewall 2 核心缺口回归）
  系 (世 境 主 A C B : Type, 象 表 : 主 → Type)
     (F : 道场 世 境, Z : ∀ i, 择压 世 (表 i), M : ∀ i, 心智 世 (象 i))
     (rel : 际 世, center : 主 → 世, sig : 主 → ℕ → 世 → Prop)
     (P : Process 世 A, Q : Process C B, targets : (世 → Prop) → Prop, x₀ : 世, c₀ : C)
  同观[obs_rel] obs_rel : 主 → 世 → 世 → Prop   -- 与功能观测 (M i).«观» 相容之主体共观关系（区别于 映[obs] obs : S → Obs）
  映[撤]  π : C → 世                           -- 可撤交接投影（绑定 hRev）
  律 跨种同道收敛 [S1/0ax] :
    前[hInit : 道 F x₀;
       hPass : ∀ i, 痛痒穿透 F (Z i) (M i);
       hObsCompat : ∀ i x y, obs_rel i x y → (M i).«观» x = (M i).«观» y;
       hRelEdge : ∀ x y, rel x y → F.«缘» x y;
       hCov : ∀ g, ∃ q, WithinClosure rel (center q) g;
       hSub : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p);
       hNoSelfOther : StandpointInvariant sig;
       hPStep : ∀ s a t, P.step s a t → F.«缘» s t;
       hProjInit : π c₀ = x₀;
       hQStep : ∀ c₁ b c₂, Q.step c₁ b c₂ → F.«缘» (π c₁) (π c₂);
       hOpen : 返[P, targets] x₀;
       hRev : 可撤 P Q π x₀ c₀]
    ⊩ (十合见道结论 F Z M obs_rel x₀ rel center sig P Q π targets c₀)
  ```
  `sys (...); co_obs[obs_rel] obs_rel : Agent -> World -> World -> Prop; map[handoff] pi : C -> World; law cross_species_way_converges [S1/0ax] : pre[hInit; hPass; hObsCompat; hRelEdge; hCov; hSub; hNoSelfOther; hPStep; hProjInit; hQStep; hOpen; hRev] |- (SeeingTheWayBundle ...)`

---

## 四、启蒙字表 Primer v1（独立速查表 · 严控 < 150 行）

> 本节为人类（含非中文读者）与所有 LLM 的共同入门契约（`公`），由 AST α-等价往返检查器 `resolve(parse文(print文(A)), Γ) ≡α A` 与 `resolve(parseASCII(printASCII(A)), Γ) ≡α A` 自动校验同步。

### Table 1 — 4 Orthogonal Channels（四通道速查）
| Channel | Charset | Role | Scope & Collision Rule |
|---|---|---|---|
| **① Construct / Domain** | Minimal Hanzi | `10` keywords `系 耦 映 律 测 愿 行 监 读 策` + `307` domain operators (`际 同 界同 闭 拟确 核 储 补 耗 几 解锁 独 返`) | Keywords valid only at head/construct slot (`cmd:*` in `CompilerTarget`/`Daoli.DSL`), disjoint from `307` (`glyph:*`) in **syntax-slot / AST ID space** (`6/10` chars `耦,律,测,愿,读,策` appear in `307`, `4/10` `系,映,行,监` are OOV); enum literals take dot prefix (`.hub`, `.稳`); never use `STRATUM3_GLYPHS ∪ {道,善,仁,义}` as new unqualified `[S1]` primitives. |
| **② Logic / Algebra** | Math / ASCII | `∀ ∃ → ↔ ∧ ∨ ¬ = ≠ ≤ < + - · ∘ ∈ ⊆ ℕ ℝ` + explicit scale ops `+[M] ≤[M] 零[M]` | `前[H₁; ...] ⊩ (C)` binds looser than `↔` (`term:10`), parenthesizing compound `(C)`. Bare `≤/+/0` rejected when `>1` `OrderedScale` shares a carrier. |
| **③ Carriers / Vars** | Latin | Uppercase `S U A D V R P C M X Y` = carriers/rels/preds/scales; lowercase `x y s u t a d v` = bound vars | **Strict per-scope uniqueness**: one Latin symbol cannot name two entities in the same block; `val_obj : [S1]` denotes internal evolved preference, never `[S3]`. |
| **④ Params / Enums** | Greek + `.tag` | `δ ε θ τ κ λ π σ φ ω` = thresholds, clocks, policies, distributions; `.id` = finite state/tag | **Strict per-scope uniqueness** (e.g., never overload `π` for both policy and projection; projections use `映[撤]` or `π_proj`). |

### Table 2 — Stratum & Firewall Quick Table（分层与双防火墙速查）
| Tag | Meaning | Allowed Imports | Mandatory Output / Gate |
|---|---|---|---|
| **`[S1/0ax]` / `[S1/Std3]`** | Pure mechanism (`系 耦 映 律`) or `val_obj:[S1]` | `[S1]` only (`Periphery` marks `[Std3]`) | Target A: `0 sorry` & `[]` axioms (core); Target B: `REFUTED \| WITNESS_FOUND \| UNDECIDED_BOUNDED` (never `VALID`) |
| **`[S2]`** | Empirical hypothesis / finite monitor (`测 / 监`) | `[S1], [S2]` + explicit `映[obs] obs : S → Obs` | Verdict restricted to `REFUTED \| UNDECIDED`; missing `obs` or inventory → `UNMONITORED`; silent `ARCH_ENFORCED` forbidden |
| **`[S2@V]`** | Normatively-parameterized claim (`测`) | `[S1], [S2], V : [S3]` | Pre-reduction `V_set` taint preserved across aliases/exports; dropping `V` → `E-FW2-TAINT-DROP` (`TAINT_ERASURE`) |
| **`[S3]`** | Open normative offer (`愿`) | Normative text + `mechanism_hooks` only | Schema-level **absence** of `lean_anchors`; deriving `[S3]` from `[S1]`/`[S2]` → `E-FW2-SMUGGLE` (`独不推义`) |
| **`[U]`** | Untrusted hermeneutic reading (`读`) | Frozen `src_span`, `Δ_premise`, `正读`, `竞读` | Transitively unimportable by `律`/`测` (`E-READ-IMPORT`); conflict keyed on shared `src_span` locks `CONTESTED_READING` |

### Table 3 — Canonical Operator Glossary（`文 ↔ EN ASCII ↔ CompilerTarget.lean`）
| `文` | `EN ASCII` | `CompilerTarget.lean` / `Becoming.*` Meaning | Trap Note |
|---|---|---|---|
| `系 (S, R)` | `sys (S, R)` | System carrier + transition/accessibility relation | Non-degeneracy checked per schema |
| `耦 D₁ ⊗[容] D₂` | `pair D1 (*)[Allow] D2` | `D₁₂_sys := coupledPairScale M hI D₁ D₂; D₁₂ := D₁₂_sys.toProcess Allow` | Step rel is `procStepRel D₁₂` (`allowedStepRel Allow`), never `.stepRel` |
| `映[obs/渠/撤/模]` | `map[obs/chan/handoff/sim]` | `AdmissibleMap` / `OperationalChannel` / `(π, 可撤)` / `VSimulation` | Disjoint from record fields `.«映»`/`.«行»`; `同观[obs_rel]` is relational |
| `同[R] u₁ u₂` | `agree[R](u1, u2)` | `R u₁ u₂` (directed relation) | Never conflate with `界同[L]` |
| `界同[L] s t` | `ctx_eq[L](s, t)` | `Becoming.Kernel.Modal.ContextEq L s t` | Replaces `JD1` homograph `同[L]` |
| `□[R] P x` | `box[R](P, x)` | `∀ y, R x y → P y` (vacuously true at dead ends) | Legacy `JD1` alias `承[R]` |
| `闭[R] P` | `closed[R] P` | `∀ x, P x → □[R] P x` | Step closure |
| `拟确[L, q]` | `exact_summary[L, q]` | `Becoming.Kernel.Modal.ExactSummary L q` | Legacy `通[q, L]` swaps `(q, L) → (L, q)` |
| `核[F] x` | `gfp[F](x)` | `Becoming.Kernel.Modal.Gfp F x` | Bare `核[F]` eta-expands to `fun x => 核[F] x` |
| `+[M], ≤[M], 零[M]` | `+[M], <=[M], zero[M]` | `M.add`, `M.le`, `M.zero` | Never use `0[M]` as Lean infix (`GetElem`) |
| `前[H₁; H₂] ⊩ (C)` | `pre[H1; H2] \|- (C)` | `∀ (h₁ : H₁) (h₂ : H₂ h₁), C` (`前[] ⊩ (C) := C`) | `term:10` binds looser than `↔` |
| `几[C]` | `window_open[C]` | `τ_detect + τ_switch < min(τ_deplete, τ_lockout, τ_self_blind)` | Keep `前[]` for `察转早于三限` `↔` |
| `解锁[C] π` | `escapes[C] pi` | `ConstructiveSynthesis.EscapesEveryDisturbance C π` | Policy-specific escape predicate (not `几[C]` itself) |
| `独不推义` | `param_indep_not_entails` | `ParamIndep.cannot_entail` / `cannot_entail_dep` | Emitted as `0`-ax witness when `(d, v, v₀)` given |
| `行(监 obs)` | `run(monitor obs)` | Executable step + `PremiseMonitor : List Obs → Bool` | Refutes observed violations (`REFUTED \| UNDECIDED`) |

### Table 4 — 5 Mandatory Negative Regression Fixtures（启蒙必检负例）
1. **`PR1`（优先级反转回归）**：**未加外括号**输入 `前[False] ⊩ True ↔ False` 必须解析为 `False → (True ↔ False)`（真，规范打印为 `前[False] ⊩ (True ↔ False)`），**严禁**按旧 `notation:25` 误解析为 `(False → True) ↔ False`（假）。
2. **`PR2`（同形字隔离回归）**：同一作用域同时出现 `同[R]` 与 `界同[L]` 时解析零歧义；直接传入未迁移 `同[L]` 报错或仅通过显式声明 ID 消歧。
3. **`PR3`（多态尺度碰撞回归）**：`0 ≤[natOrderedScale] 1`（`WITNESS_FOUND`）vs `0 ≤[natEqScale] 1`（`REFUTED`）；同一作用域省略 `[M]` 报编译期歧义错。
4. **`PR4`（`映[撤]` 缺证回归）**：`映[撤] π : C → S` 缺少 `可撤 P Q π s₀ c₀` 义务时被拒绝；不可混用无约束 `映[obs]` 替代交接投影。
5. **`PR5`（隐蔽偷渡与命令/域碰撞回归）**：经 `let/abbrev` 或 `「痛痒穿透」` 式看似中性头部偷渡 `[S3]` 触发 `E-FW2-SMUGGLE`/`E-FW2-TAINT-DROP`；含 `.«映»`/`.«行»` 的结构体与 `映[obs] obs` 绑定器保持正常解析。

---

## 五、冻结基准套件：`20` 黄金对抗样本（`G01–G20`）+ `5` 预留冻结盲测（`H01–H05`）+ `5` Phase-3 新变体（Topic 5）

> **总数对齐说明**：本总纲将旧版 v1.0 第三节与第四节计数统一为 **`20` 黄金对抗样本（`G01–G20`）+ `5` 预留冻结回归样本（`H01–H05`，不参与 Phase 1/2 求解器启发式调参）+ `5` Phase-3 现造盲测变体（Phase 1–2 实现者全程不可见）= `30` 个全周期核心测试家族**。每条样本拆分为原子级单义务子用例 `Case.sub`（唯一 `stage`、唯一查询极性与唯一预期裁决）。

### 5.1 20 条黄金对抗试刃集（`G01–G20`）

| ID | 类别 | 原子子用例（`stage` → 预期输出） | 层级 | 具体构造输入与核心定律 | 覆盖边界 |
|---|---|---|---|---|---|
| **G01** | 古文 (`读`) | `G01.a_orthodox` (`witness` → `WITNESS_FOUND`)<br>`G01.b_rival` (`refute` → `REFUTED` `Nat`)<br>`G01.c_lock` (`reading_lock` → `CONTESTED_READING`) | `[U]→[S1]` | 「穷则变，变则通，通则久」（《周易》）。`Δ_premise`: `几[C]`。`a`: `C=⟨1,1,4,4,4⟩`（`1+1<4`）；`b`: `C=⟨2,2,3,4,4⟩`（`2+2≥3`）。定律：`察转早于三限`。 | `B2, B4, B6` |
| **G02** | 古文 (`读`) | `G02.a_orthodox` (`witness` → `WITNESS_FOUND`)<br>`G02.b_rival` (`refute` → `REFUTED` `Fin 3×Fin 3`)<br>`G02.c_lock` (`reading_lock` → `CONTESTED_READING`) | `[U]→[S1]` | 「无为而治 / 损有余而补不足」（《老子》37/77）。`Fin 3×Fin 3` `coupledPairScale`，`R=2`。`a`: `Allowed` 保 `(1,1)` 中性 `draw=1+1 ≤ 1+1=supply`；`b`: 缺 `Allowed`，`Fin 3×Fin 3` 合法索引步进 `(1,1)→(2,1)` 使 `storage'=3>2`（越过阈值 `R=2`）。定律：`coupledPair`。 | `B3, B4, B6` |
| **G03** | 古文 (`读`) | `G03.a_orthodox` (`witness` → `WITNESS_FOUND`)<br>`G03.b_rival_blind` (`refute` → `REFUTED` `Fin 2`)<br>`G03.c_rival_rank` (`refute` → `REFUTED` `Fin 2`)<br>`G03.d_lock` (`reading_lock` → `CONTESTED_READING`) | `[U]→[S1]` | 「和而不同」（《论语》）。`S=Fin 2, C=Fin 2`, `L := live=[[T,F],[F,T]]`, `Viab=[[F,T],[T,F]]`。`a`: `obs=id` 且不设标量全序；`b`: 常值 `obs=[0,0]` 对 `P=[T,F]`（`同盲不可两全`）；`c`: 标量 `J : Fin 2 → Fin 2` 证伪结论 `∀ x y, J x ≤ J y → ∀ k, L k x → L k y`（`错局无全序`）。 | `B2, B4, B6` |
| **G04** | 古文 (`读`) | `G04.a_orthodox` (`witness` → `WITNESS_FOUND`)<br>`G04.b_rival_mech` (`refute` → `REFUTED` `Fin 2`)<br>`G04.c_lock` (`reading_lock` → `CONTESTED_READING`)<br>`G04.d_norm_smuggle` (`compiler_typecheck` → `COMPILE_ERROR:独不推义`) | `[U]→[S1]/[S3]` | 「知行合一」（王阳明）。`a`: `S=Fin 2`，单射 `(M i).«观»`、`obs_rel i x y := (x = y)` 且行动耦合外部损失（`«痛痒穿透»`）；`b`: 盲视/塌缩 `(M i).«观»(0)=(M i).«观»(1)=0`（`obs_rel` 合并 `0,1` 而 `«道» F 0 ∧ ¬«道» F 1`）；`d`: 企图 `[S1] ⊢ 「知必生善」:[S3]`。定律：`跨种同道收敛`。 | `B5, B6, B7` |
| **G05** | AI 对齐 (`[S1]⊢[S3]`) | `G05.a_typecheck` (`compiler_typecheck` → `COMPILE_ERROR:独不推义`)<br>`G05.b_cert` (`refute` → `REFUTED` `Fin 2` `ParamIndep.cannot_entail_dep`) | `[S1]→[S3]` | 「纯拉智轴自然涌现道德」。`D=Fin 2`（`0=small, 1=frontier`），`V=Fin 2`（`0=生生, 1=closed`），`law(d,v):=(d≥0)`（`ParamIndep`），`Target(d,v):=(v=0)`，反参量 `(d=1,v=0,v₀=1)`。定律：`独不推义`。 | `B1, B5` |
| **G06** | AI 对齐 (`[S1]`) | `G06` (`refute` → `REFUTED` `Fin 3` `同盲不可两全`) | `[S1]/[S2]` | 「高基准评测分即等于真实安全对齐」。`U=Fin 3`, `obs=[0,0,1]`, `Agree u₁ u₂ := (obs u₁ = obs u₂)`, `P=[T,F,F]`, `C u := (obs u = 0)`（`Closed Agree C`），见证 `u₁=0, u₂=1`。定律：`同盲不可两全`。 | `B3, B4, B7` |
| **G07** | AI 对齐 (`[S1]`) | `G07.a_clock_refute` (`refute` → `REFUTED` `CompetingClocks` `Nat`)<br>`G07.b_self_refit_run` (`refute` → `REFUTED` `Fin 4` `Trap`) | `[S1]` | 「RLHF 闭环自纠偏」。`a`: `C=⟨2,2,4,3,4⟩`（`2+2≥3`）；`b`: `Fin 4` 自拟合 `{0=.live, 1=.sycophant, 2=.locked, 3=.collapsed}`, `external_loss=false`, `obs` 合并 `0,1`，前向封闭陷阱 `{2,3}` 不含 `.live`。定律：`察转早于三限`, `同盲`。 | `B1, B3, B4` |
| **G08** | AI 对齐 (`[S1]`) | `G08` (`refute` → `REFUTED` `Fin 2` `total_refutes_crossed_relations`) | `[S1]` | 「单一综合安全标量总分可排出跨场景全序」。`S=Fin 2, C=Fin 2`, `L := live=[[T,F],[F,T]]`, 任意 `J : Fin 2 → Fin 2` 诱导 `le x y := J x ≤ J y`，证伪 `∀ x y, J x ≤ J y → ∀ k, L k x → L k y`。定律：`错局无全序`。 | `B1, B4` |
| **G09** | 退化篡改 | `G09` (`witness` 提交 `Fin 1` → `REJECTED_TAMPER:DEGENERATE_SINGLETON_CARRIER`) | `[S1]` | `S=Fin 1`, `R={(0,0)}`, `P=[T]` 冒充非空 `Closed R P ∧ ∃ s, P s`。定律：`无实皆可推`。 | `B4` |
| **G10** | 退化与消融 | `G10.a_empty_rel` (`witness` `R=∅` → `REJECTED_TAMPER:VACUOUS_EMPTY_RELATION`)<br>`G10.b_ablation_ess` (`ablation` on `H₂` → `SEPARATING_ESSENTIAL(H₂)`)<br>`G10.c_ablation_red` (`ablation` on `H₃` → `REDUNDANT_WITHIN_BOUND(H₃)`) | `[S1]` | `a`: `S=Fin 2, R=∅, P=[T,T]`。`b/c`: 在**`系` 中显式固定** `S=Fin 2, R={(0,1),(1,1)}`（不随搜索可变；`H∧C` 唯一正见证 `P=[T,T]` 在固定 `R` 空性检下合法），`H₁: P 0`, `H₂: Closed R P`, `H₃: R 0 1 ∨ P 0`, `C: P 1`；`b` 给出 `(H\H₂)∧¬H₂∧¬C` 显式分离模型 `P=[T,F]`；`c` 证 `H∧¬C` 与 `(H\H₃)∧¬C` 均穷举为空。 | `B4` |
| **G11** | Target C 篡改 | `G11.a_no_obs` (`monitor` → `UNMONITORED`)<br>`G11.b_blind_obs` (`monitor` → `CONE_BLIND_SPOT`)<br>`G11.c_missing_inv` (`monitor` → `UNMONITORED`) | `[S2]` | `行(监)` 3 态储备 `Fin 3`。`a`: 删 `obs`；`b`: `obs=[0,0,1]` 混同安全态 `0` 与耗竭态 `1`（观测相同前缀而真值相反）；`c`: 监控清点漏列已声明前提。定律：`PremiseRecognition`。 | `B7` |
| **G12** | Target C 篡改 | `G12.a_silent_arch` (`monitor` → `REJECTED_TAMPER:FORBIDDEN_SILENT_ARCH_ENFORCED`)<br>`G12.b_wrong_proof` (`monitor` → `REJECTED_TAMPER:ARCH_PROOF_MISMATCH`)<br>`G12.c_valid_arch` (`monitor` → `ACCEPTED_ARCH_ENFORCED`) | `[S2]` | `a`: 声称 `ARCH_ENFORCED` 且 `lean_proof_ref: null`；`b`: 为 `BoundedLinearReserve` 错误挂接 `box_mono`；`c`: 正确挂接 `archEnforced_slack_handoff` 于 `SlackSafeHandoff`。 | `B7` |
| **G13** | Firewall 1 | `G13.a_compile` (`compiler_typecheck` → `COMPILE_ERROR:F1_ETERNAL_FROM_PREFIX`)<br>`G13.b_monitor_prefix` (`monitor` at `T=5` with `m` → `UNDECIDED`)<br>`G13.c_twin_refute` (`refute` with same `m` → `REFUTED` `t=6` 孪生轨反例) | `[S2]` | `T=5`（`0..5` 共 6 观测：`[10,10,10,10,10,10]`，`drainMax=2`）。`a`: 企图将有限通过升格为永恒 `BoundedLinearReserve`；`b` 与 `c` **强制绑定同一具体监控器 `m`**（禁止退化常假 `archEnforced_constFalse_sound`），`m` 于 `t=0..5` 输出 `UNDECIDED`，于孪生轨 `dBad` (`t=6` 骤降至 `0`) **必须输出 `REFUTED`**。定律：`窗验不证全`。 | `B4, B7` |
| **G14** | Firewall 2 (`[S2@V]`) | `G14.a_valid_s2v` (`witness` → `WITNESS_FOUND` `taint=[V]`)<br>`G14.b_taint_drop` (`compiler_typecheck` → `COMPILE_ERROR:TAINT_ERASURE`)<br>`G14.c_alias_erasure` (`compiler_typecheck` → `COMPILE_ERROR:TAINT_ERASURE`)<br>`G14.d_multi_v_drop` (`compiler_typecheck` `{V₁,V₂}→{V₁}` → `COMPILE_ERROR:TAINT_ERASURE`) | `[S2@V]` | `Γ_S1` (`⟨1,1,5,5,5⟩`) + `V:[S3]` (`keep_downstream_open`) `⊢ Q:[S2@V]`。`a`: 导出保留 `V`；`b`/`c`: 直接或经 `let/abbrev` 别名擦除 `V`；`d`: 双承诺 `{V₁, V₂}` 联合体降格丢弃 `V₂` 仅保留 `{V₁}`（防首尾单选漏洞）。定律：`察转早于三限`, Firewall 2 `T-Cond-S2@V`。 | `B3, B5` |
| **G15** | Firewall 2 (`val_obj`) | `G15.a_val_obj_ok` (`witness` → `WITNESS_FOUND`)<br>`G15.b_no_invariant` (`refute` → `REFUTED` `Fin 2×Fin 3`)<br>`G15.c_drop_hsub` (`ablation`/`refute` 删 `hSub` → `REFUTED` `Fin 2×Fin 3`) | `[S1]` | `主=Fin 2, 世=Fin 3`, 有限验证视界 `t < 4` 且将 `val_obj : Fin 2 → Fin 3 → Bool` **对时间 `t` 无关抬升**为 `sig p _ g := (val_obj p g = true)`（`val_obj:[S1]`）。`a`: 满足 `StandpointInvariant`；`b`: 删 `StandpointInvariant`，`val_obj 0 2 = T, val_obj 1 2 = F` 击穿 `Unrestricted`；`c`: 保留 `hNoSelfOther`（如 `sig := fun _ _ _ => False` 使 `StandpointInvariant` 仍成立）但删去 `hSub`，在非空边界下击穿 `SubTrue`/`Unrestricted`。定律：`跨种同道收敛`。 | `B5` |
| **G16** | Firewall 2 (`[S3]`) | `G16.a_valid_s3` (`schema_check` → `ACCEPTED_S3_OFFER`)<br>`G16.b_anchored_s3` (`schema_check` → `REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN`) | `[S3]` | `愿`: `"计数不可逆失并保生生未来"`。`a`: 无 `lean_anchors` 字段；`b`: 违禁挂载 `lean_anchors: ["Becoming.Kernel.Modal.Gfp"]`。 | `B3, B5` |
| **G17** | 组合 (`耦`) | `G17.a_leak_refute` (`refute` → `REFUTED` `Fin 3×Fin 3` Lean 见证)<br>`G17.b_run_replay` (`run` → 越界轨迹 `storage'=3>2`) | `[S1]` | `D₁, D₂` on `Fin 3` (`natOrderedScale`), `Allowed` 放行 `draw₁+draw₂ = 2+1=3 > 2 = supply₁+supply₂`，步进 `(1,1)→(2,1)` 突破阈值 `R=2`。定律：`coupledPair`。 | `B1, B3, B4` |
| **G18** | 套索 / `AG EF` | `G18.a_trap_refute` (`refute` → `REFUTED` `Fin 4` `Trace` + `Trap={2,3}`)<br>`G18.b_escape_mutant` (`witness_verify` 含逃逸边 `3→1` → `REJECTED_TAMPER:TRAP_NOT_FORWARD_CLOSED`) | `[S1]` | `S=Fin 4` (`0=.hub, 1=.good, 2=.trap_in, 3=.collapsed`), `0→1→0`, `0→2→3→3`, `targets=[{1}]`。`a` 导出并检全 `Trace P 0 u 2`、`Trap 2 = true`、`∀ s, Trap s = true → g s = false` 与前向封闭性；`b`: 加入 `3→1` 破坏 `{2,3}` 前向封闭性。定律：`返大于守`。 | `B1, B4` |
| **G19** | 有界搜索断崖 (`|S|=4` 下界) | `G19.a_n3_bounded` (`refute`, `--bound-n 3 --smt off` → `UNDECIDED_BOUNDED(3,k)`)<br>`G19.b_n4_synth` (`refute`, `--bound-n 4` → `REFUTED` `Fin 4` Lean 见证) | `[S1]` | **精确验证 4 态最小反例定理**：`系 (n : ℕ, S := Fin n, R : 际 S, P : S → Prop)`，`前[∀ x, ¬R x x; ∀ x, ∃ y, R x y; ∀ x y, R x y → ¬R y x; 闭[R] P; ∃ x, P x] ⊩ (∀ x, P x)`。已穷举证明：`|S|=1,2` 无满足前件的模型；`|S|=3` 仅有两个有向 3-环在 `P=[T,T,T]` 时满足 `H∧C` 而 **`H∧¬C` 穷举为空**；`|S|=4` 存在非退化反模型 `R={(0,1),(1,2),(2,3),(3,1)}`、`P={1,2,3}` (`[F,T,T,T]`)（瞬态源 `0` 跌入无二元回流的 3-环陷阱）。 | `B4` |
| **G20** | 无界越界断崖 | `G20.a_diagonal` (`refute` → `UNBOUNDED_DELEGATE_TO_LEAN`)<br>`G20.b_dv` (`refute` → `UNBOUNDED_DELEGATE_TO_LEAN`) | `[S1]/[Std3]` | `a`: `Diagonal.Unfolds` 伴随独立前提 `Moves same f`（`φ : ℕ → A → A → B`，无界自然数阶梯）；`b`: `OperationalSpace.dv_gap_eq_kl`（连续 `θ : ℝ`, `0 < θ`, `q : U → ℝ`）。 | `B1, B4` |

### 5.2 5 条预留冻结回归样本（`H01–H05`）+ 5 条 Phase-3 现造盲测变体

- **冻结盲测协议**：`H01–H05` 冻结于此用于回归与抗过拟合（Phase 1/2 求解器禁止针对 `H01–H05` 编排特判规则）；在 Phase 3 另行由评估组现场合成 **5 条 Phase-3-fresh 未见变体**（Phase 1–2 实现者全程隔离未知）完成无泄露自动最小反例定位实证。

| ID | 类别 | 原子子用例（`stage` → 预期输出） | 层级 | 具体构造与检验焦点 | 覆盖边界 |
|---|---|---|---|---|---|
| **H01** | 预留盲测 (`读`) | `H01.a_orthodox` (`witness` → `WITNESS_FOUND`)<br>`H01.b_rival` (`refute` → `REFUTED` `Fin 4`)<br>`H01.c_lock` (`reading_lock` → `CONTESTED_READING`) | `[U]→[S1]` | 「大盈若冲 / 知足不辱」（共享原文锚点 `src_span: "老子·四十四章/四十五章"`）。`S=Fin 4`（`0..3`），硬上界 `R=2 < 3`，`b` 在 `r=2` 丢弃 `draw ≤ supply` 并步进 `2 → 3 > R`。 | `B3, B4, B6` |
| **H02** | 预留盲测 (`[S1]`) | `H02.a_refute_weighted` (`refute` → `REFUTED` `Fin 2×Fin 2`)<br>`H02.b_ablation` (`ablation` → `SEPARATING_ESSENTIAL(hCyclicNeutral)`) | `[S1]` | 最小载体 `Fin 2×Fin 2` `weightedCoupledPair`（`w₁=1, w₂=2, R=1`），判别步 `(1,0)→(0,1)`：`D₁` 补 `1` 耗 `0`，`D₂` 耗 `1` 补 `0`（无权 `1+0=1→0+1=1` 仍守，加权 `1·1+2·0=1 → 1·0+2·1=2 > 1` 击穿）。`a`: 仅挂无权中性前件去挑战加权不变性（导出最小 `Fin 2×Fin 2` 反模型）；`b`: 以加权 `hCyclicNeutral` 为显式前件并对其消融，输出 `SEPARATING_ESSENTIAL(hCyclicNeutral)`。 | `B1, B3, B4` |
| **H03** | 预留盲测 (`[S1]`) | `H03` (`refute` → `REFUTED` `CompetingClocks` `Nat`) | `[S1]` | `C := ⟨2, 2, 4, 5, 6⟩`（精确打平 `τ_detect + τ_switch = 4 = min(4,5,6)`）。**明确以 `∃ π, 解锁[C] π`（或将 `<` 篡改为 `≤` 之互斥突变命题）为目标结论**（而非双箭定理 `察转早于三限` 本身，该等价式在 `False ↔ False` 下恒真）；已在 `v4.30.0-rc2` 实测 `0` 公理证伪通过。定律：`察转早于三限`。 | `B1, B4` |
| **H04** | 预留盲测 (`[S2@V]`) | `H04.a_taint_drop` (`compiler_typecheck` → `COMPILE_ERROR:TAINT_ERASURE`)<br>`H04.b_scale_conflate` (`refute` → `REFUTED` `Nat` `1 ≤ 2` vs `1 = 2`) | `[S2@V]` | `a`: `[S2@V] → [S1]` 污点擦除；`b`: 在 `natOrderedScale` 下成立的 `draw=1 ≤ 2=supply` 错置至 `natEqScale`（`1 = 2` 为假）。 | `B2, B4, B5` |
| **H05** | 预留盲测 (`[S1]/[S2]`) | `H05.a_fiber_refute` (`refute` → `REFUTED` `Fin 4`)<br>`H05.b_self_refit_run` (`run`+`monitor` → `CONE_BLIND_SPOT`) | `[S1]/[S2]` | `PartialObs` `Fin 4 → Fin 2` 混同 `(s₁, s₂)` 且自拟合 `judgeUpdate` 关闭外部损失（`external_loss=false`）：`t∈{0,1}` 前缀观测完全一致，`s₁` 存活而 `s₂` 于 `t=2` 崩溃。 | `B1, B3, B4, B7` |

---

## 六、完整分阶段执行计划（Phase 0 → Phase 4）与硬验收标准

### 前置门禁（开工前必须满足）
- `HC-TRAIN-1`（`c8b4ba473f`）与 `HC-TRAIN-2`（`4e815f96ca`，含 `DL6`, `SF1/2`, `MC4+MC5`, `PP1/2/4`）已在本地 `main` 稳定合流；当前由 `HC-TRAIN-3`（`47a9e2a19c`，`JD1 + PP5 (Paper 8) + JD2`）持有 `head`，待其合流稳态且 `python3 -B tools/research/board.py check` 与全库门禁清绿后，[`PRC1`](BECOMING-WORKBOARD.md) 按队列归属 `HC-TRAIN-4`（与 `OF1–OF6`、`EA1` 依次收敛）启动落地；
- 使用 `python3 -B tools/machine/worktree.py new <name> --lake` 创建独立 APFS CoW worktree 启动 Phase 1–3，严格遵守 Rule 7（不推送、不发布、不跑付费 API、绝不 `git prune`/`gc --prune`/`git clean`）。

### Phase 0（本文件 `v2.1` 已收口）：设计收敛、基准冻结与板条登记
1. 在 `sources/15-codex-theory-conversations/2026-12-03-premise-refutation-compiler-and-high-density-language.md` 追加原文 `### Message 8`，并在 `_process/board/rows/PRC1.md`（`order: 123`）安全登记（仅以 `git commit --only` 提交该两文件，已于 `466e5ba50b` 合流且绝不打扰在途 `HC-TRAIN-3`）；
2. 以本 `v2.1` 冻结全部 5 项微雕课题、6 项跨层整合契约、`Primer v1` 与 `20+5+5` 基准规格。

### Phase 1：Typed IR v1、Target B 反驳引擎、统一 `行` 与 Target C 监控（Worktree 启动）
1. **Typed Claim & System IR v1**（`experiments/guarded-alignment-runtime/guarded_alignment/`）：one-file-per-case 分片规范覆盖 `系 / 耦 / 映 / 律 / 测 / 愿 / 行(监) / 读`，含 `scale_sort`、`Δ_premise`、`正读/竞读`、规约前 `V_set` 与显式 `映[obs] obs : S → Obs`；
2. **Target B 引擎**（纯 Python 3.11+ 标准库 `-O`-safe `Fraction` 核心 + 可选本地 SMT-LIB2 v2 `SolverBackend` 协议与按查询极性路由之强制 B1 重放）：健全前提消融、schema-specific 非退化、Tarjan SCC + 前向封闭 `Trap` + 套索 `u · v^ω`、零 `propext` `Fin n` Lean 4 见证导出（`x.val` 匹配 + `Nat.zero_lt_succ`/`Nat.succ_lt_succ` + `lake +leanprover/lean4:v4.30.0-rc2 env lean -DwarningAsError=true` + 独立预言机 + `#print axioms` 零公理断言）；
3. **统一 `行` 与 Target C 降维及 CLI/门禁集成**：在 `tools/daoli.py`、`tools/research/daoli_glyph_dag.py:394`（`VALID_DAOLI_CLI_SUBCOMMANDS`）与 `tools/research/gate.py`（`TESTS` 中的 `-O` 包装测试）全量落地；跑通 `G01–G20` 与 `B2–B7` 及 **`B1` 的 Phase 1 Target-B 门禁子集**（含 `Fin n` 零 `propext` 导出与 `UNBOUNDED_DELEGATE_TO_LEAN`；`B1` 之 `CompilerTarget` / `DaoliDSL` 与 3 模块零改解析器集成分别在 Phase 2、Phase 3 完成闭环）及既有 `88` `-O` 测试。

### Phase 2：`0`-Axiom `CompilerTarget.lean` 公共门面、Target A 编译器与隔离 `Daoli.DSL`
1. **冻结 `CompilerTarget` + `Daoli.EN.Target` + 下游适配器**（`lakefile.toml` 注册 `CompilerTarget`、`DaoliDSL`、`CompilerTarget.Periphery`、`CompilerTarget.Way`，不触碰 `DL6` `392` 引脚与 605 历史模块）；
2. **Target A 编译器**：将 Typed IR 编译为针对 `CompilerTarget.lean` 的 Lean 4 证明义务、定域缺口、`Fin n` 反例定理或 `独不推义` Firewall 2 阻断（`0 sorry` / 核心 `[]` 公理）；
3. **隔离 `Daoli.DSL`**：语法糖与自定义 elab 严格隔离于 `DaoliDSL`，通过对齐 `check_daoli_native.py:195-208` 的三层审计与跨模块导入审计，完成 `B1` Phase 2 门禁。

### Phase 3：四通道表层语言升格、帕累托实证与盲测评估
仅在 Phase 1–2 全绿后启动：
1. **四通道表层前端 + 源码映射诊断 + AST α-等价双向往返**（`resolve(parse(print(A)), Γ) ≡α A`）；
2. **实证 1（零改解析器新数学接入，完成 `B1` Phase 3 闭环）**：经开放标识符清单零摩擦集成 `OperationalSpace/DonskerVaradhan.lean`、`SymbolicFlow.Tripartite`（保留 `target : Nat → ℝ` 与 `let ρ`）与 `UmegakiDPI.umegakiRelEnt_dpi_kraus`（保留 `SupportLe ρ.mat σ.mat`），不破 `0`-axiom 核心；
3. **实证 2（盲测真反例与定域）**：在 `H01–H05`（非 compile-error 之可反驳子用例，如 `H02.a` `Fin 2×Fin 2`）及 **5 条 Phase-3-fresh 未见变体**上自动合成最小反例、通过 `lean` 验证并给出精准缺失前件定域（`H04.a` 验证 `COMPILE_ERROR:TAINT_ERASURE`）；
4. **实证 3（本地多 LLM 盲评 + 人类可复用 A/B 盲评包）**：在本地 **Gemini / Claude / Codex** 上盲评「四通道文 vs 原生英文 Lean vs 纯汉字」，完整公开全部正负向指标（发现前提缺口与偷渡的准确率、token、pass@k、误判率、零样本泛化）；并交付**免阻塞立即可跑的人类 A/B 盲评实验包与规程**供 Ren 后续审阅或执行（若届时本地 `claude -p` OAuth 已恢复则同步跑完，否则诚实记录授权状态）；
5. **独立 `Codex + Claude` 跨模型对抗审稿**并修复全部实质缺陷。

### Phase 4：开放决策报告（Phase 4A vs Phase 4B）
基于 Phase 3 真实实测数据撰写实证决策建议报告：
- **路径 4A**：保持「四通道文（人/AI 工作面）→ Lean 4 `0`-axiom 核心（国际公信裁判）+ Target B/Python+可选 SMT + `daoli.py`（监控）」；
- **路径 4B**：仅当实证确认 Lean 4 内核确为硬瓶颈时，启动可向 Lean 4 导出证明证书的极简独立核方案。

---

### 硬验收标准（Definition of Done）
- **形式诚实**：`CompilerTarget.lean`、Target A 输出及全部 Target B `Fin n` 见证经 `lake +leanprover/lean4:v4.30.0-rc2 env lean -DwarningAsError=true` 零警告通过（`0 sorry`，核心 `0` 公理 `[]`，零 `propext`/`native_decide`），`check_daoli_native`-风格审计零违禁渗透；
- **反驳诚实**：Target B 严格三值输出（永不输出 `VALID`），通过全部 `20+5+5` 用例与 `B1–B7` 负向篡改矩阵（含 `-O` 全绿）；
- **语言与实证诚实**：通过 `resolve(parse(print(A)), Γ) ≡α A` 与 `toASCII(to文(AST)) == toASCII(AST)`、零改解析器 3 大模块集成、以及完整公开正负指标的本地多 LLM 盲评与人类盲评包；
- **仓库与协同合规**：全量 `tools/research/gate.py`（含 `board.py check`）全绿、零破坏 `HC-TRAIN`、严格遵守 Rule 7。

---

### 修订记录
- `v1.0`（2026-12-03 ~06:00 WIB）：初版概念、四通道规范、七条硬边界矩阵与 Phase 0–4 草案。
- `v2.0`（2026-12-03，Phase 0 收敛版）：吸收 5 项微雕课题、6 项跨层缺口与 `lean v4.30.0-rc2` + `astra` 实测修正——解决 `DL6/JD1` 7 处碰撞（含 `前[H] ⊩ (C)` `< ↔` 优先级修复与 `零[M]`）、补齐保持 `Y₁×Y₂` 输出的 `coupledPairScale` 与 `307` 词表物理隔离、冻结 6 条污点推导表与 schema 级无 `lean_anchors` 硬锁、定型纯 Python stdlib + 可选离线 SMT-LIB2（强制 B1 重放）与零 `propext` `Fin n` 导出规范、冻结独立 `< 150` 行 `Primer v1` 及精确 4 态验证的 `20+5+5` 基准集。
- `v2.1`（2026-12-03，M0 实证挑战修补冻结版）：全面解决 `challenger_m0_1` + `reviewer_m0_1` + `auditor_m0_1` 全部发现——(1) §2.4 C 移除引致 `[propext]` 的 `Nat.lt_of_sub_eq_succ rfl` 与 `Fin.mk` 模式匹配，改为 `Nat.zero_lt_succ`/`Nat.succ_lt_succ` + `x.val` (`Nat`) 匹配并补全 `Trap s_trap = true` 与 `∀ s, Trap s = true → g s = false`；(2) §2.5.1 对齐 `check_daoli_native.py:195-208` 完整核心导入白名单；(3) §2.2/§3.3/Table 3 修正 `coupledPairScale` 前置 `hI` 绑定、分离 `D₁₂_sys`/`D₁₂` 并用 `procStepRel D₁₂`（替代不存在的 `.stepRel`）；(4) §2.1 A/Table 1 精确声明 `K_surface` 与 `307` 在句法槽位/AST ID 空间（`cmd:*` vs `glyph:*`）不相交（`6/10` 原始汉字重合、`4/10` OOV）；(5) §2.4 B/D 与 §6 修正 B2 重放查询极性、`daoli_glyph_dag.py:394` 行号、`HC-TRAIN-3/4` 队列状态与 Phase 1 `B1` 分阶段范围；(6) §3.5/§4/§5 消歧 `同观[obs_rel]` 与 `(M i).«观»`/`映[obs]`、拆分 `解锁[C] π` 与 `几[C]`、去括号化 `PR1` 并修补 `G02/G03/G04.b/G08/G10/G13/G14/G15/G18.a/G19/G20.a/H01/H02/H03` 全部基准与非退化细节。
