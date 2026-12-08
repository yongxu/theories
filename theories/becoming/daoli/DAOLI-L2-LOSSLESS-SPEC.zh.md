# 道理 / 智慧形式汉字：L1–L2–L3 三层无损联动规范（Canonical L2 Lossless Spec）

[English README](../../../README.md) · [Canonical Map](../topics/CANONICAL-MAP.md) · [全图无环释字总谱](DAOLI-GLYPH-ATLAS.zh.md) · [原生字数内核](DAOLI-NATIVE-KERNEL.zh.md) · [《道理经》三层对照总典](DAOLI-JING-TRILAYER.zh.md) · [SA 随身态势感知包](DAOLI-SA-CONTEXT.zh.md) · [古典智慧正交总谱](DAOLI-WISDOM-LEXICON.zh.md)

> **设计目标**：在不牺牲一丝一毫 Lean 4 数学严格性的前提下，保留中文单字高密度、跨尺度拓扑可见性。本规范确立 **四阶无损中文形式塔：`字（30 极核 → 239 衍生，共 269 形式字，分 Invariant / Projection / Construction / Orientation 四角色，配 162 字分层非领域词汇基底 = 431 闭集；另于 DAOLI-WISDOM-LEXICON.zh.md 在 Δ|ROOTS|=0 下延展 203 古典智慧字与自动二不推双分）→ 词（AA 叠词态势 / AB 复合词收束与整合，Δ|GLYPHS|=0）→ 句（L1 密文 ↔ L2 汉字+下标/符号无损陈述）→ 证（L3 完整 12/12 Rosetta 原生字数脊梁：DaoliNativeKernel.lean 41 条 0-公理 + DaoliNativePeriphery.lean 10 条算析拓域操作空间 + DaoliNativeSynthesis.lean 10 条构造综合 = 61 条，配 52 个 @[app_unexpander] 与 1:1 Daoli.EN 镜像，并存历史 DaoliL2Core/Periphery 与 27 条零公理 WisdomFirewallBifurcation 声明）`** 之间的同构映射规则与不可跨越的**二不推**协议；[`tools/research/daoli_glyph_dag.py`](../../../tools/research/daoli_glyph_dag.py) Check 14–19 自动锁死 [`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json)（`l2_lean_bindings` / `classical_wisdom_map` / `native_kernel_bindings`）与实仓 `.lean` 之间的 1:1 双向同步、`独` 词法锁、`0 OOV` 闭集与 `12/12` 槽位覆盖约束。

---

## 一、四阶架构与各自边界（为什么四阶缺一不可）

| 层级 | 名称与形态 | 信息属性 | 核心职责 | 严禁越界之处 |
| :--- | :--- | :--- | :--- | :--- |
| **L1a（字层）** | **四角色单字与 DAG**<br>`30` 极核 → `239` 衍生（共 `269` 形式字） + `162` 分层基底（`15` 域无关结构算子 + `27` 逻辑组合子 + `4` 序阶极性 + `13` 有限数词 + `1` 依然未知 + `102` 正交扩展 = `431` 闭集） | **高密拓扑基底** | 严分 `Invariant(176)`、`Projection(49)`、`Construction(41)`、`Orientation(3)`，确立 `AA/AB` 无新增字构词原料。 | 不可把 `Projection` 混成通用规律，不可用 `Construction` 取代 `Orientation`。 |
| **L1b（词与句层）** | **叠词 `AA` + 复合词 `AB` + L1《道理经》密文** | **有损高密态势索引**<br>（压缩比 ~2.3×–10×） | `AA` 叠词刻画持续迭代态势（`步步/代代/阶阶/缓缓/生生`）；`AB` 复合词做边界收束与结构整合（`晦锁/枯锁/察转/止戈/私探/撤扶`），构成随身态势感知上下文。 | 绝不可单独充当证明或实证绿灯；缺少量词顺序、定量阈值与参数前提。 |
| **L2** | **汉字 + 下标/符号无损陈述层**<br>人读下标式（L2-Display）↔ Lean 前端式（L2-Lean） | **对定理陈述 `100%` 无损** | 以 L1 字/词宏为词干，用符号与下标精确补全：**(1) 量词作用域**、**(2) 定量前提契约**、**(3) 推导门 `[前提] ⊢ 结论`**。 | 不内嵌 Lean 完整策略证明项；L2 仅保证“说了精确的话”，真伪仍由 L3 验算。 |
| **L3** | **Lean 4 证明内核层**<br>[`DaoliL2Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliL2Core.lean)（`0` 公理快编） + [`DaoliL2Periphery.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliL2Periphery.lean)（Mathlib） | **`100%` 机器可检真相** | `Core` 层秒级验算 `12` 条严格 `0` 公理定理；算析拓域（`DaoliL2Periphery.lean`）接入连续/量子模块；双层合并由 `DaoliL2.lean` 统一导出。 | 人眼难快速鸟瞰 700+ 文件全局结构，须借助 L1/L2 向上折叠索引。 |

### 三个根本缺口的精确处理结论

1. **量词顺序与变量绑定（Binders）→ 通过 L2 前缀与左向右作用域 `100%` 无损补全**
   - 规定 `∀x, ...`、`∃y, ...` 严格遵守**从左到右绑定**原则（`∀ε ∃δ` 严禁简写省略顺序）。
2. **定量前提与参数阈值（Premises）→ 通过前提门 `[H₁ ; H₂ ; ...] ⊢ C` + 下标契约无损补全**
   - 定量前提是真信息，受不可压缩性约束——不能通过记号“免费消除”，但可以用 **L1 单字宏 + 下标包**把长英文记录折叠 3–6 倍，同时保持前提零遗漏。
3. **构造性证明项（Proof Terms）→ 不强行汉字化，全权委派给 L3 Lean 内核**
   - L2 定理语句在 Lean 中直接编译为其真实类型（`Prop`）；L3 给出完整证明并用 `#print axioms` 审计零自定义公理（核心层 `0` axioms，算析拓域数学扩展按 `periphery-manifest.json` 审计）。

---

## 二、L2 精确文法（BNF）与人机同构双视图

每一条 L2 无损陈述都有两种**一一对应（双射同构）**的写法：给人脑阅读的 **L2-Display（数学下标版）**，以及直接喂给 Lean 4 编译器的 **L2-Lean（方括号记号版）**。

### 2.1 形式文法（BNF）

```bnf
<Statement>  ::= <XiangStmt>
               | [ "[" <Premises> "]" "⊢" ] <Binders> <Prop>
<XiangStmt>  ::= <Glyph> "[∅_dyn]" [ "::" <Note> ]
                 | "⌈验_" <Expr> "⌉ ⊬ 永立"

<Premises>   ::= <Premise> ( ";" <Premise> )*
<Premise>    ::= <BindDecl> | <Prop>
<BindDecl>   ::= <Ident> ":" <Type>

<Binders>    ::= ( ( "∀" | "∃" ) <Var>+ "," )*
<Expr>       ::= <Glyph> <Subscript>* <Args>*
               | <Expr> ("≤" | "<" | "=" | "≠" | "≥" | "+" | "-" | "*") <Expr>
               | <Prop> ("→" | "↔" | "∧" | "∨") <Prop>
               | "¬" <Prop>

<Subscript>  ::= "_" <Atom> | "_{" <Atom> ( "," <Atom> )* "}"      -- L2-Display
               | "[" <Atom> ( "," <Atom> )* "]"                    -- L2-Lean
```

### 2.2 运算符优先级与关联性（与 Lean 4 对齐）

从高到低依次为：
1. **后缀下标 / 参数应用**（`闭[R]`, `距[B](ρ, σ)`，左结合）
2. **前缀否定** `¬`（强绑定右侧原子命题）
3. **算术与偏序比较** `≤`, `<`, `=`, `≠`, `≥`
4. **逻辑合取/析取** `∧`, `∨`（右结合）
5. **逻辑蕴涵 / 等价** `→`, `↔`（右结合）
6. **前提门与量词域** `∀ ... ,` / `∃ ... ,` 及 `[H₁ ; H₂] ⊢ C`（最低优先级，左向右依次包裹整个右侧目标；在 Lean 4 [`DaoliL2.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliL2.lean) 中为避让内置策略关键字 `⊢`，规定同构写为 `前[H₁ ∧ H₂] ⊩ C`，直接脱糖为 `H₁ ∧ H₂ → C`）。

### 2.3 Lean 4 前端解析卫生规则（实编译验证所得）

从 [`DaoliL2.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliL2.lean) 实编译验证中提炼出三条防 `quotPrecheck` 与词法歧义的硬规则：
1. **`⊩` 替身与引号切词规避 `⊢` 保留字**：`L2-Display` 书面使用 `[H] ⊢ C`，对应 `L2-Lean` 前端记号 `scoped notation:25 "前[" H "] " "⊩ " C:25 => (H → C)`（`"] "` 与 `"⊩ "` 必须分开切词，且避开 Lean 内置 `⊢`）。
2. **结构体投影先封为 `abbrev` 再挂 `notation`**：当记号展开右侧包含结构体字段访问（如 `CompetingClocks.τ_detect`）时，直接写入 `notation` 会触发 Lean `quotPrecheck` 报错；必须先抽为一层 `abbrev`（如 `ClocksWindow C`），再绑定 `scoped notation:70 "几[" C "]"`。
3. **`Glyph[下标](实参)` 槽位分离**：针对 `L2-continuous`、`L3-operator` 与多参算子，统一区分静/配置参数 `[]` 与动态实参 `()`，例如 `距[B](ρ, σ)`、`储[D](x)`、`潜[s](q, p)`、`挽[q, K](p)`、`裕[A, st, rm](d)`、`易[A, B]`、`缓[a, s]`，保证高阶函数传参与偏应用无歧义。

---

## 三、全图核心算子与下标双射对照表（跨零公理核与算析拓域支柱）

| L1 单字宏 | 所属域 | L2-Display（人读下标） | L2-Lean（可编译 `scoped notation`） | L3 对应 Lean 原语（实名锚点） |
| :---: | :--- | :--- | :--- | :--- |
| **闭** | 关系素核 (`理`) | `闭_R(P)` | `闭[R] P` | `Becoming.Kernel.Modal.Closed R P` |
| **核** | 关系素核 (`理`) | `核_F(x)` | `核[F] x` | `Becoming.Kernel.Modal.Gfp F x` |
| **控** | 关系素核 (`理`) | `控_P(G, s)` | `控[P, G] s` | `Becoming.ControlKernel.CtrlKernel P G s` |
| **同** | 关系素核 (`理`) | `同_L(s, t)` / `同_q(x, y)` | `同[L] s t` | `Becoming.Kernel.Modal.ContextEq L s t` |
| **细** | 关系素核 (`理`) | `细(W, C)` | `细[W, C]` | `∀ x y, W x y → C x y` |
| **盲** | 关系素核 (`理`) | `盲(Agree, P, C)` | `盲[Agree, P] C` | `Agree u₁ u₂ ∧ P u₁ ∧ ¬P u₂ ∧ 闭[Agree] C` |
| **遗** | 关系素核 (`理`) | `遗(f, ψ)` | `遗[f, ψ]` | `Becoming.Kernel.Diagonal.gap f ψ` |
| **耗/补/储** | 耗散循环 (`理`) | `枯(L, W, ds, T, n, d)` | `枯[L, W, ds, T, n, d]` | `Becoming.UnifiedDrawdown.deficit_bounded_within` |
| **距 / 渠 / 缩** | 操作算核 (`理`) | `距_B(ρ, σ)` / `渠_Φ` | `距[B](ρ, σ)` / `渠[Φ]` | `OperationalSpace.BaseNormSpace.baseDist`, `OperationalChannel.baseDist_dpi` |
| **传 / 孤** | 操作算核 (`理`) | `传_Φ(ρ, σ)` / `孤` | `孤[Φ]` | `OperationalSpace.l3_no_faithful_qubit_pair_broadcasting` |
| **贯** | 算析拓域 · `PassThrough` | `贯_Φ(s, δ)` | `贯[Φ](s, δ)` | `PassThrough.OperationalDichotomy.residualChannel` |
| **潜 / 惊 / 惑** | 算析拓域 · `FreeEnergy` | `潜_π(q)` / `惊(p)` / `惑_读` | `潜[π] q` | `Becoming.FreeEnergy.freeEnergy`, `ExpectedFreeEnergyReals.ambiguity` |
| **易 / 纠 / 枢** | 算析拓域 · `QuantumOp` | `易(A, B)` / `纠_Bell` / `枢(A)` | `易[A, B]` | `QuantumOperatorLayer.IncompatibleObservables.comm`, `BellBlindness`, `SubalgebraBoundary` |
| **挽 / 锐 / 锥** | 算析拓域 · `LayerJoins` | `挽_Petz` / `锐_η(X, Z)` / `锥` | `挽[k, π]` | `QuantumOperatorLayer.PetzRecovery.bayesRecover`, `LayerJoins.unsharp_xz_joint_iff` |
| **返** | 构造法 (`构`) | `返_{P, T}(s)` | `返[P, T] s` | `ConstructiveSynthesis.ReflectiveCapture.OpenFuture P T s` |
| **时 / 几** | 构造法 (`构`) | `几_C` | `几[C]` | `C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind)` |
| **扶 / 占** | 存活性 (`构`) | `扶_{cp, m}` / `占_{cp, m}` | `扶[cp, m]` / `占[cp, m]` | `GenerativeViability.NonPossessive` / `Possessive` |
| **叠 / 戈 / 和** | 叠界 (`用`) | `叠(B₁, B₂)` / `和(止戈)` | `和[p, θ]` | `OverlappingBoundaries.Core.BoundarySystem`, `StoppingConflictDynamics.zhigePush_deters_of_gt` |
| **验** | **一不推 · 验（`验 ⊭`）** | `验_M` / `⌈验_T⌉ ⊬ 永立` | `验[M]` | `Becoming.PremiseRecognition.PremiseMonitor` & `passing_finite_monitors_never_entails_eternal_premise` |
| **独 / 推** | **二不推 · 独（`独 ⊭`）** | `独_律` / `独[律] ⊢ 律 ⊬ 义` | `独[律]` | `Becoming.Kernel.Modal.ParamIndep law` & `Independent.not_entails` |
| **生 / 计 / 愿** | **向〔生〕（`∅_dyn`）** | `生[∅_dyn]` / `计[∅_dyn]` / `愿[∅_dyn]` | *刻意不映射为动力学 Lean 定理* | **零动力学锚点**（由 `独` 保护） |

---

## 四、二不推与向〔生〕在 L2 中的机械硬约束

1. **一不推 · 验（Rule 2 经验对应不可证永立）**
   - 任何涉及 `验[M]`（有限视界健全检核器）在时间窗 `0..T` 均未拒真的实证记录，其 L2 推导门只能输出：
     `[验_M 健全 ; ∀t ≤ T, ¬拒(M, trace_t)] ⊢ ⌈验_T⌉ ⊬ 永立`
   - 绝不允许出现 `[验_M 通过有限前缀] ⊢ 永真` 或 `安全认证`。
2. **二不推 · 独（Evaluative Independence & `∅_dyn`）**
   - 任何动力学定律 `律(d, v)` 凡满足 `独[律] := ∀ d v v', 律 d v → 律 d v'`，且存在持有见证 `律 d₀ v₁` 与反参量 `¬Target d₀ v₀`，必得否定推出：`[独[律] ; 律 d₀ v₁ ; ¬Target d₀ v₀] ⊢ ¬(∀ d v, 律 d v → Target d v)`。
   - **向〔生〕强制隔离标记 `∅_dyn`**：所有 `生 / 计 / 愿` 规范句在 L2 必须显式带 `∅_dyn` 下标（如 `生[∅_dyn]`），向人与解析器双重声明“此句不归属任何力学方程的蕴涵结果”；在 L3 校验脚本 `tools/research/daoli_glyph_dag.py` 中，凡标为 `向〔生〕`（存储键 `normative` / `Stratum-3`）者强制断言 `anchors == []` 且禁止 `理 / 用` 密文误用 `生`。
