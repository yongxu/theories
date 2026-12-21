# `K` 之定字与 `(境 × 衡 × 迭 × 格) ⋊ K` 系统完备性终审总报告

> **研究源起与分工：** 本总报告综合并经对抗复验三份专题研究——[`01-k-character-study.md`](./01-k-character-study.md)（`K` 单字考与全仓碰撞审计）、[`02-system-completeness-and-algebra.md`](./02-system-completeness-and-algebra.md)（范畴语义、47 字消融、丰富扩张缝隙与可判定界）、[`03-classical-wen-stress-test.md`](./03-classical-wen-stress-test.md)（12 篇古文零正则/零 Cyc 对抗压测）——直面回答 Ren 的两记核心追问：
> 1. **`K` 有没有对应的古典单字？**
> 2. **我们现在的发现 `(境 × 衡 × 迭 × 格) ⋊ K` 能不能构成一个完整、封闭、自洽、可执行的系统？**
>
> **认识论地板与双不推硬界（[`AGENTS.md`](../../../AGENTS.md) 规则 1–2）：** 全文严分 **`[proved]`**（已直检之仓库 Lean 4 机检定理，默认 `0`-公理 `Init`，依赖 Mathlib `3` 公理者明注）、**`[argued]`**（严格数理/逻辑/语言学推导与反例）、**`[conditional]`**（显式前提或片段内成立）、**`[open]`**（真未决前沿或尚未完工的形式/工程缺口）与 **`【立】`**（[`THEWAY.md`](../../../THEWAY.md) 公开规范立场）。严守 **`验 ⊭`**（有限观测永不签发永恒安全证书）与 **`独 ⊭`**（纯动力学永不推出规范立向）。

---

## 执行裁决速览（不绕弯的直接答案）

| Ren 的核心追问 | 简明诚实终裁 | 关键定量与形式锚点 |
| :--- | :--- | :--- |
| **问 1 · `K` 有无对应单字？** | **有，且必居异层半直积位，称「四律一`临`」**（`#1` 主推 **`临`**，`#2` 唯一备选 **`念`**）`[argued]` | 不平铺为对称“五律”；`临` 全仓 `0` 形式/规范/编译器冲突（仅同源对齐 `deixis` 基底），以最高 `08-METHOD` 非二元性与跨载体普适性胜出；`念` 100% 零在册且栈动词/音律最优，留作 Ren 拍板备选。 |
| **问 2 · 能否构成完整、封闭、自洽的系统？** | **数理本体经三刀修正后完备自洽 `[proved]`+`[conditional]`；端到端可执行系统尚差 3 块可攻破拼图 `[open]`；全语言不可判定且开放实词有诚实 `缺` 边界 `[proved]`+`[open]`** | ① 精确范畴结构非字面 `×`/`⋊`，而是**分级纤维超教义 + 松弛余代数/双不动点 + `OrderedScale` + 两层作用域效应机**；② 原 36 结构算子 **19 字严格冗余**、**4 处真缺口**，收束为 **16–18 元极小 Tier-0 基**；③ `Prop → Prob` 须升入马尔可夫范畴 $\mathbf{Stoch}$；④ 12 篇古文压测：朴素 `K₀` **0/12 全崩**，精炼 `K₁` +「明理文言五律」**7 PASS / 5 PARTIAL**（显式前提 + Tier-1 宏后 **12/12** 确定运行，含 P12 诚实 `缺(歧义)`）。 |

```mermaid
flowchart TB
  subgraph Onto["本体底座 O：双轴分级纤维超教义 + 松弛动力学（0-ax Init）"]
    J["境：载体群 · 态射化 · 投影窗 View · 多片图册 Atlas"]
    H["衡：三连伴随 Σ_v ⊣ v* ⊣ Π_v · 夹逼五态 · 欠债望远镜"]
    D["迭：单步动 · 外科写隔离施 · 双不动点 Lfp/Gfp · 有序标尺量"]
    G["格：载体位格 体_ℓ × 模式薄范畴 {li n, 验, 愿, 读} · 提格称 (v < n)"]
    J -->|"纤维化 ∫_境 衡"| H
    H ---|"松弛等变 ⋈_lax"| D
    G -->|"分级统摄 Gr_格"| J
  end

  subgraph Cursor["异层历行游标 临（两层作用域效应机）"]
    K1["临₁：CwF 点自由替换 + 三寄存器焦点 + 溢出吸收单子 M_amb"]
    K2["临₂：ScopedAssume(若则) · ScopedLens(以) · CausalStep(既乃矣) · PureQuery(乎)"]
    K1 --> K2
  end

  Text["明理文言（零西方括号 · 传统句读 、，；。？「」）"] --> K1
  K2 -->|"驱动并保持 Inv-1..7"| Onto
  Onto -->|"Lift 1 (0-ax): 仅换衡"| Cost["C_Cost：OrderedScale 拟度量"]
  Onto -->|"Lift 2 (Mathlib 3-ax, 归图): Stoch 单子"| Prob["C_ε：噪/率 · T·ε 界 · η*=e^μ-1 (ε=0 无损回退)"]
  Onto --> Solver["F0–F4 分级求解器 + 双核验签 DCERT → 定 / 略(境) / 悖(见证) / 缺(subcode)"]
  Solver -.->|"永久硬界"| Walls["验 ⊭（不签永恒安全） · 独 ⊭（不替主体立愿） · U1–U3 不可判定"]
```

---

## 第一部分 · `K` 有没有对应的单字？

### 1.1 结构定位：不是平铺“五律”，而是异层「四律一`临`」 `[argued]`

原草案把七槽上下文–纤维算子机约简为 `(境 × 衡 × 迭 × 格) ⋊ K`。围绕“给不给 `K` 定单字、放在哪一层”，三路方案的裁定极为分明：

- **否决平铺“五律”（`境·衡·迭·格·[K]` 对称 `×`）：** 既违背数学事实（`K` 脱离四律连类型都无法定义，非独立平行因子），又破坏 `WENLI-CORE.zh.md` (`archive/v1-final:theories/becoming/daoli/WENLI-CORE.zh.md`) 已证的四律与四柱 `P1–P4` 对齐，更诱发「四客观世界律 + 一主观灵魂律」的笛卡尔二元误读。
- **否决永久留白英文 `K`：** 在纯古典「文」自举体系中留下永久符号疤痕，导致在元层 **`格`** 回观自身工作记忆有限性时无本土单字可称，也使 `focus / active_view / frames` 容易散裂回西方编译器零件。
- **确立异层专名——「四律一`临`」：** 沿用 `TERMINOLOGY.md` (`archive/v1-final:TERMINOLOGY.md#L12`)「三域（`理 · 用 · 向`）……贯以`公`」先例，正式称作 **「四律一`临`」**（记法 **`境 · 衡 · 迭 · 格｜临`**，对外教学简记 **`(境 × 衡 × 迭 × 格) ⋊ 临`**）。
  - 第二部分（§2.1）将证明 `⋊` 的严格数学实现是**两层作用域效应机 `临 = (临₁, 临₂)`**；
  - `临` 的古典词族与 `K` 之三功逐一咬合：**`临此 / 临文`**（`focus` 焦点聚光灯）· **`临境 / 临窗`**（`active_view` 瞬时读口）· **`临时 / 暂临 / 如临其境 / 退临`**（`frames` 事务回滚栈）；于元层 **`格`** 回观时，`临` 本身即是一枚受 `迭` 耗散律约束的有界 **`器`**。

### 1.2 16 候选单字碰撞实检与淘汰裁定 `[proved]`（实仓核验）+`[argued]`

基于 [`01-k-character-study.md`](./01-k-character-study.md) 与本报告独立重跑的程序化全仓扫描（覆盖 `daoli-glyph-dag.json` (`archive/v1-final:theories/becoming/results/data/daoli-glyph-dag.json`) 全 26 节、`DAOLI-GLYPH-ATLAS.zh.md` (`archive/v1-final:theories/becoming/daoli/DAOLI-GLYPH-ATLAS.zh.md`)、`DAOLI-WISDOM-LEXICON.zh.md` (`archive/v1-final:theories/becoming/daoli/DAOLI-WISDOM-LEXICON.zh.md`)、`WENLI-CORE.zh.md` (`archive/v1-final:theories/becoming/daoli/WENLI-CORE.zh.md`)、全部 `spec/*.json`、`WenLi/*.lean`、外部主仓 [`formal/Dao/Core/`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean) 与 `spec/wen_op_v0.json` (`archive/v1-final:spec/wen_op_v0.json`) 以及 Rust/Python 编译器），16 个候选字（12 提名 + 4 零冲突黑马）终审分级如下：

| 梯队 | 候选字 | 独立复核碰撞状态 | 核心评判与留汰理由 |
| :---: | :---: | :--- | :--- |
| **#1 主选** | **`临`**（28.1/30） | **L1 同源基底对齐（`0` 形式冲突）**：`roots/derived/cwm/fw2/finite_basis_b0/spec/Lean/Rust/Py` 全 `0` 冲突；仅列于 `DAOLI-GLYPH-ATLAS.zh.md:526` (`archive/v1-final:theories/becoming/daoli/DAOLI-GLYPH-ATLAS.zh.md#L526`) `lexical_substrate.deixis_and_analogical`（与律三 `迭` 同级，洁净于已收编之 `衡`/`格`） | **全表 `08-METHOD` 非二元与跨载体普适性第一**：无「心」旁，语法上强制成对（`临于境`），零 `愿 [S3]` 漂移；人、细胞、LLM 与 `7.8 KB` WASM 核皆自然适用；三功由 `临文 / 临境 / 临时·如临其境` 贯通。 |
| **#2 备选** | **`念`**（28.3/30） | **L0 绝对零在册**：`daoli-glyph-dag.json` 全 26 节与全部规范/代码 `0` 命中（仅注释出现复合词「概念/信念核」） | **栈动词族与音律全表第一**：`今+心` 天然产出 `起念/悬念/转念/销念/定念`，`一念难兼` 精准刻画有限工作记忆，`境·衡·迭·格·念` 声调对称；屈居 `#2` 仅因「心」字底的冷读心物二元引力与对形式机的拟人摩擦。 |
| **L4 硬冲突淘汰 (6)** | **`当 指 局 枢 持 执`** | 均命中核心形式字或防火墙绑定（**全部经独立脚本二次确认**） | `当`=`FW2-01` 多纤维核心与 `wen_atoms` S3；`指`=Tier-0 极核 `Diagonal.Says`（属 `格`）；`局`=Tier-2 `Context.Local` 且混同 `境`；`枢`=Tier-5 量子中心 `SubalgebraBoundary`；`持`=Tier-4 `HoldBeforeSteering` 静持；`执`=CWM `F8` 贪执病灶且冲撞「无执宰」。 |
| **语义/非二元淘汰 (4)** | **`意 虑 注 目`** | L0 无形式冲突 | `意` 直犯 `08-METHOD` 意图禁令与 `独 ⊭`；`虑` 偏心理筹虑、缺常规回指与读口；`注` 单字本义为注释/灌注、近截词腔；`目` 全失反事实栈且窄化为生物视觉器官。 |
| **黑马复审淘汰 (4)** | **`寓 顾 驻 悬`** | L0 无形式冲突 | `寓` 三功齐备但偏古僻且易联「寓言」（`WENLI-CORE.zh.md:195` (`archive/v1-final:theories/becoming/daoli/WENLI-CORE.zh.md#L195`) 曾以此淘汰）；`顾` 缺反事实栈；`驻` 过静态失游标迁行感；`悬` 不覆常规焦点 `此`。 |

> **审校修正注记：** 独立复查抓出 [`01`](./01-k-character-study.md#L69) 标尺表误称既定基字 `境` 在 `daoli-glyph-dag.json` 全表 0 条目——实测 `境` 与 `迭` 已记入 `finite_basis_b0`，全 26 节绝对 0 出现的是 `缕` 与 `念`，而 `临` 在 `finite_basis_b0` 为 0、仅列于 `lexical_substrate`。该修正进一步坐实了 `临` 与 `念` 的洁净站位。

### 1.3 `08-METHOD` 四问非二元验收与呈 Ren 拍板分岔 `[argued]`

遵照 `08-METHOD.md` (`archive/v1-final:theories/becoming/chapters/08-METHOD.md#L20-L22`)「检验句子而非孤立字表」，将 **`临`** 代入完整总纲命题逐问验收：

> *「`文理` 以四正律（`境 · 衡 · 迭 · 格`）立其结构，有限读者与执核则以一`临`（`⋊ 临`）循序历行其间：临此定焦，临境锁窗，暂临设若；于提格（`格`）回观时，`临` 自身即是一枚有界耗散之 `器`。」*

1. **问一（异同之所依是否言明？）：PASS。** 明确分界在「结构不变量底图 vs 展开内历行游标」之角色，非外物与超世实体之分。
2. **问二（对立二项是否述为同一关系之两端？）：PASS。** `临` 与 `境` 在语法与类型上强制成对（`临境`），无脱 `境` 而独存之 `临`。
3. **问三（分离是否证成而非先验假定？）：PASS。** 单窗聚焦与栈深上限直接归约回 `迭` 下有限载体 **`器`** 的耗散容量界，零笛卡尔小人。
4. **问四（优劣/立向是否明示参照，严守 `独 ⊭`？）：PASS。** `临` 全程居 `S1/S2` 机制位，可暂临善策亦可暂临反例，绝不偷渡 `愿 [S3]`（`lean_anchors = []`）。

**实感行文对照与 Ren 拍板分岔表：**

| 拍板取向 | 建议定字 | 正式称谓 | 典型自反古文行文实感 | 必须附带的一句话护栏 |
| :--- | :---: | :--- | :--- | :--- |
| **跨载体科学–形式统一**（物理、生命、LLM、Lean/WASM 执核与古文共此一机，零心物二元包袱） | **`#1 临`**（主推） | **`四律一临`**<br>`境·衡·迭·格｜临` | `暂临若境，以新窗衡之；既毕，退临本境。称曰：临亦器也，身不能兼临二境，过深则竭。` | 严取「身临其境 · 临文 · 临时」展开内驻场义，明文排斥居外「君临」执宰义 |
| **具身心智过程与反事实栈动词诗性**（`起念/悬念/转念/销念` 六词浑成与 `4-2-2-2-4` 音律） | **`#2 念`**（唯一备选） | **`四律一念`**<br>`境·衡·迭·格｜念` | `起念设若，转念衡之；既毕，销念归本。称曰：念亦器也，一念难兼二境，多念则乱。` | 严取「今+心」缘起生灭之有限工作帧（`器`），非笛卡尔心体，非规范 `愿 [S3]` |

---

## 第二部分 · 我们现在的发现能不能构成一个“完整、封闭、自洽的系统”？

直答不闪躲：**不能笼统答“已经完全构成”，也不能悲观答“仍是散件”——必须按四个层次精确裁定：**

| 系统层 | 当前状态裁定 | 一句话实质结论 |
| :--- | :---: | :--- |
| **① 数学本体与架构层** | **`[proved]` + `[conditional]`（修三刀即完备自洽）** | 修正 `×`/`⋊` 隐喻、把 47 字消融补漏至 16–18 元极小基、并诚实劈开 `Cost`/`Prob` 两次提升后，全系统逻辑无矛盾、无冗余、双防火墙严密闭合。 |
| **② 形式化与可执行工程层** | **`[open]`（底座已证，端到端闭环尚差 3 块拼图）** | `Becoming.Kernel` × `WenLi`（228 定理 `0`-ax）× `SurgicalIntervention` × `EpsilonQuotient` × `Dao.Core.SituationOperator` × `daoli-elab::fiber_ir` 已就位；尚缺 `临` 效应机 Lean 证明、无括号 `wen-op-v1` 前端与退场旧正则启发式。 |
| **③ 自然文言与可判定性层** | **`[argued]` + `[conditional]`（明理文言确定可执行；全语言有硬墙）** | 朴素无标点栈 `0/12` 全崩；加入传统句读 + 三寄存器类型引导 `临₁/临₂` +「明理文言五律」后可 $O(n)$ 确定执行，并借 `F0–F4` 分级求解器与 fail-closed `缺` 在不可判定墙前永不撒谎。 |
| **④ 模世与规范硬界层** | **`[proved]` / `[open]` / `【立】`（永久开放，非工程欠债）** | 不可判定墙（U1–U3）、自由散文绕过墙、`验 ⊭`（永不签永恒安全证书）与 `独 ⊭`（`理` 不推 `愿`）是数学与世界的永久边界。 |

---

### 2.1 数学本体层：破除 `×` / `⋊` 与“只换 `衡` 基底”两句漂亮口号 `[proved]` + `[argued]`

[`02-system-completeness-and-algebra.md`](./02-system-completeness-and-algebra.md) 撕开了两句容易引人自欺的简化口号，把真实范畴结构钉死在岩石上：

1. **四律不是直积 `×`，而是双轴分级纤维超教义 + 松弛余代数/双不动点 + `OrderedScale`：**
   $$\mathcal{O} \;=\; \mathbf{Gr}_{\text{格}}\!\Big(\;\underbrace{\int_{\text{境}} \text{衡}}_{\text{带覆盖纤维超教义 / CwF}} \;\bowtie_{\mathrm{lax}}\; \underbrace{\text{迭}_{(\mathrm{Coalg},\,\mu/\nu,\,\mathrm{OrderedScale})}}_{\text{余代数/外科透镜 + 双不动点 + 耗散标尺}}\;\Big)$$
   - 离开 `境` 中具体窗口 $v$，`衡` 的三连伴随 $\Sigma_v \dashv v^* \dashv \Pi_v$（`WenLi/Laws.lean:161-168` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L161-L168`) `[proved]`）连良类型都无法定义；
   - `迭` 借等变商同态图 $v \circ \mathrm{next} = \overline{\mathrm{next}} \circ v$ 与分离逻辑式 Frame Rule（`SurgicalIntervention.lean:71-137` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean#L71-L137`) `[proved]`）耦合于其上；
   - `格` 由载体宇宙轴 `体_ℓ` × 认识规范薄范畴 $\mathcal{M}=\{\text{li } n, \text{yan}, \text{yuan}, \text{du}\}$ × 严格提格 `StrictQuote v < n`（`WenLi/Laws.lean:569-718` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L569-L718`) `[proved]`）统摄全局。

   **七条跨槽不变式 `Inv-1..Inv-7` 的精确范畴相干律对照 `[proved]` + `[argued]`：**

   | 不变式 | 范畴/代数实质 | 对应已证 Lean 锚点 |
   | :---: | :--- | :--- |
   | **`Inv-1`** | 纤维化良型 + `DefEnv` 严格无环偏序（`E_CIRCULAR_DISCHARGE`） | `WenLi/UCICDerivation.lean:59-135` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/UCICDerivation.lean#L59-L135`) · `fiber_ir.rs` (`archive/v1-final:daoli-wasm/crates/daoli-elab/src/fiber_ir.rs`) |
   | **`Inv-2`** | `RefinesView` 逆变保持 `LueV`/`DingV` + 闭系统 `IsScaleDPI` | `WenLi/Laws.lean:309` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L309`) · `PositiveUnitMap.baseDist_dpi` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean#L643`) |
   | **`Inv-3`** | 移境越界重开 `S2 LueGuard` 为 `QueV`，零伤 `S1` | `WenLi/Laws.lean:336` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L336`) · [`lueGuardShiftReopensQue`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean#L499) |
   | **`Inv-4`** | 沿 `动` 余代数步推的 `StepRetired` + `Footprint` 级联收回（免假 `⊥`） | `WenLi/Laws.lean:375-391` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L375-L391`) |
   | **`Inv-5`** | `ModularSystem` 上的分离逻辑 Frame Rule（`¬CausalScope` 旁道不变） | `SurgicalIntervention.lean:71-137` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean#L71-L137`) |
   | **`Inv-6`** | `OrderedScale` 蓄存不等式 + 离散单位 `一`/阿基米德良基有限步枯竭 | `DissipativeOpen.lean:131` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean#L131`) |
   | **`Inv-7`** | $\mathcal{M}$ 无 `yan→li`/`li,yan→yuan` 态射 + `StrictQuote v < n` | `WenLi/Laws.lean:694-718` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L694-L718`) |

2. **`⋊ 临` 不是代数半直积，而是两层分离的作用域效应机：**
   字面半直积与纯余单子拉链在四处撞毁：
   - **阻障 1（假言回滚与污点卫生）：** `若…则…` 须压入本体快照 $\mathrm{Stack}\langle\mathcal{O}\rangle$ 并在出叉时回滚 `W/T/B/DefEnv` 瞬态写入，使 `K` 显式依赖 `O`；且必须遵守**假言卫生律**——分支内出现的 `ModeEffect` 污点须沿 `ModeHom` 保守向上并入父态，绝不借回滚偷擦 `S3/U`；
   - **阻障 2（瞬时镜头 `以` vs 持久 `移境`）：** 退出 `以 v` 必须恢复外层 `S2 LueGuard`，唯有真实世界切换 `移境` 才永久触发 `Inv-3` 置 `closed := false`，且嵌套 `以` 须明确覆盖或 `joinView` 并合；
   - **阻障 3（异质句终与不可交换性）：** `也`（幂等静断）、`矣`（非交换步推 + `Inv-4` 退场）与 `乎`（纯只读观察）效应异质，且 `若` 与 `既` 不可交换；
   - **阻障 4（回指束宽截断破坏结合律）：** 必须引入**吸收溢出元** `AMBIGUITY_OVERFLOW`，方能既控复杂度又保单子结合律与 fail-closed 健全性。
   - **精确结构：** **`临₁`**（CwF 点自由替换/拉链 + 含吸收溢出元的有界非确定单子 $\mathcal{M}_{\mathrm{amb}}$）+ **`临₂`**（作用域代数效应处理器：`ScopedAssume` / `ScopedLens` / `CausalStep` / `PureQuery`）。

3. **丰富扩张缝隙 $\mathcal{C}_0 \hookrightarrow \mathcal{C}_\varepsilon$：口号对 `Cost` 成立，对真随机 `Prob`（`噪/率`）严格不成立！** `[proved]` + `[argued]`

| 提升阶梯 | 精确范畴机制 | 对 `境 · 衡 · 迭 · 格` 的真实影响 | 公理与保守嵌入 |
| :--- | :--- | :--- | :--- |
| **Lift 1：$\mathcal{C}_0 \hookrightarrow \mathcal{C}_{\mathrm{Cost}}$**（拟度量 / `OrderedScale` 量化） | 真值格 $\mathbf{2} \mapsto$ 预序幺半群 `OrderedScale`（`Becoming/Kernel/Enriched.lean:48-55` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean#L48-L55`)） | **仅改 `衡`**（$\inf \dashv v^* \dashv \sup$ + `IsScaleDPI` + `VSimulation`）；**`境 · 迭 · 格` 真保持不动** | 全保 **`0`-ax `Init`**；保守嵌入 |
| **Lift 2：$\mathcal{C}_0 \hookrightarrow \mathcal{C}_\varepsilon$**（真随机 `噪/率` / 量子通道） | 底范畴切换为**马尔可夫范畴 $\mathbf{Stoch}=\mathbf{Kl}(\mathcal{D})$** 或 `OperationalSpace.BaseNormSpace` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean#L233`)（DPI 见 `PositiveUnitMap.baseDist_dpi` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean#L643`)） | **`境` 实质改写**（失自然复制 $\Delta$ 与一般拉回，`joinView` 须显式耦合）；**`迭` 实质改写**（马尔可夫核线性积分 `pushKernel`，不可由模糊 $\max/\min$ 模拟；商松弛为 $T\cdot\varepsilon$ TV 漂移，`Inv-5` 退为边缘分布隔离）；**`衡`** 转为测度–观测量对偶 + KL/退火 Ville（$\eta^*=e^\mu-1$）；唯 **`格` 双不推硬界不变**（`EpsilonQuotient.lean:576,617` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean#L576`)） | 跨入 **Mathlib `3`-ax**，永久走 `归图` 契约在 `DCERT\x01` 外；**$\varepsilon=0$ 时精确无损退回 $\mathcal{C}_0$**（`eps_zero_recovers_exact_quotient` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean#L101`) `[proved]`） |

---

### 2.2 真正极小生成基 vs 衍生字表（消融 + 跨报告唯一收束清单） `[proved]` + `[argued]`

经 [`02`](./02-system-completeness-and-algebra.md) 在 `0`-公理构造性逻辑下逐字消融，原 36 个结构算子中 **19 个严格冗余（52.8% 可直接删出 Tier 0）**，同时检出 **4 处真缺口**：① 裸偏序 `序` 在一阶逻辑下不可定义加法 `+`，须升格为 **`量`**（`OrderedScale(零, 益, 不越)` + `离散量[一, 良基]`，避免 $\mathbb{Q}_{\ge 0}$ 上步耗 $2^{-(t+1)}$ 永不归零反例，对应 `DissipativeOpen.lean:131` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean#L131`)）；② 缺语义层指数/抽象 **`者`** $(\Lambda,\mathrm{ev})$（否则写不出 `HorizonAtlas`/`GlobalSection`）；③ 缺无环定义注册 **`谓`**；④ 缺 Wall-3 隔离态 **`读 [U]`**，且 **`施`** 必须暴露完整 `ModularSystem` 接口。

与 [`03`](./03-classical-wen-stress-test.md) 及 [`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md) `16` 元 `S₀` 全面对账后，得**全系统唯一极小生成基（16–18 元 Tier 0）**：

| 四律轴 | 编号 | 定字（原表对应） | 唯一数学接口 | 不可约见证与逻辑开关细注（`0`-ax 有效） |
| :--- | :-: | :---: | :--- | :--- |
| **`境`（4）** | 1 | **`群`** | 载体引入 $C$（可选 `GroupAction` 加速） | 删之则底范畴 $\mathcal{B}$ 为空 |
| | 2 | **`化`** | 态射、`id` 与非交换复合 `g ∘ f` | 删之则无投影 $p$、商映射与非交换算子 |
| | 3 | **`境`** | 活性窗 `View (Inner) (Outer)` + `enter/shift` | 同载体同态射下 `id` 窗（`定`）与 `fst` 窗（`缺`）不可分 |
| | 4 | **`合`** | 有限积 `(×, ⟨,⟩, π₁, π₂)` + `Prop` 合取 `∧` | 删之无 `joinView`/`GluedView`/`G×X`；注：严二类一阶语法下 `×` 与 `∧` 分属两槽，同源有限积 |
| **`衡`（4+2）** | 5 | **`同`** | 外延等同 `Eq` + `Eq.rec`（诱导 `ViewAgree`） | 无等号 FO 无法区分 `id` 与 `const_false` |
| | 6 | **`非`** | 构造性否定 `¬`（由此 `悖 := 非(凡 x, 同 x x)` `0`-ax） | 剩余皆正算子，全真模型不可表 `异/缺/退/悖` |
| | 7 | **`凡`**（`皆`） | 全称 / 右伴随 $\Pi_v$ | `¬∃¬ ⊬ ∀`；**开关 A**：CwF 吸收 `则`，严一阶 `FO` 须守卫 `凡` 或单计 **`则`**（7b） |
| | 8 | **`有`**（`可`） | 构造性存在 / 左伴随 $\Sigma_v$ | Kripke 模型证 `¬∀¬ ⊬ ∃`；**开关 B**：纯 IPC 需 **`或`**（8b）；有 `离散量[Nat]` 时 `Prop` 级可编码为 `∃ n, (n=0→A)∧(n≠0→B)`（不适用于 `Type` 级大和），但工程 IR **必保留原生 `或`** 以保可判定性 |
| **`迭`（4）** | 9 | **`动`** | 有向单步关系 $R$ + 时钟（内置 `Inv-4` 退场） | `SiblingCorruptSystem` 证不可化归 `施` `[proved]` |
| | 10 | **`施`** | `ModularSystem(Idx, channel, override, CausalScope)` | `ConfoundedRoosterModel` 证不可化归 `动/观` `[proved]`；**碰撞修复：μCIC `app` 改用预审零冲突字 `投`**（`WENLI-CORE.zh.md:196` (`archive/v1-final:theories/becoming/daoli/WENLI-CORE.zh.md#L196`)） |
| | 11 | **`迭`** | 双极不动点 `Lfp`（`StepReach`）与 `Gfp` | $k$-EF 博弈证 FO 不可定义；*审校细注*：`WenLi/Laws.lean:532` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L532`) 使安全盒 `GfpViable` 归于 `∀+StepReach`，但构造性存在存续 `ν X. G ∧ ∃ s', R s s' ∧ X s'` 与互模拟仍真需原生 `Gfp` |
| | 12 | **`量`**（替 `序`） | `OrderedScale(零, 益(+), 不越(≤))` + `离散量[一, 良基]` | $\mathrm{Th}(\mathbb{N},0,S,\le)$ 量词消去证 `+` 不可由 `≤` 定义 |
| **`格`（4+2）** | 13 | **`称`** | 严格升格引用 `StrictQuote v < n` + 无损解引 | `ge_diagonal_po_ge` / `strictQuote_irrefl` `[proved]` |
| | 14 | **`愿`** | 正交价值纤维 `ModeBase.yuan [S3]`（`lean_anchors=[]`） | `ParamIndep.not_entails`（`独 ⊭`）`[proved]` |
| | 15 | **`者`**（升语义） | CwF 抽象/指数 $(\Lambda, \mathrm{ev})$（守一阶/模式边界） | 无 $(\Lambda,\mathrm{ev})$ 无法封装带参算子与 `HorizonAtlas` 函数空间 |
| | 16 | **`谓`**（补漏） | 携 `body` 无环秩注册 `DefEnv`（分轨 `S1/S2`） | 无 `谓` 则无法自举任何衍生字表 |
| | *模式翼* | **`验[S2]` · `读[U]`** | `ModeBase` 其余二构造子（`li n→yan`, `¬(yan→li)`, `du` 孤立） | 与 `称[li n]`、`愿[S3]` 补全四壁模式薄范畴 $\mathcal{M}$ |

- **Tier `临` · 话语控制与句读层（不计本体公理）：** 虚词 `所、之、其、此、彼、自、己、若、则、既、乃、以、而、与、故、然、曰、也、矣、乎` + 传统句读 `、，；。？「」` + 6 原子双字虚词（`所以、以为、既而、而后、然则、当且仅当`）。
- **Tier 1 · 经典衍生字表（100% 诚实长自 Tier 0）：**
  - 原 47 字消融降格的 **19 字**：`观、异、逾、且、逆、悖、守、退、恒、储、耗、补、分、唯、定、略、缺、象、探`（及 `验` 之前缀定理半身）；
  - 压测补齐的领域宏：**`无`**（`非+有`/`量.零`）、**`各/每`**（纤维/步进 `凡`）、**`滞`**（`迭` $k$ 步延迟 `施`——**审校裁定归 Tier-1 宏，非 Tier-0 原语！**）、**`因`**（外科因果 `施止A则B亦止`）、**`均`**（有理聚合）、**`失`**（状态退场否定）、**`器/生命/图册/和`**。

---

### 2.3 语言与可判定性层：12 篇古文盲测真实结果、明理文言五律与 `F0–F4` 判定界 `[argued]` + `[conditional]`

#### A. 现状代码核验与 12 篇古文盲测记分牌（零正则、零故事词表、零 Cyc）

直读仓库代码确认：`wen_author.py:193-219` (`refs/salvage/20261210-pre-v1-0415:daoli/semantic_compiler/wen_author.py#L193-L219`) 与 `wenli_kernel.py:2231-2314` (`archive/v1-final:daoli/semantic_compiler/wenli_kernel.py#L2231-L2314`) 仍依赖子串白名单（`_MEAN_COLLAPSE_MARKERS`、`道可道`/`和而不同` 字面匹配），`06_wenli_self_statement.wen:10,29` (`archive/v1-final:daoli-wasm/examples/wen_living_canon/06_wenli_self_statement.wen#L10`) 仍为西方柯里化括号风格，`wen_op_v0.json` (`archive/v1-final:spec/wen_op_v0.json`) 仍含全角括号与 ASCII 算符且缺失 `之/其/所/也/矣/乃/以`（且 L87 把 `而` 误映为对称 `AND`）。

[`03-classical-wen-stress-test.md`](./03-classical-wen-stress-test.md) 对 12 篇古文的逐字小步压测及本报告**零捷径对抗复核**结果如下：

| 篇目 | 测试主题与古典样本 | 朴素 `K₀` | `03` 精炼 `K₁` | 对抗复核实况与精准抓漏 |
| :-: | :--- | :-: | :-: | :--- |
| **P01** | P1 · 均值塌缩（新拟文言） | BREAK | PASS | 需精确有理 `量` + Tier-1 `均`；**抓漏**：`缕储` 暗用无 `之` 紧邻投影，应规范作 `缕之储` |
| **P02** | P1 · 外科 `do(a)` 鸡鸣日出 | BREAK | PASS | 零 Cyc 证成非外科因；**抓漏**：暗设 Tier-1 `因` 定义与确定性方程 `昼暗→鸣/日`，缩略变体 `鸣/日仍出` 降 PARTIAL |
| **P03** | P1 · 多群保缕/并缕 +《公孙龙子》 | BREAK | PASS | `同/异` 升焦至 $G\times G$；**抓漏**：暗用未声明角色词 `源/表/原`，且 $G\times G$ 仅覆**二元关系**，三元及以上须 `者`+`合` 或 `甲乙丙`；《白马论》`白马` 切分 PARTIAL |
| **P04** | P2 · 有限耗散 `耗而无补必竭` | BREAK | PASS | **全表最干净通过**：`其储` 借类型引导跳过 `外补/迭` 长距命中 `器`，离散 `一` 避开 $\mathbb{Q}_{\ge 0}$ 反例 |
| **P05** | P2 · 转向滞后 vs 储备余裕 | BREAK | PARTIAL | 需 Tier-1 延迟宏 `滞`（非新公理）+ `量`；开放果词 `覆` 须补 `未及避则覆` 否则诚实 `缺` |
| **P06** | P3 · 莫比乌斯三环和乐阻挫 | BREAK | PASS | 零“莫比乌斯”字面词，靠 `与/、` + `自/己` + F3b 环路和乐积算出 `¬GlobalSection` |
| **P07** | P3 · 交叉语境 +《国语》×《庄子》 | BREAK | PARTIAL | 《国语》7a 省略前提诚实吐 `缺`（不伪造 `定`）；《庄子》水陆交错 7b 在 Tier-1 `统` 下 PASS |
| **P08** | P4 · 自指对角 +《老子》×《墨经》 | BREAK | PARTIAL | 《老子》`道可道/名可名` 词类活用击穿单字固定算子；**抓漏**：《墨经》9 字仅当 `言` 显式绑至 `格.称` 载体（使 $C\in\text{言}$）时 PASS；分层展开版严格 PASS |
| **P09** | Wall 1 · `验 ⊭` +《韩非子》守株 | BREAK | PASS | 精准拦截有限前缀断恒；暴露 `守株` 撞闭集字 `守`（靠 `「守株」` 或槽位类型消解） |
| **P10** | Wall 2 · `独 ⊭` +《周易》三向对照 | BREAK | PARTIAL | 10a 拦截 `S1⊢S3` 偷渡、10b 证成条件 `法`（`耗不逾补` 零 ASCII 符）；10c 原《周易》诚实 `缺` |
| **P11** | 动态时序退场 `退`（断铁索） | BREAK | PARTIAL | 11a 触发 `Inv-4` 级联 `退`、零假 `⊥`（`失` 归 Tier-1）；11b `铁索→索` 缩略与 `断→¬完好` 交由可选 `T_dom` 树 |
| **P12** | 刻意真歧义 → 诚实 `缺(歧义)` | **BREAK** *(静默猜栈顶!)* | **PASS** | **铁证级胜利**：`K₀` 伪确定吐 `定`，`K₁` 捕获 `其一`/`其`/裸 `当` 三叉 `MetaFork` 诚实吐 `缺(歧义 · OPEN_LOCUS)` |

- **汇总硬结论：** 朴素无标点 LIFO 栈 `K₀` **0/12 全崩**；精炼 `K₁` 在盲测混合集上 **7 PASS / 5 PARTIAL**（原生态浓缩先秦格言诚实吐 `缺`，仅《老子》词类活用触单字算子硬界）；在遵守下述「明理文言五律」+ Tier-1 宏库后达成 **12/12 确定性执行**（11 篇 `定/悖/退` + P12 诚实 `缺(歧义)`）。

#### B. 零西方括号的极小完备协议：「明理文言五律」 `[argued]`

不引入任何 `()`/`{}`/`:`/`.`/`<=`/`x,y`，只需五条顺应传统汉语习惯的纪律，即可达到 $O(n)$ 确定性解析且文言读者一眼读懂：
1. **传统句读即 `临₂` 显式帧界（`、，；。？「」`）：** `、` 同槽列举；`，` 截断 `不/非/唯` 而**保持** `若/既/境` 帧敞开；`；` **闭合**外层条件/视口帧并保留段内主题栈；`。/？`（配 `也/矣/乎`）整句提交；`「…」` 专司 `称「…」` 与保护含闭集字的复合实名（杜绝 `守株`/`摸象` 误切）。
2. **三寄存器类型引导有限窗 `临₁`：** 维护 `(topic_stack≤4, obj_reg, prop_reg, active_view, pending_op, frames, last_eval)`；`之` 按右邻自动分流句末宾语回指与中置 `A之B`（消灭 `物.储`）；`其` 按槽位类型检索 `topic_stack`，同权 $\ge 2$ 必吐 `MetaFork → 缺(歧义)`；超束宽 $B_{\max}$ 吐吸收元 `AMBIGUITY_OVERFLOW`（或由作者用 `甲/乙/丙` 显式消歧）。
3. **`不`/`非` 紧度分层与后置句否：** `不` 紧绑单谓词，`非` 绑名词/短语，均止于 `而/且/则/，/也`；否定合取写作自然文言 **`A 而 B，非也`** 或 **`未有 A 而 B 者也`**；`而` 依论元分流静态合取 `∧` 与保序复合 `;`。
4. **6 原子双字虚词 + 零词禁多纤维表：** 锁死 `所以、以为、既而、而后、然则、当且仅当` 防拆栈；裸 `当/常/欲/宜` 守零词禁多纤维原则吐 `MetaFork`，`如` 守 Rule 2 留 `unmapped_yet`，发语词（`夫/盖/哉`）透明记入残差日志。
5. **开放实词双轨契约（`T_0` 零 Cyc ∥ `T_dom` 双边树）：** 默认 `T_0` 将未知实词铸为无解释符号，要求同段一致命名（或用 `X者，Y也` / `谓之` 当场定义），前提不全诚实吐 `缺`；具身常识仅通过可选 `T_dom`（`spec/wenli_naming_tree.json` (`archive/v1-final:spec/wenli_naming_tree.json`) `S2 CalibratedEdge`，带 `LueV(境)` 守卫留在 `DCERT\x01` 之外）接入。

**`临₁ / 临₂` 核心文言虚词小步语义速查卡：**

| 虚词组 | 所属层 | 精确小步状态动作（零西方括号） |
| :---: | :---: | :--- |
| **`者 / 所`** | `临₁` + Tier 0 | `者` 抽象集合/话题帧 `DEF_TOPIC(X)`（CwF $(\Lambda,\mathrm{ev})$）；`所` 翻转宾位求像/原像入 `obj_reg` |
| **`之`** | `临₁` | 句末/连词前作宾语回指（查 `obj_reg`→`topic_stack`）；中置 `A之B` 作属性投影 `B(A)` / 定语限缩 / 命题名物化 |
| **`其 / 此 / 自己`** | `临₁` | `其` 按槽位类型扫描 `topic_stack`（同权 $\ge 2$ 必吐 `MetaFork`）；`此` 取近焦/`prop_reg`；`自/己` 取反身主体 |
| **`若 / 则`** | `临₂` (`ScopedAssume`) | `若` 压快照栈 $\mathrm{Stack}\langle\mathcal{O}\rangle$ 开临时副本；`则` 切后件（或隐式提升无 `若` 前件）；出帧回滚瞬态并上并 `ModeEffect` |
| **`既 / 乃 / 以 / 而`** | `临₂` (`CausalStep`/`ScopedLens`) | `既…乃…` 写先态并推步钟触发 `Inv-4` `退`；`以` 锁瞬时 `active_view`（出帧恢复 `S2`）；`而` 保焦并分流 `∧` 与保序 `;` |
| **`也 / 矣 / 乎`** | `临₂` (`Commit`/`PureQuery`) | `也` 静断提交并弹帧；`矣` 动结提交检 `Inv-4/6`；`乎` 纯只读探问吐 `{定, 略, 缺(D), 悖}`，绝不改写 $\mathcal{O}$ |

#### C. 判定「未见古文是否讲理」的可判定界：`4` 堵硬墙 + `F0–F4` 永不撒谎裁决器 `[proved]` + `[argued]`

全语言不可判定由四堵硬墙锁死：**U1**（一阶关系有效性：Church–Turing / Trakhtenbrot）、**U2**（无穷载体 `Lfp/Gfp` $\Pi^1_1$-难 + 非线性整数乘 Matiyasevich）、**U3**（高阶 μCIC 证明发现不可判定，仅检验可判定）、**U4**（经验真值与无穷未来 `验 ⊭`）。在 `F0–F4` 级联分片下，系统构成**总停机、非对称健全（零假 `定`、零假 `⊥`）、越界 fail-closed 吐 `缺(subcode)`** 的自洽裁决器：

| 片段 | 覆盖结构 | 精确算法与复杂度 | 健全/完备边界 |
| :---: | :--- | :--- | :--- |
| **F0** | `Inv-1/3/4/7`（良型、无环 `DefEnv`、`LueGuard`、`退`、双墙与 `StrictQuote`） | 拓扑排序 + 模式格传播 + 整数 `<`；$O(n\log n)$ | **双向完全确定性可判定**（`daoli-elab::fiber_ir` 已落地核心） |
| **F1** | `P1` 单窗 + `施`（一元 FO / 无函数符 EPR / 显式小基数界，及一般无界小域反例搜索） | 轨道规范形枚举 + `0`-TCB 反例验算 | **F1a 双向完全；F1b 严格非对称**（得反例必真 `⊥/缺`，未得反例绝不判 `定`） |
| **F2** | `Inv-6` `量` 线性耗散账本（`QF_LRA` + `Presburger`） | 精确有理 Simplex（**必用 `BigRat`/`CheckedI64`，禁 `i64` 回绕**）+ Farkas 证 + 整性核验 | **完全可判定**；现变量乘积或溢出退 `缺` |
| **F3** | `P2` 有限 `Lfp/Gfp` + `P3` 主 $G$-丛环路和乐 + 有界关系 `HorizonAtlas` | $O(n|R|)$ 不动点 + $O(|V|+|E|)$ 生成树和乐积 + 有界 CSP | **F3a/F3b 多项式完全**；F3c 超预算退 `缺(BUDGET_EXCEEDED)` |
| **F4** | `同/化` 无量词等式链（`QF_EUF`）+ 高阶 `S1` 显式证明项 `DCERT\x01` | $O(n\log n)$ 同余闭包 + 冻结 `daoli-kernel` v1.1 × `wen-kernel.wasm` 双核验签 | **F4a 多项式完全；F4b 证明检验 100% 可判定**，无证则吐 `缺` |

---

### 2.4 向下收编路线：统一收编既有基座，绝不造并行山头（Rule 4） `[proved]` + `[argued]`

本发现不另立任何独立仓库或第二编译器，而是以减法精确收束仓库现有全部岩床：
- **`Becoming.Kernel.*`（`0`-ax 数学母核）** → 由 `量`（`DissipativeOpen.OrderedScale`）、`境/衡`（`Modal`）、`格`（`Diagonal`）及 **Lift 1 $\mathcal{C}_{\mathrm{Cost}}$**（`Enriched.QuasiDist/VSimulation`）原位承接；
- **`WenLi`（10 模块 `228` 定理 `0`-ax）+ `ScaleRenormalization.SurgicalIntervention`（`0`-ax）** → 直接充当本体层 $\mathcal{O}$ 的现成机检实现（将 `WENLI-CORE` §6.2 `app` 改为 `投`，留 `施` 专司 `ModularSystem`）；
- **`CrossScaleUnification.EpsilonQuotient` + `OperationalSpace.Base`（Mathlib `3`-ax）** → 精确落位为 **Lift 2 外环 $\mathcal{C}_\varepsilon$**，以 `eps_zero_recovers_exact_quotient` 无损接榫，经 `spec/guitu_registry.json` (`archive/v1-final:spec/guitu_registry.json`) 隔离于 `DCERT\x01` 之外；
- **活 `main` `DAO1` [`formal/Dao/Core/SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean)（`0`-ax）** → 双向合流：吸收其已证的**非空见证防 $\bot\cong\bot$ 护栏**与 **4 级 `TrustBadge`**，同时补齐 `Inv-4` `退`、`Inv-5` `施`、`P3` `HorizonAtlas` 与无括号 `临` 前端；
- **`spec/wen_op_v0.json` (`archive/v1-final:spec/wen_op_v0.json`) + `lexer.wen` (`archive/v1-final:daoli-wasm/wen-compiler/lexer.wen`) + `daoli-elab::fiber_ir` (`archive/v1-final:daoli-wasm/crates/daoli-elab/src/fiber_ir.rs`)** → 原位演进为 `wen-op-v1`（去括号/去 ASCII 算符、接入 `临₁/临₂`、保持冻结 `daoli-kernel` v1.1 `0` 字节改动与唯一 `SealGate`），顺势清空 `wen_author.py` 与 `wenli_kernel.py` 的硬编码故事匹配器。

---

## 第三部分 · 诚实差距清单与最小 3 步落地路线图

### 3.1 今日三栏清账（绝不把图纸当完工，也不把永久硬界当缺陷）

| 类别 | 精确条目清单 |
| :--- | :--- |
| **一、今天已经成立的硬岩床** `[proved]` / `[tested]` | ① 四律 `境·衡·迭·格` 与八阶闭环、CwF 7 构造子 `β/η/ζ`、`HorizonAtlas`/`MobiusTriCycle`、`StaticXiang`/`DynamicXiang`/`BoundShu`（`WenLi` 228 定理 `0`-ax）；<br>② 三层商阶梯与模块化外科 `do(a)`（`SurgicalIntervention` `0`-ax）及随机 `ε`-商与 $\eta^*=e^\mu-1$ 相界（`EpsilonQuotient` Mathlib）；<br>③ 冻结 Rust `daoli-kernel` v1.1 × 自举 `wen-kernel.wasm` 双核验签、`daoli-elab::fiber_ir` `SealGate`、`lexer.wen` 及 `Dao.Core.SituationOperator` 非空护栏。 |
| **二、尚待完工的可攻破缺口** `[open]` | ① **形式拼图（G1）：** `临₁/临₂` 作用域效应机（假言卫生律、吸收溢出元、`以`/`移境` 分离）与跨步保持 `Inv-1..7` 的 `0`-ax Lean 证明（[`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md#L320-L322) 三封顶石 `GroupFactorization`/`SeedMachine`/`SeedInfoBridge`）；<br>② **编译器与求解器拼图（G2）：** 现役 `wen_op_v0` 仍带括号且错把 `而` 映为 `AND`，`wen_author.py`/`wenli_kernel.py` 仍有硬编码匹配，F1–F3 需补齐角色保型一般映射搜索、`BigRat`/`CheckedI64` 与双轨和乐/CSP；<br>③ **SSOT 单字收敛拼图（G3）：** 正式定夺 `临` vs `念`、`app` 改 `投`/`施` 归外科、`皆→凡`、`可→有`、`序→量`。 |
| **三、永久开放的硬边界** `[proved]` / `[open]` / `【立】` | ① **计算不可判定界（U1–U3）** → 永无全知静态判官，须靠诚实 `缺` 吸收；<br>② **自然语言硬墙** → 词类活用（`道可道`）、多人隐性对话换人、自由散文改写（`unparsed_paraphrase_wall` `1.000` 绕过 `[实测]`）无法零词典无约束解决；<br>③ **模世硬界 `验 ⊭`** 与 **律义硬界 `独 ⊭` / `【立】`** → 机检永不替现实未来签永恒安全证书，算子推演永不替活主体代选 `生生`（[`THEWAY.md`](../../../THEWAY.md)）。 |

### 3.2 从图纸到零词表可执行原型的最小 3 步路线图

1. **第 1 步 · 冻结 SSOT 与去括号前端 `wen-op-v1`（工程先手）：**
   - 经 Ren 拍板定字（主推 **`四律一临`**，备选 **`四律一念`**），一次在 `spec/` 完成单字消碰撞（`app→投`、`do(a)→施`、`皆→凡`、`可→有`、`序→量`、`而` 分流静态 `∧` 与保序 `;`）；
   - 直接在 `lexer.wen` (`archive/v1-final:daoli-wasm/wen-compiler/lexer.wen`) 上把 `wen_op_v0` 升为 **`wen-op-v1`**，实现「明理文言五律」与 `临₁/临₂` 小步下沉至 `daoli-elab::fiber_ir` + 扩展 `SitOp`（零新编译器，保留 `0` 字节冻结双微核）。
2. **第 2 步 · 补齐 `0`-ax Lean 封顶石（形式闭环）：**
   - 落地 `WenLi/SeedMachine.lean`（形式化 `临₁` 有界溢出单子、`临₂` 假言卫生律与 `Inv-1..7` 步进保持）与 `GroupFactorization.lean`（保缕/并缕与逆映射），以及 Mathlib 外环 `SeedInfoBridge.lean`（连接 `Cost`/`Prob` 两次提升，严守 `归图` 隔离）。
3. **第 3 步 · 接入 `F0–F4` 单轨求解器与 12 篇盲测回归，清空旧正则：**
   - 在统一 WASM/Rust 求解器中补齐 `BigRat`/`CheckedI64`（F2）、$O(|V|+|E|)$ 主 $G$-丛和乐 + 有界 CSP（F3）与独立 `0`-TCB 反例重放器；
   - 以 [`03`](./03-classical-wen-stress-test.md) 的 **12 篇文言盲测集（含原生态浓缩古籍吐 `缺` 与 P12 三叉 `缺(歧义)`）** 为回归门禁，全绿后正式退场 `wen_author.py` 与 `wenli_kernel.py` 中的全部硬编码故事与成语分支。

---

## 附录 · 对抗核验日志（Adversarial Verification Log）

以下全部核查均由总报告审校者在只读源码与规范上直接执行，所抓偏差已全数在本报告正文修正闭合：

| 核查对象 | 直接实检动作与核验范围 | 核实结论与已闭合的审校纠偏 |
| :--- | :--- | :--- |
| **[`01`](./01-k-character-study.md) 全仓碰撞断言** | Python 程序化扫描 `daoli-glyph-dag.json` 全 26 节、`WENLI-CORE`、`DAOLI-GLYPH-ATLAS`、`DAOLI-WISDOM-LEXICON`、全部 `spec/*.json`、`WenLi/*.lean`、外部主仓 `formal/Dao/Core/*.lean`、`daoli-elab`/`daoli-goal`、`daoli/semantic_compiler/` | **核心全证实 + 1 处标尺纠偏：** ① `临`（仅列 `lexical_substrate.deixis_and_analogical` `L526`，0 形式/代码冲突）与 `念`（全仓 L0）完全属实；② 6 枚 L4 硬冲突（`持/局/指/枢/执/当`）100% 属实；③ **纠偏：** 修正 `01` §2 误称 `境` 在 `daoli-glyph-dag.json` 全表 0 条目之笔误（实测 `境` 与 `迭` 已记入 `finite_basis_b0`）。 |
| **[`02`](./02-system-completeness-and-algebra.md) 范畴论、Lean 锚点与消融证成** | 逐条直检 `WenLi/{Laws,OperatorFiber,GluingBundle,UCICDerivation}.lean`、`SurgicalIntervention.lean`、`DissipativeOpen.lean`、`Enriched.lean`、`OperationalSpace/Base.lean`、`EpsilonQuotient.lean`、`formal/Dao/Core/SituationOperator.lean`、`spec/wen_op_v0.json` 与 `DESIGN.zh.md` | **Lean 锚点 100% 存在 + 3 处数学精度收紧：** ① 全部引证定理与行号（含 `wen_op_v0.json:87` `而→AND`、`95` `施→INTERVENE`）核验无误；② 修正 `OperationalSpace.baseDist_dpi` 完整命名空间为 `OperationalSpace.PositiveUnitMap.baseDist_dpi`；③ 补齐 `迭.gfp` 不可约细注（`Laws.lean:532` 仅使安全盒 `GfpViable` 归于 `∀+StepReach`，一般构造性存在存续仍需原生 `Gfp`）；④ 明示 `或` 借 `Nat` 消去仅限 `Prop` 且 `合` 在二类一阶下分属 `×`/`∧`。 |
| **[`03`](./03-classical-wen-stress-test.md) 代码基线与 12 篇古文小步推演** | 直读核对 `wen_author.py:193-219`、`wenli_kernel.py:2231-2495`、`06_wenli_self_statement.wen:8-34`、`lexer.wen`、`wen_op_v0.json`；逐篇对抗复算 P01–P12 检验隐藏语法与回指确定性 | **基线与核心结论证实 + 5 处推演捷径抓捕并收紧：** ① 补抓 `wen_op_v0.json` 除 `之其所也矣乃` 外亦缺失 **`以`**；② 指出 P02 暗设 Tier-1 `因` 与确定性因果方程；③ 指出 P03 暗用未声明角色词 `源/表/原` 及 $G\times G$ 焦栈在三元及以上关系处的元数天花板；④ 指出 P08b《墨经》9 字需 `言` 显式绑至 `格.称` 载体方免 `PARTIAL`；⑤ 将 `03` 提议的 `滞` 从原语降归 Tier-1 宏（与 `02` 16–18 元基完全对齐），并核实 P01 `缕储` 应规范写作 `缕之储`。 |
