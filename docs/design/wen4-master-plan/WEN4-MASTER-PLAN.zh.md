# 「文 4.0」终极总蓝图：一字一算子、实时全息信息流与超越 Lean 的活体证明媒介

> **状态**：架构总纲定稿 v3（已全量合龙七路设计 [`01`](./01-operator-algebra-and-info-flow.md)–[`04`](./04-realtime-info-flow-capture-and-workbench.md)、[`06`](./06-open-precondition-fibers-and-complete-capture.md)–[`07`](./07-complete-capture-engine-design.md)、闭合红队审计 [`05`](./05-adversarial-feasibility-audit.md) 并落实 Ren 第一性原理清污：废除字节/行数/位图压缩执念，内核按需演进、每字产出开放无损结构化 `FullGlyphDelta`） · **上游历史基线**：`v1.0/v1.1` `main @ 666decea0f`（`formal/Dao.*` `3,901` 零公理核心常量 · 历史对照 `v1.1` 内核 · 自举 `wen-stage2 == stage3` · `SeedMachineSoundness.lean` `72` 定理 `0` 公理） · **已获 Ren 批准启动 `M0 → M6`**

---

## 引子 · 读懂你的终极愿景

你在上一轮提出了一句直击事物本质的话：

> “文自身，会变成比lean更好的证明机，同时还可以叙事，写史，写自己，图灵完备，同时，每一个字都是算子 - 每一个算子，都对应着一个可以形式化的数学函数，并且整个信息在经过算子时的全部变化，我都要实时捕捉”

紧接着，你又一针见血地追问了两道最深的底线问题：第一，算子不断拆细时，其适用条件越来越有限（如能“拿杯”，不能“拿情”，“拿水”缺盛器，“拿山”逾力界），绝不是固定几个 bit 能装下的；第二，如何从根基上**确保**每一个字/算子对**信息、变化、`子`**的全部影响都被完整捕捉、绝无漏记暗道？

**「文 4.0」的核心洞察，是用减法把全部要求收束为同一个带开放条件纤维的偏态射母方程** `[架构设计]`：

$$\mathcal{T}_g \;:\; \big(\mathcal{I} \;\big|\; \Phi_g(\mathcal{I})\big) \;\longrightarrow\; \big(\mathcal{I}',\; \Delta_g\big), \qquad \mathcal{I}' = \mathrm{commit}(\mathcal{I},\; \Delta_g)$$

其中严格做**双层剥离**：① 固定的 4-bit 只作**认识论「四壁外护栏 `格`」**（`理/验/愿/闻/运`），与具体对象无关；② 决定“什么能被 `拿`、为何 `拿情` 域正交不讲理”的，是**无固定 bit 上限、反单调收窄的开放条件纤维 DAG $\Phi_g$（`PrecondFiberId`）**，且严守**反 Cyc 铁律**（`L0` 零公理核绝不硬编码任何常识词典，只立机制，`拿/情` 活在 `L1` 并随 `探蕴` 动态长细）。再配合**「差分即执行」**（算子只能只读提议 $\Delta_g$，物理拿不到状态写权限），七大愿景自然化为同一条活算子流的五面投影：

| 投影面 | 对应算子流形态 | 它解决的真实问题 |
| :--- | :--- | :--- |
| **超越 Lean 的证明机** | `理 [S1]` 内无括号五习语 + 实时 `F0–F5` 有限反例/有理求解 + 清晰可审的异构三极微核（可按需演进 `v2`） | 写证瞬间看见纤维裂口、最小反例与条件四裁决，而不只收获冰冷的 `type mismatch` |
| **写史（`史`）** | `动/施` 因果演化 + `退` 只增账本 + `验/闻/愿` 分壁 + `覆` 多史源对勘 | 纪年更迭不生伪矛盾、正史与野史物理隔离、多源互搏自动弹出精确 `环戾` 扭结 |
| **叙事（`叙`）** | 多尺度主体 `子`（各自窗 `境_i`、储备 `量_i`、立向 `愿_i`）+ `临` 反事实沙箱 + 经传 `辞曰「…」` | 戏剧反讽与悬念在数学上显现为世界窗与角色窗之间的 **`裂蕴`（`FiberSplit`）** |
| **图灵完备（`运`）** | `立运曰…乃止。` 支持无界递归 `循` 与零浮点系统原语，经单向停机屏障隔离于 `理` 外 | 完整具备通用计算能力；一旦补上良基秩证明，合法升格为 `用` 反哺证明核 |
| **写自己（三层闭环）** | 编译器自举（`stage2 == stage3`）× 微核自写（三极差分）× Wall-4 升格自证（`Sort (u+1)` 证 `Sort u`） | 彻底革除西方括号骨架，同时严守哥德尔边界，绝不靠循环论证给自己发安全证 |

本文采取**“地面活水 + 地下岩床”**写法：正文清透直击机制与实景，数学契约、Rust 类型封禁、开放结构化差分、Lean 声明与验收门禁全部精准钉死。七路底层设计详见 [`01`](./01-operator-algebra-and-info-flow.md)、[`02`](./02-wen4-classical-medium-and-narrative-history.md)、[`03`](./03-better-than-lean-proof-and-turing-architecture.md)、[`04`](./04-realtime-info-flow-capture-and-workbench.md)、[`06`](./06-open-precondition-fibers-and-complete-capture.md)、[`07`](./07-complete-capture-engine-design.md)，红队审计见 [`05`](./05-adversarial-feasibility-audit.md)。

---

## 第一篇 · `05-wen4-first-principles` 正典、开放条件纤维与「完整捕捉五铁律」

### 1.1 `05` 终极算子正典：16 枚纯原子 + `L0⁺` 概率双子 + 四壁外护栏 + 裁决

经过公理级独立性体检与碰撞消歧，全仓统一收敛至唯一规范版本 **`CANON_VERSION = "05-wen4-first-principles"`**：

| 分层 | 算子正典（100% 零碰撞单字） | 精确数学函数对应与 `Dao.*` 锚点 |
| :--- | :--- | :--- |
| **`L0` 结构 (6)** | `域` · `映` · `境` · `合` · **`分`** · **`覆`** | 类型对象 · 态射函数 · 商窗 $p:里\to表$（`Observation`） · 积/合取 $\times,\wedge$ · 余积/析取 $+,\vee$（`H_5` 独立） · 覆盖贴片粘合余极限（吸收 `HorizonAtlas`） |
| **`L0` 逻辑 (4)** | `同` · `非` · `凡` · `有` | 相等/身份 $=$ · 构造排斥 $\neg$ · 全称/依赖积 $\forall,\Pi$ · 存在/依赖和 $\exists,\Sigma$（μCIC 纯构造核，无隐式排中律） |
| **`L0` 因果与尺度 (4)** | `动` · `施` · **`极`** · `量`（子算子 `零·益·不逾·一`） | 自然转移 $T$ · 外科干预 $\mathrm{do}$（`SurgicalIntervention`） · 良基不动点 $\mu/\nu$（`Lfp`/`Gfp`） · 有序尺度（`OrderedScale`） |
| **`L0` 分层与立向 (2)** | **`述`** · `愿` | 跨层引用 $v < n$（`QuoteSeam.wellStratified`） · 规范立向通道 `S3`（`ParamIndep.notEntails`） |
| **`L0⁺` 精确随机双子 (2)** | **`混`** · **`并`** | 有限单形凸混合 $\sum p_i\mu_i$ · 概率独立张量积 $\mu \otimes \nu$ 与核张量 $K_1 \otimes K_2$（`Probability`）；与 `合` 严格分离（TV $= 1/2$） |
| **四壁外护栏 `格` (4-bit)** | **`理 [S1]`** · **`验 [S2]`** · **`愿 [S3]`** · **`闻 [U]`** + **`运 [Eff]`** | 仅管认识论来源与停机隔离之四位幂集半格 $\tau \in \mathcal{P}(\{\mathrm{S2},\mathrm{S3},\mathrm{U},\mathrm{Eff}\})$（`理 = ∅`），**绝不承载具体算子适用条件** |
| **执行 / 沙箱 / 纪年 (5)** | **`用`** · **`运`** · **`循`** · **`临`** · **`退`** | 可证停机计算 · 图灵一般递归（`StepMachine`） · 状态步进循环 · 反事实快照回滚 · 只增历史账本生效终结 |
| **五项认识论裁决 + 相容 `逾`** | **`定`** · **`闭`**（`闭蕴`） · **`缺`** · **`悖`**（`⊥`） · **`退`**（复合标度越界细标 **`逾`**） | 扩展 `TriVerdict`：已证成立 · 窗内闭合 · 缺条件/缺中介 · 逻辑矛盾/环戾/域正交 · 历史退场；同域越 `量` 界细分为 `逾`（不混同概念悖谬） |

**旧字彻底退役与无双轨消歧清单（活跃代码严禁回流）：**

| 退役/改名旧词 | 替代正典 | 减法与消歧理由 |
| :---: | :---: | :--- |
| `化` | 静态态射归 **`映`**，动态变化归 **`动`**（叠加窗为 `动 + 境`） | 拆清静态映射与动态演化，杜绝一字两义 |
| `称` | `述` / `立…曰` | 跨层引用收归 `述`，符号引入收归 `曰` |
| `迭`（原语） | `极`（良基） + `运/循`（一般递归） | 物理切开全定义不动点与图灵无界循环，守住停机屏障 |
| `略` / `谬`（内核裁决） | **`闭`**（`闭蕴`） / **`悖`**（`⊥`） | `略` 易误解为“可跳过”；`悖` 精准覆盖逻辑矛盾、`环戾` 与域正交 |
| `并证`（证明习语） | **`合证`** | 彻底消除与概率独立乘积算子 **`并`** 的单字碰撞 |

> **三大不可约母结构属归位与经典涌现定位（对齐 [`DEEP-COMB-SYNTHESIS.zh.md`](../deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md)）：** `L0` 16 枚纯原子与四壁外护栏严格归属于 **`3` 大不可约母结构属**——**I. 因果过程与梳基**（`域·映·境·合·分·覆·动·施`）、**II. 纤维态–效对偶与余归纳标尺**（`同·非·凡·有·极·量`）、**III. 外部不可约四壁 `Gr_格`**（`述·愿` 与 `理·验·愿·闻`）；**`Dao.Core` 永久守住最纯净的关系版 `0`-ax 核，绝不塞入线性 `CPTP` 矩阵或另建平行高塔**。同时明晰经典涌现边界：对象级可自由复制之 `合`（$\Delta$）与 Lawvere 等同 `同_obj = Σ_Δ(⊤)` 并非最底层宇宙原初物，而是沿 `CPTP → CommCPTP ≅ Stoch_diag ↪ Stoch → Det → L0` 投影链在退相干与交换限制下**经典涌现**的结构；`L0⁺` 的概率独立乘积 **`并`（$\otimes$）严格无自然复制 $\Delta$**。

### 1.2 开放条件纤维 $\Phi_g$ 与「完整捕捉五铁律」（数学 × 编译器双保证）`[待 Lean 补证]`

**一、彻底剥离「固定 4-bit 外护栏 `格`」与「开放无限可细化条件纤维 $\Phi_g$」：**
- 算子适用条件 $\Phi_g \in \mathrm{Sub}(\mathcal{I})$ 以驻留 `SessionSlab` 的**无界内容寻址约束 DAG**（`PrecondFiberId(u32)`，`PrecondNode` 递归组合 `DomainSub / HorizonClosed / ScaleInEq / SurgicalIso / CoverGlued / YuanPermitted / All / Any / Refines`）编码，**永无固定 bit 上限**；
- **反单调展开律**：算子越拆越细，条件单调收紧、定义域反单调收窄：
  $$g_{\text{粗}} \rightsquigarrow g_{\text{细}} \;\implies\; \big(\Phi_{g_{\text{细}}} \Rightarrow \Phi_{g_{\text{粗}}}\big) \;\land\; \big(\mathrm{Dom}(g_{\text{细}}) \subseteq \mathrm{Dom}(g_{\text{粗}})\big), \qquad \text{如 } \text{施} \supset \text{持} \supset \text{拿} \supset \text{轻拿热瓷杯}$$
- **算子复合相容四裁决（计算 $\mathrm{Im}(g_1) \cap \mathrm{Dom}(g_2)$）**：① **`定/通`**（如 `拿杯`）；② **`缺`**（如 `拿水` 缺刚性盛器中介，补 `盛水于器 而 拿其器` 即通）；③ **`逾`**（如 `拿山` 同域越 `量` 界，输出精确 `BigRat` 亏格）；④ **`悖`**（如 `拿情` 物理握持域 $\perp$ 心感态域 `蕴_心` 正交空交 → 不讲理，唯显式 `映` 桥如 `寄情于佩` 可跨域并记并纤 `▼`）；外加**正交 `愿 [S3]` 独立告警**（`未许拿他杯` 物理 `定` ∧ 规范冲突，严守 `独 ⊭`）。
- **反 Cyc 铁律**：`L0` 零公理核绝不硬编码任何一条常识（不含“杯/水/山/情/拿”），只固化“开放条件纤维 + 反单调细化 + 交集四裁决 + `探蕴` 动态长叶”机制；具体事物活在 `L1` 开放生长谱，服从 `SituationOperator.refinesLabelSwapEquiv` `[模内已证]`（α-置换 100% 不变）。

**二、「完整捕捉五铁律」（Five-Law Completeness Guarantee）——如何确保信息 / 变化 / `子` 零漏捕、零暗改：**

| 铁律 | 数学机制（[`06`](./06-open-precondition-fibers-and-complete-capture.md)） | 工程与编译器强制落位（[`07`](./07-complete-capture-engine-design.md)） |
| :--- | :--- | :--- |
| **一 · 差分即执行**<br>*(Delta-IS-Execution)* | 算子只能只读提议 $\mathrm{propose}_g : (\mathcal{I} \mid \Phi_g) \to \Delta_g$；唯一合法态变门为纯函数 $\mathcal{I}' = \mathrm{commit}(\mathcal{I}, \Delta_g)$。凡未入 $\Delta_g$ 者，数学上不可能改态（`deltaIsExecutionDeterministic`） | Rust `#![forbid(unsafe_code)]` 将 `SessionSlab` 全字段私有封入 `mod sealed_slab`；算子函数签名仅获零内部可变性 `&ReadOnlyStateView<'_>`（**物理拿不到 `&mut SessionSlab`**）；唯一写入门 `commit_delta` 落盘——**漏捕与暗改直接变成编译错误！** |
| **二 · 四维正交完备账**<br>*(ΔΦ · Δ信 · Δ变 · Δ子)* | 14 维活体态严格划分为四本正交总账覆盖全部因果效应：`ΔΦ`（条件相容与 `愿` 警）、`Δ信`（`境/蕴/分/覆/混·并/格/述`，显式区分**三重 `缺`**：① 纤维盲区 `缺` `FiberSplit`、② 概率模糊 `缺` `Stoch` 期望 $\in(0,1)$、③ 语境不相容 `缺` 非对易无联合 POVM）、`Δ变`（`动/施/极/量/退/临/运`）与 **`Δ子`**（本 `子` 五判准 + 横向光锥 + 纵向母子传播） | `ProposedDelta` + `ZiRippleReport` 四载荷逐字段咬合；`ZiRippleEngine` 内联传播 `Δ子`：① 本 `子` 五判准健康向量；② 横向 `shielded_peers` vs `rippled_peers`（抓 `TEAR_AMBIENT_SIDECHANNEL`）；③ 纵向 **`动振荡屏蔽`** 绿盾 `O(1)` 早停 vs **`内蕴上透 / 跨蕴合透`** 红链穿透（锚定 `ScaleUnit.lean` L681/L718/L1475–1589） |
| **三 · 写隔离框定定理**<br>*(Frame Theorem)* | 每差分须声明最小写足迹 `WriteFootprint(Δ_g)`；足迹外任意 `(Channel, ZiId)` 严格不变（`commitListPreservesAllOutside`）。`L0` 经典核内观测 `境/探蕴` 为只读（`WriteFootprint = ∅`）；但在 `L0⁺` 非对易/量子通道模型中，测量可引发状态扰动（`noncommuting_luders_disturbs`），此时 **`境/探蕴` 的 `WriteFootprint` 必须显式包含测量反作用回写**，绝不漏捕 | `commit_delta` 前置核准 `root_mask10 + zi_writes + chan_writes`（越界立即拒收 `Err(FrameViolation)`）+ 后置位级 Frame Assertion 核验足迹外全槽 `NodeId` 与邻道读数零比特变化 |
| **四 · 无环可缩放组合封闭**<br>*(Zoomable FullGlyphDelta)* | 任意 `L1` 复合字 $W$（如 `拿`）沿无环秩展开为 `L0` 序列，满足 `commit(s, aggregate ds) = commitList s ds` 且足迹次可加（`ZoomClosure`） | **彻底废除 2 字节位图压缩**：每字直接产出开放、无损、可任意嵌套的结构化数学对象 **`FullGlyphDelta`**；复合字默认展示聚合 $\Delta_W$，点击按 `ZoomSpan` 无损下钻 `subtape` 底层 `L0` 微帧，性能靠 Persistent DAG 结构共享与按需渲染自然保障 |
| **五 · 诚实物理边界**<br>*(模内 100% vs 模外敞开)* | 严守 `验 ⊭`：铁律一至四保证**模型/语言内部 100% 可证零漏捕**；现实 `蕴_世` 永不可预先穷尽 | 当 `验[S2]` 观测暴露现实未知隐耦合（如热瓷杯越耐温界），触发 `裂蕴 + 探蕴` 运行时动态追加 `PrecondNode::Refines` 新叶，将暗道纳入后续四账捕捉，永不伪造全知 |

### 1.3 14 维活体信息态 $\mathcal{I}$ → 10 持久化根句柄与四维正交账映射

14 维逻辑活体态（含 `运` 执行态 $\mathcal{E}_{\text{运}}$）无损映射到 10 个不可变持久化 `StateRoots`（持久化节点句柄，经 Hash-Consed DAG 共享子树），并归属四本正交总账（每字完整产出开放结构化 `FullGlyphDelta`，同时标注 7 态直观极性 `InfoPolarity`：`≡ / ▼ / ▲ / ⊕ / ⋈ / ⚡ / ◇`）：

| 持久化根通道 (`04` 10 槽) | 归属总账 | 承载的数学信息态维 (`01` 14 维) | 实时差分 $\Delta_g$ 捕捉内容 |
| :--- | :---: | :--- | :--- |
| `0 · EnvRoot` | `ΔΦ / Δ信` | $\mathcal{D}$（域/型/定义/$\Phi_g$ DAG）+ $\mathcal{F}$（映） | 域/造子/函数引入、开放条件纤维 `PrecondNode` 追加、宇宙阶绑定 |
| `1 · WindowRoot` | `Δ信` | $\mathcal{W}$（观测商窗 `境` 偏序与显式纤维划分） | 窗粗化 `▼`（并纤、丢信息）vs 窗精化 `▲`（破盲、消裂口） |
| `2 · ClaimRoot` | `ΔΦ / Δ信` | $\mathcal{P}$（命题、纤维谓词、相容四裁决见证） | 命题立约、纤维闭合 `闭蕴` / `裂蕴`、`定/缺(三重缺)/逾/悖` 判定 |
| `3 · CausalRoot` | `Δ变 / Δ子` | $\mathcal{M}$（演化核 `动`、干预图 `施`、`ZiTopologyIndex`） | 迁移更新、`do` 切入边、`ZiRippleEngine` 横纵向涟漪传播 |
| `4 · ScaleRoot` | `Δ变 / ΔΦ` | $\mathcal{Q}$（尺度量 `量`、耗散储备界、标度亏格） | 尺度边界收紧、`BigRat` 线性不等式与 `逾` 超限差 |
| `5 · AtlasRoot` | `Δ信` | $\mathcal{A}$（覆盖图册 `覆`、贴片交叠与扭结环路） | `覆` 粘合成功 `环贯` 或环路互搏 `环戾` 扭结定位 |
| `6 · StochRoot` | `Δ信` | $\mathcal{R}$（`F5` 有限有理分布 `混` 与独立乘积 `并`） | 支撑集、精确有理概率流与 TV 距离变化（懒惰分解存储） |
| `7 · TaintRoot` | `Δ信` | $\mathcal{G}$（4-bit 四壁外护栏 `格`）+ $\mathcal{L}$（Wall-4 层次栈） | `理/验/愿/闻/运` 污点扩散与跨层 `述[v < n]` 校验 |
| `8 · GoalRoot` | `Δ变` | $\mathcal{V}$（证明目标栈与子目标依赖）+ $\mathcal{O}$（`临` 沙箱栈） | 归纳/分枝/反证目标消解、沙箱入栈与退出精确回滚 |
| `9 · LedgerRoot` | `Δ变 / Δ子` | $\mathcal{H}$（只增历史账本 `退`）+ $\mathcal{E}_{\text{运}}$（`运` 检查点） | 史料有效区间封存、`子` 退场记账、长循环 256 槽对数检查点 |

> **重构精度诚实声明（闭合 `[MEDIUM-4]`）：** `applyDelta` / `commit` 的**比特级精确重建**（`stepGlyphReplayExact`）作用于 `SessionSlab` 的 10 个结构化 `StateRoots`；前端展示摘要 `ValSummary` 仅用于 UI 折叠，绝不承担重建职责。

### 1.4 补齐三大不可化约数学骨头与完整捕捉 Lean 声明契约 `[待 Lean 补证]`

| 模块与公理预算 | 核心构造与精确 Lean 定理契约 | 专属防雷护栏 |
| :--- | :--- | :--- |
| **`formal/Dao/Core/CoproductAndCovering.lean`**<br>Rank 0 · `Init`-only · **`0` 公理 `[]`** | **§1 `分` 独立性**：`HeytingFive` + **`heytingFiveAdjunction`** + **`intuitionisticDeductionSound`**（闭合 `[MEDIUM-3]`）→ `coproductNotDefinableFromNegAndProd`<br>**§2 `覆` 粘合**：`CoverSite` 显式携带 **`localValid`** 与构造性 **`chartOf`**（闭合 `[HIGH-2]`）→ `globalGlueIffCompatCocone`、`horizonAtlasGlobalIffCoverGlue`、`coverTwistHolonomyRefutesGlue`<br>**§3 污点格与证停**：`WallTaint` + `StepMachine` → `partialExecBlockedFromPureS1`、`boundedFuelExecTotalInS1`、`rankedExecPromotesToTotal`<br>**§4 开放条件纤维（[`06`](./06-open-precondition-fibers-and-complete-capture.md)）**：`PrecondFiber`、`PartialOp`、`RefinesOp`、`CompCompat` → `precondFiberAddConstraintRefines`、`orthoDisjointRefutesDirectComp`、`bridgeMorphismRestoresComp` | 文件首行强制 `set_option backward.match.sparseCases false`；全穷举匹配无 `_` 通配符；禁用 `deriving Repr`；`Iff` 改写一律 `.mp/.mpr`（杜绝 Lean 4.30 `_sparseCasesOn` 泄漏 `propext`） |
| **`formal/Dao/Analysis/RationalStochasticSlice.lean`**<br>Rank 1 · Mathlib `≤ 3` 标准公理 | **§1 `混·并` 分离**：`convexMixDist`、`IsIndependentProduct`、`corrCoinJointDist` → `corrJointNotIndependentProduct`、`corrJointTvToProductEqHalf`（TV $= 1/2$）、`tensorKernelPreservesIndependence`<br>**§2 `F5` 同态可靠与有理逆推**：`RatFinDist`/`RatFinKernel`、`ratToRealDist` → `ratPushKernelSound`、`ratProdDistSound`、`ratTvDistSound`、`ratEpsQuotientCheckSound`、`ratSupermartingaleCheckSound`；无先验 $\Sigma_v/\Pi_v$ 退场后，**经典有理贝叶斯逆推（`ratBayesRecover`，Petz 通道对角特例）**直落零浮点 `BigRat` `F5` 可判定切片；**非布尔 `守` 对齐**：Kadison 反格定理下对应 `Willems` 凸子水平核（`F5` 有理可判）与海森堡顺序积 $\omega$-下降链（`Rank 1` 分析层），**零新增 `L0` 原子** | 全文代码与注释**严禁出现 `check_architecture.py` 的 25 个 `ANALYSIS_FORBIDDEN_DOMAIN_TERMS`**（闭合 `[MEDIUM-3]`）；`并` 懒惰 Kronecker 分解上限 `1024/64/64`，超限报 `缺 [F5_BIGRAT_PRECISION_CAP]`（闭合 `[MEDIUM-2]`）；**非交换红线警诫：严禁将古典 Pinsker–KL 界照搬到非交换 `CPTP`**（$2\times 2$ $Z$-退相干反例违例 `+0.022164`，量子层须用 Barnum–Knill / 量子 $\chi^2_1$） |
| **`wen/proofs/Wen4TraceSoundness.lean`**<br>独立 `import Init` · **`0` 公理 `[]`** | **§1 轨迹可靠**：`GlyphOp`、`LiveInfoState`、`runGlyphSeqAppend`、`stepGlyphReplayExact`、`taintMonotoneOnActivePath`、`linRollbackRestoresSnapshot`、`retireWitnessNoFalseContradiction`、`quoteStratumStrictLtEnforced`<br>**§2 完整捕捉（[`06`](./06-open-precondition-fibers-and-complete-capture.md)）**：`FramedMachine`、`deltaIsExecutionDeterministic`、`commitListPreservesAllOutside`、`ZoomClosure` | 物理隔离于 `formal/Dao/Core/` 之外，承接 `SeedMachineSoundness.lean` 零污染模式 |

### 1.5 71 字偏旁隶变体检与 §5.2 只读铁壁（闭合 `[LOW-2]`）

将 `wen/spec/kangxi_214_operators.json` 由 `62` 字扩充至 **`71` 字**（新增 **`映·述·闭·分·混·并·极·运·循`** 9 字），明确拆分部首角色 `role_kind`（形符/声符/会意部件）与整字造字法 `formation_kind`，并逐字修正简体与隶变讹误：

| 新增/勘误算子 | 正体字源与部首勘误（`role_kind` / `formation_kind`） | 只读助记意象 |
| :---: | :--- | :--- |
| **`运`** | 正体 **`運 = 辶(形符) + 軍(声符)`**（形声；**严禁按简体误析为 `云`！**） | 车马周行推进，契合无界状态步进计算 |
| **`覆`** | **`襾(形符，覆盖) + 復(声符)`**（形声；非 `西`） | 多片贴片覆盖粘合为全图 |
| **`并`** | 古文字 **`从二立`**（会意；双人并立） | 彼此独立互不耦合的张量乘积 $\mu \otimes \nu$ |
| **`混` / `循`** | `混 = 氵(形符) + 昆(声符)` · `循 = 彳(形符) + 盾(声符)`（均形声） | 流质凸混合 / 沿步序循轨推进 |
| **`映` / `述` / `闭`** | `映 = 日(形) + 央(声)` · `述 = 辶(形) + 术(声)` · `閉 = 門(形) + 才(义/声)` | 光影函数映射 / 跨层转述 / 窗门闭合 `闭蕴` |
| **`分` / `极`** | `分 = 八(会意：别) + 刀(会意)` · `極 = 木(形，栋极) + 亟(声)` | 刀别两支为余积 / 良基收敛极点 |
| **存量重点勘误** | `有 = 月(肉，非月亮)` · `理 = 玉(王旁，治玉纹理)` · `境 = 土 + 竟` | 避免前端望文生义误标部首 |

> **§5.2 只读透视铁壁（永久不变）：** `kangxi_214_operators.json` 仅供前端工作台悬停透视，**零耦合、永不进入 `daoli-wen4-goal`、`daoli-wen4-elab`、`daoli-seed` 或微核的语义裁决**。

### 1.6 五轨共存零漏洞证明架构：原生演进 **`daoli-kernel v2`（`"DCERT\x02"`）**

遵循 [`AGENTS.md`](../../../AGENTS.md) “一切皆在演化与生成、反惯性”原则：**彻底废除“迁就旧 `v1.1` 二进制而打补丁/写线缆绕路（如硬砍 `sealToKernelTaint` 妥协线缆或强行 `SkipExecDecl` 绕行）”的旧物教条！** 旧 `v1.1` 内核仅保留作历史回归基线，我们堂堂正正演进 **`daoli-kernel v2`（`"DCERT\x02"`）**，在微核层面**原生理解** `05` 正典、开放条件纤维头（`PrecondHeader`）、四壁外护栏（`理/验/愿/闻`）与图灵 `运 [Eff]` 单向隔离——内核**该多大就多大**，唯一准绳是**数学极简、逻辑清晰、零 `unsafe`、零浮点、可审计、零公理可靠**：

| 四壁外护栏 $\tau$ | 所属语义轨 | `daoli-kernel v2` (`"DCERT\x02"`) 原生语义与权限边界 |
| :--- | :--- | :--- |
| $\emptyset$（纯 `理 [S1]`） | **Track A 形式证明** | 原生核验纯构造证明项与开放条件纤维头，放行 **`0`-ax Lean 4 完整导出**与三极异构仲裁 |
| $\{\mathrm{S2}\}$（含 `验`） | **Track A 条件实证推演** | 原生核验有体条件律并保留 `S2` 标注，**内核原生阻断无条件 `S1` Lean 导出**（守死 `验 ⊭ 常`） |
| $\{\mathrm{S3}\}$ 或 $\{\mathrm{S2},\mathrm{S3}\}$ | **Track A 条件立向推演** | 原生核验有体条件律；无体 `愿` 声明原生归位 Track C 公开立场，**内核原生阻断无条件 `S1` 导出**（守死 `独 ⊭ 义`） |
| 任何含 $\mathrm{U}$（`闻`） | **Track C 史/叙账本** | 原生隔离于 Track C `MetadataSidecar` 与历史账本，**内核原生拒绝 `闻` 混入 `理/验` 演绎环境** |
| 任何含 $\mathrm{Eff}$（未证停 `运`） | **Track B 图灵执行** | `daoli-kernel v2` **原生识别 `ExecDecl` 为独立 `Eff` 轨**：一旦 `立律曰` 引用未升格之 `立运曰`，内核与前端**双层原生报错 `E-TOTALITY-LEAK`**；唯独补齐良基秩证明（`rankedExecPromotesToTotal`）或定燃料界（`boundedFuelExecTotalInS1`）合法升格为 **`用`** 后，方可作为纯总函数入 `S1` |

---

## 第二篇 · 彻底革除西方骨架：`wen4_grammar_v1` 与五大体裁实景标杆

### 2.1 `wen4_grammar_v1` 统一无括号文法铁律（闭合 `[BLOCKER-2 / 3 / 4]`）

彻底废止 `Wen 3.0` 的 `()`、`{}`、`[]`、`->`、`=>`、`.{u,v}`、`@`、`;` 与 ASCII 标识符，将 [`02`](./02-wen4-classical-medium-and-narrative-history.md) 与 [`03`](./03-better-than-lean-proof-and-turing-architecture.md) 统一为唯一确定性、零词典、零故事词、LL(1)/Pratt 可解析文法 **`wen4_grammar_v1`**：

1. **统一顶层八式（单计数 DFA 即可 $O(n)$ 跳证）：**
   - `立通域曰<名>…`（宇宙多态域） · `立定域曰<名>…`（定阶域 `Sort 1`，可接 `，具<栏一>、<栏二>皆属<型>。`）
   - `立型曰<名>：或曰<造子一>…；或曰<造子二>…。`（代数数据类型）
   - `立映曰<名>，自<源>至<靶>，谓<体>。` · `立定曰<名>，入<参表>，谓<体>。`（支持开放细化 `细化<粗算子>，增须<纤维条件>`；无参常元写 `立定曰<名>，属<型>。`）
   - **`立律曰<名>：<目标命题>。证：<步骤>毕。`**（局域引理须写为独立 `立律曰` 或 `先证<子命题>：…小毕；`，保证 `daoli-wen4-goal` 的 `SkipProofBody` 仅靠单个嵌套计数器独立锁死目标命题、不偷看证明体！）
   - `归图曰<名>，隶理，寄宿主，验于<桩名>。`（Mathlib / 宿主可信桥接）
   - **`立运曰<名>，入<参表>：<执行体>乃止。`**（图灵完备执行声明，由 `daoli-kernel v2` 原生登记为独立 `Eff` 轨实体）
2. **五大古典证明习语（全量降编为 `"DCERT\x02"` 纯核心项）：**
   - 归纳：`循<名>而归：于<造子一>，…；于<造子二>，…；合归。`
   - 分枝：`分<名>为枝：或属<左>，…；或属<右>，…；合归。`
   - 反证：`反设<名>：…遂悖。`（严守 Wall-3 构造性：仅在有可判定证据时放行排中消去，否则报 `E-WALL3-NO-DEC-DNE`）
   - 推演：`由<因一>、<因二>，得<果>`（含代换 `易<甲>为<乙>`、合取 **`合证`**、以及 **`算得`**——调用 `F3` 线性算术求解器后，将步进算术证明**现场重建为纯 μCIC 证明树**，微核零 `omega` 公理假设！）
   - 升格自述：`处上格理<n>，述下格理<v>曰「<命题>」`（强制校验 $v < n$，违者即报 `E-WALL4-STRATA`）。
3. **零词典零故事词词法三律与标点白名单：**
   - **显式引入**：所有自定义名必须先经 `曰 / 具 / 入 / 凡 / 有 / 令` 注册符号表，词法器靠 `最长匹配`（符号表 ∪ 保留算子字）确定性切分，绝不依赖自然语言分词器或故事词白名单；
   - **强制显式 `之` 投影**：字段访问一律写全 `前器之储`、`后器之储`、`前器之补`、`前器之耗`（严禁省略为隐式二字缩略词！）；
   - **唯一最近 `其` 绑定**：代词 `其` 仅绑定同域最近唯一前序约束变元；若候选数 `≥ 2` 或 `0`，立即 fail-closed 为 **`缺 [E-WEN4-PRONOUN-AMBIG]`**（废止自由代词 `本身`）；
   - **中文标点白名单**：仅允许 `{ 。 ， 、 ； ： ？ ！ 「 」 『 』 }`（彻底废止西方符号与现代破折号 `——`，改用 `，` 或 `辞曰「…」`）。
4. **9 级完整算子优先级与 30 行共享零统一化宇宙阶规则（闭合 `[BLOCKER-4]`）：**

| 优先级（紧→松） | 算子/连接词 | 结合性与分组规则 | 共享宇宙阶头规则（`spec/` 30 行无状态规则） |
| :---: | :--- | :--- | :--- |
| **`1–3`** | `之` > 一元 `继` > 介词 `以/于/自/至` | 左结合；`之` 紧绑字段投影，`以/于` 引入实参槽 | `立通域曰<名>`：按文件头部从左到右顺次赋 `Level::Param(0..k)` |
| **`4–5`** | `乘` > `益 / 损` | 左结合有理/自然数算术 | `立定域曰<名>` / 具体 `立型曰`：一律固定赋 `Sort(1)` |
| **`6–7`** | `同 / 异 / 逾 / 不逾 / 属` > 命题 `非` | 非结合关系谓词；`非` 右结合前置 | Wall-4 `处上格理n，述下格理v`：客层固定 `Param(u)`，元层固定 `Succ(Param(u))` |
| **`8–9`** | `合 / 且` > `或` > `若…则…` > `凡…，/有…，` | `合/且/或` 右结合；量词右界以中文逗号 `，` 闭合 | 显式宇宙阶约束写作 `且甲阶不逾乙阶`；`goal` 与 `elab` 100% 同构，根治 `E-CERT-ROOT-MISMATCH` |

5. **《春秋/左传》经传双织（`辞曰「…」`）：** 将**经（可形式化算子句）**与**传（史料原声与文学叙述 `辞曰「…」`）**正交编织：`辞曰「…」` 原样进入 Track C 叙事流并挂载当前纪年/角色上下文（极性 `≡` 或 `闻[U]`），紧随其后的算子句则以严格 `曰/之` 驱动 `动/施/境/覆/退`，兼具古典韵味与 100% 确定性可执行！

### 2.2 五大体裁实景标杆（100% 校准零故事词、零西方括号、全显式引入）

**标杆一 · 归纳证明**（Track A `理 [S1]` · `SkipProofBody` + `F3` LCF 算术重建 + 三极核导 `0`-ax Lean 4）：
```text
立定域曰器，具储、耗、补皆属自然数。
立定曰步进，入前器、后器属器，谓前器之储益前器之补，若不逾前器之耗则后器之储同零，不然则后器之储同前器之储益前器之补损前器之耗。
立律曰断补必竭：凡轨属自然数至器之映，若凡步属自然数皆有轨于步之补同零且轨于步之耗逾零且步进以轨于步与轨于继步，则有竭步属自然数使轨于竭步之储同零。
证：令初储为轨于零之储，循初储而归：
  于零，取竭步同零，由初储同零，得轨于零之储同零；
  于继旧，先证次储不逾旧：由轨于零之补同零、轨于零之耗逾零、步进以轨于零与轨于继零，算得轨于继零之储不逾旧小毕；
  立定曰移轨，入步属自然数，谓轨于继步。
  由归设以移轨，得后竭步，合证继后竭步为所求竭步；合归。毕。
```

**标杆二 · Wall-4 升格自证**（Track A `理 [S1]` · 30 行头规则绑定 `Succ(Param(u)) > Param(u)`，逆层必报 `E-WALL4-STRATA`）：
```text
立通域曰语式。
处上格理二，述下格理一曰「核验污点单调」。
立律曰升格不越壁：凡项甲、项乙属下格理一之语式，若项甲之污点逾理且核验以项甲与项乙合构，则合构之污点必不回落于理。
证：循合构之造子而归：于纯核步，由污点按位或单调，得不回落；于跨步引用，由下格理一受限于理二之严序，得同结论；合归。毕。
```

**标杆三 · 图灵完备执行与秩升格**（Track B `运 [Eff]` 由 `daoli-kernel v2` 原生隔离 → 补良基秩证明后合法升格 `用` 入 Track A）：
```text
立运曰算器历步，入初储、定耗属自然数：
  令现储为初储，令步数为零；
  循至现储不逾定耗乃止：易现储为现储损定耗，易步数为继步数；
  返步数。乃止。
立律曰定耗逾零必停：凡初储、定耗属自然数，若定耗逾零，则算器历步以初储、定耗以现储为秩必停于不逾初储之步，可升格为用。
证：由定耗逾零，于每循步算得后现储严损于前现储，由良基秩升格律，得必停且升格为用。毕。
```

**标杆四 · 《春秋/左传》经传双织写史**（Track C 账本 × `验 [S2]` / `闻 [U]` / `覆` 对勘 / `退` 无伪矛盾 / `愿 [S3]` 分壁）：
```text
立定域曰国军，具日补、粮储、围势皆属自然数。
立定曰赵军，属国军。
立纪年曰前二六零年秋，隶验，史源为史记白起传。
辞曰「长平之役，秦将白起绝赵军粮道，四十六日，军中相食。」
施于赵军之日补为归零，动于赵军之粮储以断补步进；隶验。
立纪年曰前二六零年九月，隶验，史源为史记廉颇蔺相如传。
辞曰「赵括出锐卒自搏战，秦军射杀赵括，括军败，卒四十万人降武安君。」
退赵军旧围势之存续，施于赵军之围势为溃降；隶验。
闻曰「或言秦坑降卒实不及四十万」，隶闻，附于长平覆图之疑贴片，零污验壁。
覆长平诸史源为图册：史记两传交叠出环贯，疑贴片与正史生环戾标于坑卒之数，留缺待简牍新证。
愿曰「记不可逆之生民代价，使后世见孤军绝补之兆于未晚」，隶愿，独不推义。
```

**标杆五 · 因果叙事与戏剧反讽**（世界窗 vs 角色窗之 `裂蕴` `FiberSplit` + `临` 反事实沙箱无痕回滚）：
```text
立定域曰世局，具杯中实、主君所见、毒效皆属自然数。
立定曰世局甲，属世局；立定曰世局乙，属世局。
立境曰主君窗，自世局至主君所见；立境曰全知窗，自世局至杯中实合毒效。
辞曰「宴席灯明，玉盏清冽如常，主君含笑举杯，不知鸩毒已入。」
分世局甲与世局乙：主君窗于世局甲同主君窗于世局乙，而世局甲之毒效同零、世局乙之毒效逾零。
由主君窗同映世局甲与世局乙而毒效相异，得主君窗生裂蕴；临推演：施于主君所饮为世局乙，动见生机耗竭，乃退临回滚。
```

### 2.3 逐字信息跃迁示范表与「`拿`」开放条件纤维五态相容对照

**（1）逐字四账与跨尺度 `子` 涟漪实时捕捉示范（摘自标杆一、三、四、五）：**

| 算子片段 | 通道变更（`10` 槽） | 极性 | 四壁外护栏 | 开放条件纤维 & 跨尺度 `子` 影响（`ΔΦ / Δ子`） |
| :--- | :--- | :---: | :---: | :--- |
| `立定域曰器，具储、耗、补…` | `EnvRoot` 新增 `Sort 1` 域 | `⊕` | `∅ (理)` | `ΔΦ`: 注册新域节点 · `Δ子`: 尚无活跃实例，拓扑零波及 |
| `算得轨于继零之储不逾旧` | `GoalRoot` + `ScaleRoot` | `≡` | `∅ (理)` | `ΔΦ`: `F3` 算术 `定` 并回填 μCIC · `Δ子`: 锁定耗散单调界 |
| `立运曰算器历步…乃止。` | `LedgerRoot` ($\mathcal{E}_{\text{运}}$) | `◇` | `{Eff}` | `ΔΦ`: `daoli-kernel v2` 原生登记 `Eff` 轨隔离 · `Δ子`: 绑定对数检查点槽 |
| `施于赵军之日补为归零` | `CausalRoot` 切补给入边 | `⚡` | `{S2}` | `ΔΦ`: `SurgicalIso` `定` · `Δ子`: 本 `子` 余裕骤降，纵向 **`内蕴上透`** 标红至国力母 `子` |
| `退赵军旧围势之存续` | `LedgerRoot` 封旧见证 | `≡` | `{S2}` | `ΔΦ`: 时序退场 `退`（`0` 逻辑 `悖`） · `Δ子`: 围势子单元解体归档，邻 `子` 写隔离绿盾 |
| `闻曰「或言…」，隶闻` | `TaintRoot` + `AtlasRoot` | `◇` | `{U}` | `ΔΦ`: 隔离 Track C 疑贴片，覆图报 `环戾` · `Δ子`: 零污染 `验` 通道 |
| `主君窗同映世局甲与世局乙…` | `WindowRoot` + `ClaimRoot` | `▼→⚡` | `∅ / {U}` | `ΔΦ`: 探出 `裂蕴` 悬念峰值 · `Δ子`: `临` 沙箱预演主君 `子` 耗竭后无痕回滚 |

**（2）`L1` 开放细化算子「`拿`」（`施 ⊃ 持 ⊃ 拿`）零故事词五态相容对照（[`06`](./06-open-precondition-fibers-and-complete-capture.md)/[`07`](./07-complete-capture-engine-design.md) 实证族）：**

以下以 100% 纯无括号 `wen4_grammar_v1` 在 `L1` 声明承载域与反单调细化链（`L0` 核不含一字常识；任意 α-置换同构族 100% 同裁决）：

```text
立定域曰质物，具重、刚界、温皆属自然数。
立定域曰心境，具悲欢属自然数。
立定域曰执者，具握力、耐温皆属自然数。
立定曰持，入主属执者、客属质物，须客之重不逾主之握力：施于客之位为主之掌。
立定曰拿，细化持，入主属执者、客属质物，增须客之刚界逾零：由持以主与客。
立定曰瓷杯，属质物；立定曰散水，属质物；立定曰巨山，属质物；立定曰离情，属心境。
立映曰寄情于佩，自心境至质物，谓以玉佩载心境之悲欢。
```

| 组合实例（及 α-置换族） | $\mathrm{Im}(\text{客}) \cap \mathrm{Dom}(\Phi_{\text{拿}})$ 求值 | `ΔΦ` 裁决 | 引擎精确输出与合法桥接 / 动态生长机制 |
| :--- | :--- | :---: | :--- |
| **`拿杯`** | `质物` 通 ∧ `刚界 > 0` ∧ `重 ≤ 握力` | **`定`** | 执行 `commit_delta`（主带聚合 $\Delta_{\text{拿}}$，可点击 `<0.3 ms` 下钻 `L0` 微帧） |
| **`拿散水`** | `质物` 通 ∧ `重 ≤ 握力`，但 `刚界 = 缺` | **`缺`** | 报 `MISSING_CLOSURE_MEDIATOR`；补中介 **`盛水于器 而 拿其器`** 即转为 **`定`** |
| **`拿山`** | `质物` 通 ∧ `刚界 > 0`，但 `重 > 握力` | **`逾`** | `F3` 输出精确 `BigRat` 亏格（如 `-9990`）阻断，不混同概念悖谬 |
| **`拿情`** | `心境 ⊥ 质物` 正交空交且无显式 `映` | **`悖`** | 报 `ORTHOGONAL_DOMAIN_EMPTY`；唯显式 **`立映曰寄情于佩，自心境至质物`** 后拿佩可通，并在 `Δ信` 记投影并纤 `▼` |
| **`未许拿他杯`** | 物理三条件全 `定`，但违背 `YuanPermitted` | **物理 `定` ∧ `S3` 愿警** | 严守 **`独 ⊭`**：物理可行账照录 `定`，独立亮起 `愿 [S3]` 规范违例告警 |

> **运行时 `探蕴` 动态长叶：** 若实测 `验[S2]` 发现滚烫瓷杯（`客之温 > 主之耐温`）引发握持失败 `裂蕴`，无需改 `L0` 一行代码，引擎直接在 `SessionSlab` 追加 `PrecondNode::Refines { coarse: Φ_拿, added: ScaleInEq(客之温 ≤ 主之耐温) }` 派生 `稳拿`，旧证明在子域自动继承！

---

## 第三篇 · 超越 Lean 的证明机与图灵完备全自举架构

### 3.1 “比 Lean 更好”的五个结构维度与对 Mathlib 的诚实 `归图` 边界

我们深度尊重 Lean 4 与 Mathlib，并把 Lean 4.30 作为独立第三极裁判。**“比 Lean 更好”精确地指以下五个结构性超越维度 `[论证]`**：

1. **实时反例与纤维显微镜内置于每一字**：Lean 写错目标只返回冰冷的 `type mismatch`；「文 4.0」在写下命题的毫秒级同步调用 `daoli-seed`（`F0–F5`），直接把**最小有限反例、纤维裂口 `裂蕴`、`ΔΦ` 缺中介/逾界/正交诊断或 `环戾` 扭结**端到眼前，并精确定位 `first_unreasonable_idx`。
2. **认识论四壁与污点不干涉成为一等类型纪律**：Lean 的 `Prop` 不区分永真定理、有限实验观察、未核传闻与价值立场；「文 4.0」把 `理/验/愿/闻/运` 焊入类型与擦除管道，由机器强守 `验 ⊭ 常`、`独 ⊭ 义` 与单向停机屏障。
3. **清晰可审计的异构三极可信基（Clean Tri-Referee Architecture）**：逻辑可信根由**清晰极简的零导入 Rust μCIC 微核（可按需演进至 `daoli-kernel v2`）** × **纯无括号自举 `wen4-kernel.wasm`** × **Lean 4.30 `0`-ax 独立重放**三极异构仲裁，凭逻辑纯净度与异构互检取胜，而非执着于二进制体积。
4. **单语言贯通证明、因果干预、写史、叙事与图灵执行**：同一篇源文件同步产出可核验定理、可执行 WASM 与逐字四账（`ΔΦ·Δ信·Δ变·Δ子`）全息轨迹，终结多工具手工同步撕裂。
5. **母语级无括号中文算子直觉**：以单字算子与经传结构直达因果与结构语义，彻底摆脱 Western ASCII 括号森林与隐参地狱。

> **对 Mathlib 的诚实边界：** 超出有限构造与精确有理 `BigRat` 的实分析、测度论、泛函分析与超越函数（如 $\mathrm{KL}$ 散度连续积分、$e^\mu - 1$ 界），继续通过无括号 **`归图曰<名>，隶理，寄宿主，验于<桩名>。`** 显式桥接 Lean 4 / Mathlib 并由外部 `lean` 独立验签，绝不用浮点伪充 `理 [S1]`！

### 3.2 原生 `daoli-kernel v2` 五轨架构、`F0–F5` 求解片段与独立重放器

```mermaid
flowchart TD
    SRC["文 4.0 单源文本 (wen4_grammar_v1 零括号)"]
    GOAL["daoli-wen4-goal (no_std 零 elab 依赖)"]
    ELAB["daoli-wen4-elab (五习语 + F3 LCF 重建 + 直连 DCERT v2)"]
    SEED["daoli-seed 05 (sealed_slab + 开放 Φ_g + ZiRipple + F0-F5)"]
    COMP["wen4-compiler (纯无括号自举 stage2 == stage3)"]
    TA["Track A 三极裁判: Rust daoli-kernel v2 x 自举 wen4-kernel v2 x Lean 4.30 0-ax"]
    TB["Track B 图灵执行: 零导入零浮点 wasm32 + 对数检查点"]
    TC["Track C 史叙活体流: MetadataSidecar + 开放无损 FullGlyphDelta + 离线工作台"]

    SRC --> GOAL
    SRC --> ELAB
    SRC --> SEED
    SRC --> COMP
    GOAL --> TA
    ELAB --> TA
    ELAB --> TC
    SEED --> TC
    COMP --> TB
    SEED -.->|"F0-F5 LCF 证明项回填"| ELAB
```

- **原生演进 `daoli-kernel v2`（`"DCERT\x02"`，反惯性、不恋体积）：** `v1.1` `daoli_kernel_wasm.wasm` 仅保留作旧回归历史对照，**绝不为迁就旧格式写妥协绕路**；`daoli-kernel v2` 原生承载 `05` 正典、开放条件纤维头、四壁外护栏与 `运` 单向隔离，并直接向 Lean 4.30 导出纯 `S1` `0`-ax 证明，**内核体积该多大就多大，只守数学极简、零 `unsafe`、零浮点与三极异构可审计**。
- **`F0–F5` 分级求解与独立 Python 重放器（`wen_witness_replay.py` 以清晰零依赖可审计为准，取消人为行数死上限）：**

| 求解片 | 覆盖算子与数学问题 | `daoli-seed` 执行路径 | `wen_witness_replay.py` 独立重放能力（零第三方依赖、纯 `Fraction` 精确核验） |
| :---: | :--- | :--- | :--- |
| **`F0–F2`** | 商窗闭合 `闭蕴/裂蕴`、开放 $\Phi_g$ 域/中介检验、因果 `动/施` 与 `分` 余积 | 同步 `F0` 热路径 + 异步 `F1/F2` | 完整重放 `inl/inr/case_sum`（`分`）与开放条件纤维见证 |
| **`F3`** | 线性尺度 `量` 与自然数/有理不等式（含 `逾` 精确亏格） | `BigRat` 单纯形/Fourier-Motzkin + **LCF 步进证明重建进 μCIC** | 精确有理线性不等式与标度亏格独立核验 |
| **`F4`** | 一般覆盖图册 `覆` 粘合 `环贯` 与 `环戾` 扭结 | 局域贴片相容性 + 环路和乐检验 | 完整重放一般映射图册 `mode == "general_map"` 的相容性与环路扭结 |
| **`F5`** | `混·并` 有限单形、独立乘积与 TV 界 | 懒惰 Kronecker `并`（防组合爆炸，按需展开） | 独立 `stoch_simplex` 精确 `Fraction` 核验分布、独立乘积与 TV 距离 |

### 3.3 拒绝循环论证的三层真自举、系统原语与 `Wen 3.0` 退役归档清单

“写自己”拆为三条各自绑定外部硬锚的独立闭环，绝不靠循环论证发安全证：

1. **闭环 1（工具链不动点）**：纯无括号 `wen4-compiler/`（7 模块：`句法/词法/解析/污点擦除/执时/码发/总枢`）经 150-LOC `wen3_to_wen4_transpiler` 过渡种子（闭合 `[MEDIUM-4]`）编出 `stage1`，再自举出 **`wen4-stage2.wasm == wen4-stage3.wasm`**（SHA-256 比特级完全一致，`0` imports、`0` floats）。
2. **闭环 2（裁判写自己）**：纯无括号 `wen4-kernel/`（9 模块：`散列/污点/项树/层阶/环境/核验/证书/导码/核枢`）由 `wen4-stage2.wasm` 现场编为零导入 `wen4-kernel.wasm`，在全量语料及 `K-ATK-1..15` / `G-ATK-1..7` 上与 Rust `daoli-kernel` 及 Lean 4.30 `0`-ax 三极 100% 同裁决。
3. **闭环 3（元理与种机自述）**：纯无括号 `wen4-li/`（6 证明模块 + `文理执核`）、`wen4-meta/`（6 模块 `Sort (u+1)` Wall-4 自证）与新增 `wen4-seed-spec/` 全量过三极核并建 `0`-ax Lean `↔` 双向等价桥。

**承载 `7,415` LOC 自举编译器与微核的无括号系统原语（闭合 `[MEDIUM-4]`，零浮点降编至 `wasm32` MVP）：**

| 无括号原语 | `wasm32` 底层对应 | 系统用途（编译器 / 微核 / SHA-256） |
| :--- | :--- | :--- |
| `定整` / `位与·位或·位异或·左移·右移` | `i32` / `i64` 整数与位操作 | `sha256`、`dcert` 编解码、宇宙阶算术、零浮点确定性 |
| `字列` / `序阵` | 线性内存 `bytes.*` / 增长 `vec.*` | UTF-8 词法扫描、字节流发射、哈希 BST `EnvMap` |
| `令<名>为<流>。` / `循至<止>乃止：…` | ANF 局域槽位 + `block/loop` 或 `return_call` | 消除深层嵌套括号，直编扁平栈机与尾递归 |

| 存量 `Wen 3.0` 模块 (`v1.0` 实测规模) | 「文 4.0」无括号替换目标 | `M0–M5` 过渡保障与 `M6` 退役条件 |
| :--- | :--- | :--- |
| `wen/crates/daoli-goal/` (`4,989` LOC) + `daoli-elab/` | `daoli-wen4-goal/` + `daoli-wen4-elab/` | 并行双轨运行，全量覆盖 `wen4-li` / `wen4-meta` 后旧前端入 `history/wen3-archive/` |
| `wen/crates/daoli-seed/` (`6,978` LOC) + `wen_witness_replay.py` | 原地升级至 `05` 典范 + `sealed_slab` + 开放无损 `FullGlyphDelta` + `F0–F5` + 清晰可审重放器 | `M0–M5` 保持 `living_workbench`、`seed_workbench`、`test_referee_py`、`test_gate7_holdout` 100% 绿灯 |
| `wen/wen-li/` (`2,348` LOC) + `wen-meta/` (`3,272` LOC) | `wen4-li/` + `wen4-meta/` + `wen4-seed-spec/` | `146+298` 源码律 / `222+293` 导出 `0`-ax 定理全通三极核 + `↔` 桥无退化 |
| `wen/wen-compiler/` (`2,482` LOC) + `wen-kernel/` (`4,933` LOC) | `wen4-compiler/` + `wen4-kernel/` | `wen4-stage2 == stage3` + `wen4-kernel.wasm` 100% 差分一致后，**先建 `refs/salvage/wen3-pre-retirement-YYYYMMDD` 备份**，再迁入 `history/wen3-archive/`（严禁 `git prune`/`git clean`） |

---

## 第四篇 · 逐字全量信息变化实时捕捉引擎与统一离线活工作台

### 4.1 持久化状态隔离（`mod sealed_slab`）与编译期「差分即执行」铁闸

为了实现“写一字、全图动、随时回溯任意字位”且从编译器级别消灭静默暗改，`daoli-seed-wasm` 实施清晰的**持久池 / 瞬态草稿区逻辑隔离**与 `mod sealed_slab`（`#![forbid(unsafe_code)]`；**取消人为 `12 MiB` / `16 MiB` 死上限**，内存随文档与嵌套深度自然弹性增长，由 Hash-Consed DAG 结构共享与显式会话释放管理，绝不以截断语义换字节）：

| 内存分区 | 内部数据结构与隔离铁律 | 生命周期与写入权 |
| :--- | :--- | :--- |
| **`SessionSlab`**（`mod sealed_slab` 私有持久池） | 持久化不可变 DAG（`NodeId` 索引，**零裸指针、零跨区引用**），完整存放 10 通道状态节点、无界 `PrecondNode` 条件纤维 DAG、`ZiTopologyIndex`、全量 `FullGlyphDelta` 主带与 `ZoomSpan` `subtape` 底层微帧序列 | **所有算子仅见 `&ReadOnlyStateView`；唯一合法写入门为 `commit_delta`**；生命周期由显式 `Op 15` 会话管理，完全免疫 `daoli_reset()` |
| **`ScratchArena`**（单次求解草稿区） | `F0–F5` 局部求解矩阵、`BigRat` 运算草稿、`ProposedDelta` 构造草稿（与持久态物理断路） | 每次单步请求结束由 `daoli_reset()` 清零，零污染持久态 |

**编译器级「差分即执行」铁闸签名（`#![no_std]` + `#![forbid(unsafe_code)]`，令漏捕与暗改成为编译错误）：**

```rust
pub mod sealed_slab {
    pub struct SessionSlab { /* nodes, transitions, zi_index, current: 全部私有 */ }
    #[derive(Clone, Copy)]
    pub struct ReadOnlyStateView<'a> { slab: &'a SessionSlab } // 零 Cell / RefCell / UnsafeCell
    /// 唯一合法写入门：前态指纹锁 → WriteFootprint 前置拒收 → 位级 Frame 断言 → ZiRippleEngine
    pub fn commit_delta(slab: &mut SessionSlab, p: &ProposedDelta) -> Result<CommitReceipt, FrameViolation>;
}
/// 一切 L0/L1 算子唯一合法求值签名：物理拿不到 &mut SessionSlab！
pub type OperatorEvalFn = fn(&GlyphOp, &sealed_slab::ReadOnlyStateView<'_>, &mut ScratchBuf) -> ProposedDelta;
```

### 4.2 开放无损 `FullGlyphDelta`、增量重算与 `ZiRippleEngine`

1. **彻底废除 `2 B/glyph` (`u16` / `20 KB`) 位图压缩——每字产出开放无损结构化 `FullGlyphDelta`：**
   - 算子与条件纤维的信息本质上是**开放且可无限细化的**，不可能、也不应该被塞进固定的 2 字节位掩码里。每一字 $g$ 经 `commit_delta` 直接产出**一等、开放、无损、可任意嵌套的结构化数学对象 `FullGlyphDelta`**，完整保留四本正交总账的全部真相：
     - **`ΔΦ`（开放条件纤维账）**：完整 `PrecondNode` DAG 求值路径、相容四裁决（`定/缺/逾/悖`）、缺失中介、精确 `BigRat` 标度亏格与独立 `愿 [S3]` 规范告警；
     - **`Δ信`（信息与纤维账）**：观测窗精化/粗化、纤维划分变更、三重 `缺` 细分、`覆` 图册相容/环戾坐标、`混·并` 有理分布、四壁外护栏与 `述` 跨层校验；
     - **`Δ变`（演化与执行账）**：`动/施` 写入通道、量界变化、目标栈消解、`临` 沙箱快照、`退` 史册封存与 `运` 步进记录；
     - **`Δ子`（跨尺度涟漪账）**：完整 `ZiRippleReport` + `ZoomSpan`（复合 `L1` 字默认展示聚合视图 $\Delta_W$，点击按 `ZoomSpan` 无损下钻 `subtape` 底层每一枚 `L0` 原子微帧）。
   - **流畅性来自结构，绝不来自阉割信息：** 靠 Persistent DAG 结构共享、子句读足迹跳过与前端视口按需渲染，自然兼顾“全息无损”与“毫秒丝滑”。
2. **双阶段按键流水线（保证输入法零卡顿）：**
   - **Phase 1 · 同步热路径（主线程）**：递增 `epoch` → 增量词法/语法重扫受影响子句 → 64-bit 布隆足迹 **`read_syms ∩ ΔS == ∅`** 之子句 `O(1)` 复用旧 `FullGlyphDelta` 节点 → 算子只读求值 `propose_delta` → `commit_delta` 落盘并内联触发 `ZiRippleEngine` → 刷新当前视口高亮与聚合视图。
   - **Phase 2 · 异步求解回填（离线 Web Worker）**：在独立 Worker `ScratchArena` 运行重型 `F1–F5`（有限反例搜索、`覆` 环路和乐、`BigRat` 单形/TV 界），带 `epoch` 戳无锁回填 UI；用户输入新字即丢弃过期 `epoch`。
3. **`ZiRippleEngine` 跨尺度 `子` 三轴增量传播（`O(|Cone|)`，锚定 `Dao.Core.ScaleUnit`）：**
   - **本 `子` 健康向量（`SelfZiHealthDelta`）**：即时重核五判准（非退化异态、闭蕴、写隔离、净储余裕、无戾），捕捉解体退场 `退`；
   - **横向因果光锥（`HorizontalConeDelta`）**：分离受写隔离保护的 `shielded_peers`（Frame 断言零扰动）与下游/共享池波及的 `rippled_peers`（精准捕获 `TEAR_AMBIENT_SIDECHANNEL`）；
   - **纵向母子链（`VerticalAscentDelta`）**：微 `子` 振荡若落入父 `母子` 同一闭合宏纤维且未穿底线，标记 **`DYNAMIC_OSCILLATION_SHIELDED`（绿盾）`O(1)` 早停**；若发生裂蕴穿底线或异命合纤，标红 **`INTRA_YUN_LEAKAGE / INTER_YUN_AGGREGATION_LEAKAGE`** 一路上溯至受损顶层 `母子`。
4. **图灵长循环对数检查点时间旅行：** `立运曰…乃止。` 采用近密远疏的**对数衰减检查点环**（近端 $1,2,4,\dots$，远端按 $2^k$ 留存 `StateRoots` 与局部变量快照），百万步轨迹拖动时间轴迅速重放直达精确执行帧。

### 4.3 统一离线严格 CSP `wen4_workbench`（四联动视图 + 六大核心质量门）

在零外网、严格 CSP（`default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; connect-src 'none'`）单页离线工作台中，四块画布绑定同一个 `glyph_idx` 光标实时联动：
1. **无括号活文画布（左）**：每字算子带直观极性底色、四壁外护栏边栏与复合字 `ZoomSpan` 下钻角标；悬停任意算子字弹出 **71 字只读偏旁透视卡**（正体构形 + `運=辶+軍` 勘误 + 精确数学签名，底部标注“只读透视·零入核”）。
2. **实时四账 `FullGlyphDelta` 瀑布 × 纤维显微镜 × 【`子` 跨尺度涟漪树】（中）**：逐字无损展开 `ΔΦ · Δ信 · Δ变 · Δ子` 结构化详情，支持 `macro | atomic` 缩放切换（点击即下钻 `ZoomSpan` 底层 `L0` 微帧）；遇 `裂蕴` 展双纤维卡，遇 `Δ子` 渲染绿盾早停母 `子`、红线上透链路与灰盾写隔离邻 `子`。
3. **三极验签与 `F0–F5` 反例/有理单形视窗（右上）**：实时亮出 Rust `daoli-kernel` / `wen4-kernel.wasm` / Lean 4.30 `0`-ax 三极绿灯、目标栈 $\mathcal{V}$ 消解进度与 `F5` 精确 `BigRat` 概率条形图。
4. **纪年账本 & 图灵时间旅行轴（右下）**：一轴切换 `退` 历史快照与 `运` 对数检查点步进，并可一键拉出 `临` 反事实沙箱做平行因果推演。

| 质量门 | 硬性验收目标（聚焦语义无损与流畅体验，不玩字节/行数高尔夫） |
| :--- | :--- |
| **`SLA-1` 逐字增量响应** | 5,000 字长文中段单字编辑，同步热路径流畅无感（`read_syms` 跳过 + Worker 异步 `F1–F5`，典型 `< 5 ms`） |
| **`SLA-2` 全息无损完整捕捉** | 开放结构化 `FullGlyphDelta` **零位宽截断、零静默暗改**：`fold(I_0, Δ_1..Δ_N) == I_N` 比特恒等，`L1→L0` 无损下钻，Persistent DAG 共享无内存泄漏 |
| **`SLA-3` 任意字位/下钻/时间旅行** | 历史任意 `glyph_idx` 即时切态、复合字点击即时展开 `ZoomSpan` 底层微帧、长循环对数检查点顺畅回放 |
| **`SLA-4` 零外网 / 零浮点 / 零导入** | `daoli_seed_wasm.wasm`、`wen4-stage2.wasm`、`wen4-kernel.wasm` 全量 **`0` imports、`0` 浮点指令**；严格 CSP 零外联 |
| **`SLA-5` 三极核裁决一致性** | 全量语料 + 负向篡改套件（`K-ATK-1..15`、`G-ATK-1..7`、`E-TOTALITY-LEAK`、`E-WALL4-STRATA`）三极 **100% 一致** |
| **`SLA-6` 零回归基线守恒** | `M0–M5` 全程保持 `living_workbench.mjs`、`seed_workbench.mjs`、`test_referee_py.py`、`test_gate7_holdout.mjs` **100% 全绿** |

---

## 第五篇 · `M0–M6` 完整分阶段实施路线图、文件落位表与硬核验收门禁

### 5.1 统一里程碑依赖拓扑（`M0 → M6` 单一主干）

```mermaid
flowchart LR
    M0["M0: 05 纯数学三骨头 + 开放纤维与五铁律 Lean 证明"]
    M1["M1: 原生 daoli-kernel v2 (DCERT v2) + 直连无括号前端"]
    M2["M2: FullGlyphDelta 完整捕捉引擎 + 首个 Ren 手感把关点"]
    M3["M3: 逻辑层无括号重写 (wen4-li + wen4-meta + seed-spec)"]
    M4["M4: 离线活工作台 (FullGlyphDelta + 涟漪树 + 71 字偏旁镜)"]
    M5["M5: 编译器与 daoli-kernel v2 无括号全自举 (stage2 == stage3)"]
    M6["M6: 零西方骨架门禁与 Wen 3.0 归档封印"]

    M0 --> M1
    M0 --> M2
    M1 --> M2
    M1 --> M3
    M2 --> M3
    M2 --> M4
    M3 --> M5
    M4 --> M6
    M5 --> M6
```

### 5.2 分阶段精确落位、可执行验收命令与新审计尺子探针

> **全阶段执行纪律与新审查员尺子（Ren 第一性原理铁律）：**
> 1. Node 23 执行 WASM 回归一律加 **`node --no-maglev`**；Python 单测使用 **`python3 -B -O`**；活跃区严禁本机绝对路径；
> 2. **审查员与门禁不再以任何字节/行数/位宽压缩指标为通过条件**，改为全力猎杀四类真缺陷：**① 隐蔽的固定 bit/位掩码简化；② 信息有损摘要或静默暗改旁道；③ 为迁就旧 `v1.1` 代码而写的畸形绕路；④ 西方括号偷渡、Cyc 常识硬编码或逻辑可靠性漏洞**。

| 阶段 | 精确仓库落位与核心交付物 | 强制可执行验收命令与通过阈值 | 专属反作弊探针（Anti-Cheating Probes） |
| :---: | :--- | :--- | :--- |
| **`M0`**<br>规范、三骨头与五铁律底座 | - `wen/spec/` 落地 `wen4_canon_05.json`（`CANON_VERSION="05-wen4-first-principles"` + 开放无损 `FullGlyphDelta` 契约，零位图压缩）、`wen4_grammar_v1.json`、`kangxi_214_operators.json`（`71` 字含 `運=辶+軍`）、`verify_wen4_spec.py`<br>- `formal/Dao/Core/CoproductAndCovering.lean`（Rank-0 `0`-ax：`H_5` + `heytingFiveAdjunction` + `CoverSite(localValid, chartOf)` + `WallTaint/StepMachine` + **`PrecondFiber / PartialOp / RefinesOp / CompCompat / orthoDisjointRefutesDirectComp / bridgeMorphismRestoresComp`**）<br>- `formal/Dao/Analysis/RationalStochasticSlice.lean`（Rank-1 `F5` 同态 + TV $= 1/2$ + `ratBayesRecover`）<br>- `wen/proofs/Wen4TraceSoundness.lean`（`import Init` `0`-ax：含 **`FramedMachine / deltaIsExecutionDeterministic / commitListPreservesAllOutside / ZoomClosure`**） | 1. `python3 formal/scripts/check_architecture.py` → `0` 违例（含 `Dao.Analysis` 注释零禁用词）<br>2. `cd formal/core-isolated && lake build` → `0` 警告<br>3. `cd formal && lake build && lake test` → Rank-0 全 `[]`（含 `sparseCases false`）<br>4. `lean -DwarningAsError=true wen/proofs/Wen4TraceSoundness.lean` → `[]`<br>5. `python3 -B -O wen/spec/verify_wen4_spec.py` → `EXIT=0` | - 临时删除 `chartOf` 检验是否漏入 `Classical.choice`<br>- 在 `RationalStochasticSlice.lean` 注释中插入禁用领域词，确认 `check_architecture.py` 100% 拦下<br>- 核对 `THEWAY.md` `0` `.lean`/`Dao.` 引用及 `L0` 核零常识词条 |
| **`M1`**<br>原生 `daoli-kernel v2` + 直连无括号前端 | - **演进 `wen/crates/daoli-kernel/` 至 `v2`（`"DCERT\x02"`）**：原生支持 `05` 正典、开放条件纤维头（`PrecondHeader`）、四壁外护栏与 `ExecDecl`/`运 [Eff]` 单向隔离及纯 `S1` `0`-ax Lean 4 导出（零 `unsafe`、零浮点；旧 `v1.1` 仅留作历史回归基线）<br>- 新建 `#![no_std]` `wen/crates/daoli-wen4-goal/`（零 `elab` 依赖、`SkipProofBody`、30 行宇宙阶头规则，直连 `v2`）<br>- 新建 `wen/crates/daoli-wen4-elab/`（五习语 + `F3` LCF 算术重建 + `辞曰「…」` 经传分流 + `细化/增须` 解析，直连 `v2`，**零 `v1.1` 线缆绕路 hack**）<br>- 五大体裁 16 篇纯无括号微语料（`wen/tests/wen4_corpus/`） | 1. `cargo test -p daoli-kernel -p daoli-wen4-goal -p daoli-wen4-elab` 全绿<br>2. `daoli-wen4-goal/Cargo.toml` 静态审计 `0` `elab`/`seed`/`smt` 依赖<br>3. 16 篇微语料经 `daoli-kernel v2` 验签并导 `0`-ax Lean 4 重放全绿<br>4. `SLA-6` 既有基线全绿 | - **`P-EFF`**：`立律曰` 调未证停 `立运曰` → 前端与 `daoli-kernel v2` 双层原生报 `E-TOTALITY-LEAK`<br>- **`P-PRON`**：双同域变元后写 `其` → 100% 报 `缺 [E-WEN4-PRONOUN-AMBIG]`<br>- **`P-WALL4`**：同层 `处上格理一，述下格理一` → 100% 报 `E-WALL4-STRATA`<br>- **`P-NO-HACK`**：审查无任何为迁就 `v1.1` 二进制而设的妥协线缆绕路 |
| **`M2`**<br>`FullGlyphDelta` 完整捕捉引擎<br>**★ 首个 Ren 手感把关点 ★** | - `wen/crates/daoli-seed/` 升级 `05` 典范：**`mod sealed_slab`**（持久池/草稿区隔离、`ReadOnlyStateView`、唯一写入门 `commit_delta`）+ **开放无损结构化 `FullGlyphDelta`**（彻底无 `2 B/glyph` 位图压缩）+ **`PrecondNode` 无界 DAG** + **`ZiRippleEngine`**（五判准/横向光锥/纵向屏蔽与上透）+ **`ZoomSpan`** + 读足迹跳过 + `F5` 懒惰 Kronecker `并` + 对数检查点<br>- `wen/referee-py/wen_witness_replay.py` 扩展支持 `05` 独立精确 `Fraction` 重放（清晰无行数枷锁）<br>- `wen/proofs/SeedMachineSoundness.lean` 扩证 `05` | 1. `cargo test -p daoli-seed` + `daoli-seed-wasm` 零导入零浮点检验<br>2. `python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py` 全绿<br>3. `SLA-1`–`SLA-3` 增量响应流畅、全量 `FullGlyphDelta` 折叠比特恒等与 `ZoomSpan` 无损下钻全绿<br>4. **★ 交付 CLI + 最小预览给 Ren 亲手试写五体裁与 `拿` 细化族确认手感后再进 `M3`！** | - **`P-SILENT-WRITE`**：扫描 `ops/**` 禁 `&mut SessionSlab`/`unsafe`/`Cell`/`RefCell` + `trybuild` 编译失败 + 500 随机流差分折叠比特恒等<br>- **`P-FRAME-LEAK`**：伪算子偷写足迹外通道 100% 返 `Err(FrameViolation)` 且零污染<br>- **`P-ZIP-RIPPLE`**：三层母子暗耗 100% 标红 `INTRA_YUN_LEAKAGE`；闭蕴内振荡标绿早停<br>- **`P-ORTHO-DOMAIN`**：`FRESH_ALPHA_POOL` 20 轮 α-置换五态 100% 精准分离<br>- **`P-NO-LOSSY` / `P-RESET` / `P-NOFLOAT`**：审查零固定位宽截断 + 千次 reset 零损坏 + `0` 浮点指令 |
| **`M3`**<br>逻辑层全面无括号化 | - 基于 `daoli-kernel v2` 重写 `wen/wen4-li/`（6 证明模块 + 无括号 `文理执核`，`146` 源码律 / `222` 导出 `0`-ax 定理）、`wen/wen4-meta/`（6 模块 Wall-4 升格自证，`298` 源码律 / `293` 导出 `0`-ax 定理）与 `wen/wen4-seed-spec/`（种机健全性无括号自述 + Lean `↔` 桥） | 1. 全部声明 `goal_origin === "daoli-wen4-goal"`、`S1` 洁净<br>2. Rust `daoli-kernel v2` 验签通过 + Lean `4.30.0-rc2` `#print axioms == []`<br>3. 全部 `↔` 双向桥回归 + `37/37` + `6/6` 篡改全拦 | - 逐条篡改目标结论 / 污点位 / 宇宙层 43 处，验证 `daoli-wen4-goal` 与 `daoli-kernel v2` 100% 拒绝<br>- 静态扫描 `wen4-li/`、`wen4-meta/`、`wen4-seed-spec/` 确认 `0` 西方括号与 `;` |
| **`M4`**<br>统一离线活工作台 | - `wen/workbench/` 升级为严格 CSP 四联动工作台（无括号编辑器 + 开放无损 `FullGlyphDelta` 瀑布 + 【`子` 跨尺度涟漪树】+ `macro/atomic` 缩放 + `daoli-kernel v2` 三极验签 + 纪年/图灵时间轴 + 71 字只读偏旁镜 + Worker 异步 `F1–F5`） | 1. `node --no-maglev wen/tests/living_workbench.mjs` & `seed_workbench.mjs` + 新增 `wen4_workbench.mjs` 全绿<br>2. `SLA-1`–`SLA-4` 实测全绿<br>3. 严格 CSP 审计 `0` 外网请求、`0` `eval` | - 断网跑完整 5 体裁演示、`L1→L0` 无损下钻与百万步 `运` 时间轴拖动<br>- 篡改 `kangxi_214_operators.json` 字段验证核心裁决字节级零变化（守死 §5.2 只读铁壁） |
| **`M5`**<br>全自举：编译器 + `v2` 微核 | - 过渡种子 `wen3_to_wen4_transpiler`<br>- `wen/wen4-compiler/`（7 模块无括号重写，含 `定整/字列/序阵` 原语与 Track C 元数据发射）<br>- `wen/wen4-kernel/`（9 模块无括号重写，完整实现 **`daoli-kernel v2`（`"DCERT\x02"`）** 规约，由 `wen4-stage2.wasm` 编出零导入 `wen4-kernel.wasm`） | 1. **`sha256(wen4-stage2.wasm) == sha256(wen4-stage3.wasm)`**（`bit_exact = true`、`0` imports、`0` floats）<br>2. 自举 `wen4-kernel.wasm` 与 Rust `daoli-kernel v2` 在全量 `v2` 差分套件、`K-ATK-1..15`、`G-ATK-1..7`、`wen4-li/meta`、`2,271+` census 上 **100% 同裁决**<br>3. 擦除污点测试（隐藏于被擦除证明参数的 `S2/S3`）100% 保留于 `Ledger` | - **`P-KT`**：Rust `daoli-kernel v2` × 自举 `wen4-kernel.wasm` × Lean 4.30 三源同态比对防 Ken Thompson 后门 |
| **`M6`**<br>减法退役与终极封印 | - 启用全仓活跃 `.wen` 零西方骨架静态门禁（零 `{}`/`()`/`[]`/`->`/`=>`/`.{`/`@`/`;`）<br>- 建 **`refs/salvage/wen3-pre-retirement-YYYYMMDD`** 永久只增备份后，将 `Wen 3.0` 与旧 `v1.1` 历史产物迁入 `history/wen3-archive/`<br>- 切换 `run_all.mjs` 主干至「文 4.0」（`daoli-kernel v2` + `FullGlyphDelta`）全链 | 1. `EXACT_LEAN=0 node --no-maglev wen/tests/run_all.mjs --tier inner` 全绿<br>2. `node --no-maglev wen/tests/run_all.mjs --tier all` 全绿<br>3. 全仓活跃区 `0` 本机绝对路径、`0` 西方骨架、`0` 断链<br>4. 三极异构终极核对：Rust `daoli-kernel v2` × 自举 `wen4-kernel.wasm` × Lean 4.30 `0`-ax 全量同裁决 | - 核验 `git rev-parse refs/salvage/wen3-pre-retirement-*` 存在且未执行 `git prune` / `git clean`<br>- 独立跨模型按新审查尺子审阅全量门禁日志后方准合并 `main` |

### 5.3 红队审计（`05`）、深度补强（`06 / 07`）与第一性原理重构（v3）闭环索引

| 审计 / 补强 / 重构条目 | 闭合落位与机制 |
| :--- | :--- |
| **`[v3 结构重构]` 原生 `daoli-kernel v2` + `FullGlyphDelta`** | 彻底废除“永久不动旧 `v1.1` 微核”、“`2 B/glyph` `u16` `20 KB` 位图压缩”与“死卡 `12 MiB` / `≤ 188 LOC`”教条；`M1` 原生演进 `daoli-kernel v2`（`"DCERT\x02"`，零 `v1.1` 妥协绕路），`M2` 落地开放无损 `FullGlyphDelta`，§5.2 换上新审查员尺子 |
| **`[BLOCKER-1..4]`** 语法、宇宙阶与四壁原生隔离 | §1.6 `daoli-kernel v2` 原生四壁与 `运` 隔离 · §2.1 `wen4_grammar_v1`（`立律曰…证：…毕。`、强制 `曰/之`、9 级优先级、唯一 `其`、`F3` LCF 重建、`辞曰「…」`、30 行共享宇宙阶头规则）+ §2.2 五标杆全校准 |
| **`[HIGH-1..4]` & `[MEDIUM-1..5]` & `[LOW-1..2]`** | §4.1 `SessionSlab`/`ScratchArena` 逻辑隔离 · §1.4 `CoverSite(localValid, chartOf)` + 懒惰 Kronecker + `heytingFiveAdjunction` + `sparseCases false` + 注释护栏 · §1.1/§1.3/§5.1 统一 `05` 正典与 `M0–M6` · §1.5 71 字含 `運=辶+軍` 与 §5.2 只读铁壁 · §3.3 系统原语/过渡种子 + `SLA-6`/`refs/salvage/` |
| **`[06 / 07]` 开放 $\Phi_g$ 与完整捕捉五铁律** | §1.2 双层剥离 + 反单调展开 + 五铁律（含非经典测量反作用回写与三重 `缺`） · §1.4 `PrecondFiber/FramedMachine/ZoomClosure` Lean 契约 · §2.3 四壁外护栏/Δ子列 + `拿`五态表 · §4.1–§4.3 `sealed_slab`/`FullGlyphDelta`/`ZiRippleEngine`/`ZoomSpan` · §5.2 四道完整性探针 |
| **`[Deep-Comb]` 量子梳深潜四结论** | §1.1 三大不可约母结构属归位与 `合`/`同_obj` 经典涌现定位 · §1.2 非对易 `WriteFootprint` 回写与三重 `缺` · §1.4 `ratBayesRecover` + 非交换 Pinsker–KL 红线（`+0.022164`）+ 非布尔 `守` 零新增 `L0` · §6.1 两条外部 `[开放]` 物理/创维前沿 |

---

## 第六篇 · 诚实认识论边界总账 + 请 Ren 拍板的终审决策清单

### 6.1 什么是 `[可完整交付]`，什么是 `[永久硬界]` 与 `[开放]` 前沿

诚实是地板，不是目标；把边界划清，才配谈真正的雄心：

| 类别 | 精确项与边界判据 | 认识论地位 |
| :--- | :--- | :---: |
| **一字一算子、开放条件纤维与模内 100% 完整捕捉** | `05` 正典 + 无界 `PrecondNode` 条件纤维 DAG + 完整捕捉五铁律（`sealed_slab` 编译期封禁暗改 + 开放无损结构化 `FullGlyphDelta` 四账 + `ZiRippleEngine` + `ZoomSpan`）实现**模型内数学与编译器双重保证的 100% 零漏捕** | `[可完整交付]` |
| **超越 Lean 的结构体验与清晰可审三极可信基** | 实时反例/纤维显微镜 + 内建四壁外护栏 + 清晰可演进异构三极微核（Rust `daoli-kernel` × 自举 `wen4-kernel.wasm` × Lean 4.30 `0`-ax）+ 离线严格 CSP 四联动活工作台 | `[可完整交付]` |
| **受控古典经传写史与因果叙事** | `wen4_grammar_v1` 结合《春秋/左传》`辞曰「…」` 经传双织，实现零故事词可执行写史（`退` 账本 + `覆` 对勘）与因果叙事（`裂蕴` 悬念 + `临` 反事实沙箱） | `[可完整交付]` |
| **模外现实 `蕴_世` 永敞开（`验 ⊭ 常`）** | 无论模型内捕捉如何 100% 完备、测试与史料如何全绿，有限观测永不能预先穷尽现实世界的未知隐耦合（`soundPrefixMonitorPassesBad`）；遇反例即经 `裂蕴 + 探蕴` 动态生长 `PrecondNode::Refines` 新叶持续演化 | `[永久硬界]` |
| **Gödel / Lawvere 自证硬界（Wall-4）** | `wen4-meta/` 只能在更高宇宙层 `Sort (u+1)` 证明下层 `Sort u` 性质；任何一致的第 $n$ 层系统**永不可于同层自证自身一致性 `Con(T)`** | `[永久硬界]` |
| **停机不可判定与 Rice 定理** | 图灵完备 `立运曰…乃止。` 不存在通用停机判定器；单向停机屏障必须永驻，未补良基秩证明的 `运` 绝不可混入 `理 [S1]` | `[永久硬界]` |
| **律义之界（`独 ⊭ 义`）与公开立场** | 动力学与物理可行性（如“物理上拿得起”）永推不出“应当如何选择”（`ParamIndep.notEntails`）；“生生”与“向〔生〕”作为公开立场留在 [`THEWAY.md`](../../../THEWAY.md)，绝不偷渡成定理 | `[永久硬界]` / `【立】` |
| **连续超越函数边界** | 非有限实分析、连续测度与 $\mathrm{KL}$ / $e^\mu - 1$ 等超越函数不可用浮点塞入 `daoli-seed`，必须经 **`归图`** 诚实桥接 Lean 4 / Mathlib | `[永久硬界]` |
| **无约束自由散文开放域** | 任意未经 `曰/之` 锚定的自由文学修辞可原样安放于 **`辞曰「…」`**（保留完整文学尊严与史料原声），但绝不假借自然语言猜测将其冒充为机器已证的 `理 [S1]` 命题 | `[永久硬界]` |
| **`(3+1)`D 局域张量商与低熵初态起源（Past Hypothesis）** | 现有模型将经典扇区划分与指针基作为外部输入；高维量子希尔伯特空间凭何第一性原理机制同时涌现极低初态熵与 `(3+1)`D 局域张量商，仍属基础物理未决前沿（[`DEEP-COMB-SYNTHESIS.zh.md`](../deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md) §4.3） | `[开放]` |
| **固定签名梳之外的真正创维开放新颖性** | `L1` 内 `探蕴` 动态长 `PrecondNode::Refines` 叶（已知域/隐自由度内扩纤维）**可 100% 交付**；无预先占位符的态空间维数与类型宇宙动力学生成且自动保 `P3` 跨层环贯，属超越固定签名梳的外部前沿 | `[开放]` |

### 6.2 已获 Ren 拍板定案的四项总纲铁律（`M0 → M6` 正在执行）

1. **D1 · 锁定 `05-wen4-first-principles` 正典 + 双层条件纤维体系**：启用 `16` 枚纯原子 + `L0⁺`（`混·并`）+ 固定 4-bit `四壁外护栏` + 无界开放条件纤维 DAG $\Phi_g$（`定/缺/逾/悖` + 正交 `愿` 警，严守反 Cyc 铁律）；`并证` 改名 **`合证`**，彻底退役 **`化 / 称 / 迭(原语) / 略`**。
2. **D2 · 锁定 `wen4_grammar_v1` 经传双织与零故事词铁律**：统一 `立律曰…证：…毕。` / `立运曰…乃止。`、强制 `曰` 引入 + `之` 显式投影、开放细化 `细化…增须…` 及《春秋/左传》**`辞曰「…」`** 经传双织，兼顾古典文气与 100% 确定性编译。
3. **D3 · 锁定「原生 `daoli-kernel v2` + 开放无损 `FullGlyphDelta` + 差分即执行完整捕捉」铁律**：遵循“能进步就改、绝不纠结字节体积与行数上限”——`M1` 原生演进 **`daoli-kernel v2`（`"DCERT\x02"`）** 取代旧 `v1.1` 线缆绕路；彻底废除 `2 B/glyph` 位图压缩，以开放无损结构化 **`FullGlyphDelta`** + `mod sealed_slab`（`commit_delta`）+ `ZiRippleEngine` + `ZoomSpan` 完整捕捉 `ΔΦ·Δ信·Δ变·Δ子`，并全面启用新审查员尺子。
4. **D4 · 按 `M0 → M6` 推进并在 `M2` 设首个 Ren 手感把关点**：`M0`（Lean 三骨头 + 开放纤维 + 五铁律 `0`-ax 补证）→ `M1`（原生 `daoli-kernel v2` + 直连无括号前端）→ `M2`（`FullGlyphDelta` 完整捕捉引擎 + 全部完整性反作弊探针，交付 Ren 亲手试写五体裁与 `拿` 细化族验收手感）→ `M3–M6`（全仓无括号重写、离线活工作台、`v2` 全自举与 `Wen 3.0` 归档）。
