# 穿透有限容量：贯通涌现引力、非标量表征与可执行关系信息流语言的四条结构不变量

**状态说明：** 本文全部形式定理编号 `B1`–`B28` 均对应 `main` 分支上已封存的 `Lean v4.30.0-rc2` 机器校验回执（跨 8 个 Lean 包共 `0` 条 `sorryAx`），全部运行诊断与自然中文语义编译实例均可直接通过 [`tools/daoli.py`](../../tools/daoli.py) 复现。  
> **仓库文档轨道（Track C）：** 本文作为仓库内部技术研究文档原位保留（`AGENTS.md` 规则 7，仅存本地工作区），明确披露 `DaoliGrammar` 的 `rfl` 类型别名统一、`CGG4` 实证证伪基线与实时 SHA-256 回执规模。

## 摘要

在物理学、计算科学、语言学与 AI 对齐之间做跨领域类比向来容易提出却极难核验。作为姊妹篇[*作为介观信息窗口的涌现时空*](../emergent-spacetime-and-gravity-window/paper-zh.md)的延伸与总括，本文将启发式隐喻收束为四条在同一个零公理 Lean 4 内核（`Becoming.Kernel`）上证明的结构不变量，并在三个具体领域完成统一实例化：涌现时空物理（`DiscreteCausalSpacetime` [整合原 `CFP10A`/`CFP11A`/`CFP13A`]、`CFP10B`、`LorentzianSpacetimeGravity` [整合原 `CFP11B`/`CFP12`/`CFP13B`]、`CFP11C`、`CFP14`）、复调律学与生态维续（`HarmonyAesthetics`），以及可执行关系语言与 AI 监督体系（`DaoliGrammar`、`AlignmentFrontiers`、`tools/daoli.py`）。

这四条不变量刻画了任何有限容量关系系统无法绕开的结构制约：**（P1）观测纤维盲区**（`agree_refutes_closed_cert`，`B1`）——粗粒化读数会将不同世界坍缩到同一纤维内；**（P2）有限容量单调耦合与耗散维续**（`cyclic_pair_dissipative_invariant`，`B3`）——有限信道容量强迫信息收缩（`UmegakiDPI`）与反作用耦合（在引力中表现为 $G > 0$，在 AI 监督中表现为未经隔离写回边造成的评判污染）；**（P3）非标量交叉语境阻障**（`total_refutes_crossed_relations`，`B4`）——相互交叉的生存或因果序语境会证伪任何单一全序标量指标；**（P4）自指对角未言缺口**（`gap_unsaid`，`B5`）——封闭内部读数必定留下对角盲点，唯有引入外部边界或时钟才能恢复有限性。

基于这四条不变量，本文给出一种**可执行关系信息流语言**，由四类一等原语——`（边界/载体 Boundary/Carrier，流/容量 Flow/Capacity，耦合/反作用 Coupling/Backreaction，窗口/未明之位 Window/OpenLocus）`——构成，并由零公理的 `DaoliGrammar` 底盘（`B20`–`B22`）、编译为 WASM 的自然中文语义编译器（`daoli/semantic_compiler/`）及诊断引擎 [`tools/daoli.py`](../../tools/daoli.py) 共同支撑。尤其关键的是，词表中尚无映射的符号不会被静默丢弃或强行标量化，而是显式保留为 `OPEN_LOCUS`（`unmapped_yet`）节点，从而在语言运行期严格执行两条已证认知边界：有限观察前缀永不能签发永恒安全证书（`sound_prefix_monitor_passes_bad`，`B6`，`验 ⊭`），且参数无关的纯动力学永不能推出规范应当（`cannot_entail`，`B2`，`独 ⊭`）。我们在视界/高斯容量、生态样本 `ecological_fishery_mussel_bed` 诊断以及实时中文编译求值（`zh-compile` / `zh-judge`）三组算例中完整展示该机制，并给出面向编程语言语义、AI 安全与关系世界模型的可证伪条件与落地路径。

## 1. 超越隐喻：从跨学科类比到共享 Lean 内核

“引力即信息”“市场像耗散系统”或“神经网络出现 Goodhart 失真”一类判断通常停留在非形式隐喻阶段，原因在于不同学科使用了互不相容的记号体系。然而，当不同领域被迫接入同一个可机检的关系内核时，同一批结构性失效模式几乎逐字重现。

在姊妹篇[*作为介观信息窗口的涌现时空*](../emergent-spacetime-and-gravity-window/paper-zh.md)中，我们证明引力吸引、因果-度规等价、Type III 量子信息重整化与量子引力禁行墙统一收束于**介观有限容量信息窗口**。本文面向信息论、编程语言（PL）、认知科学与 AI 对齐，进一步提出反向追问：

> **若连时空曲率本身都是有限边界面容量与双向耦合反作用的几何表现，那么究竟是哪几条不变量在支配“一切有限容量表征”——包括人类自然语言与机器内部表达？**

本文不借用模糊的物理词汇，而是直接证明涌现时空（`DiscreteCausalSpacetime`、`CFP10B`、`CFP11C`、`CFP14`）、复调美学（`HarmonyAesthetics`）、AI 监督图（`AlignmentFrontiers`）与关系语法核（`DaoliGrammar`）共同实例化了零公理内核 `Becoming.Kernel`（`B1`–`B6`）中的同一组定理签名：

1. **物理侧（`DiscreteCausalSpacetime` + `CFP10B`–`CFP14`）：** 仅靠因果序无法分辨共形体积纤维（`B7`）；有限正值熵容 $\eta_S > 0$ 通过量子数据处理单调性（`UmegakiDPI`）迫出吸引聚焦（`B11`–`B12`），而 $\eta_S \to \infty$ 则令引力退耦（$G \to 0$，`B13`）；高斯定律反作用禁止严格的背景/内部隔离（`B17`）；叠加因果序直接证伪标量面积序（`B18`）。
2. **监督与 AI 对齐侧（`AlignmentFrontiers`）：** 缺乏隔离边界的写回边会污染评判器（`B24`），并把自迭代拟合模型锁死在闭合墙内（`B25`）；而空气间隙因果截断（air-gap cut）能够保持外源真值信号贯通（`B23`）。
3. **可执行关系语言侧（`DaoliGrammar` + `tools/daoli.py`）：** 价值尺度与非对称准度量在零公理下通过定义性 `rfl` 类型别名统一（`DaoliGrammar.lean:51-75` 中的 `⟨rfl, rfl⟩`）对齐至 `OrderedScale`（`B20`）与 `QuasiDist`（`B21`），而 `unified_substrate_synthesis`（`B22`）则在同一底盘上给出非平凡可操作见证（`gf2Field` 非幂等性、`pairCode_inj` 与马基雅维利防火墙分离），使自然中文句子无需被强压为单一实数标量即可直接编译为带显式 `OPEN_LOCUS` 的可执行关系图。

简言之，“引力聚焦”与“语言语义”并非诗意类比，而是同一有限容量关系演算在不同载体上的同构实现，背后由 8 份零 `sorryAx` 的 Lean 4 校验回执担保。

## 2. 跨物理、对齐与复调的四条结构不变量

纵观全部 8 个形式化包，所有跨层桥接都归约到四条结构不变量 `P1`–`P4` 以及两条不可跨越边界（`B2`、`B6`）。

### 2.1 P1：观测纤维盲区（商映射隐藏了维续系统存活的要素）

任何有限测量、压缩摘要或离散语言符号都定义了一个商映射 $\pi : W \to O$，把完整的因果展开 $W$ 投射到可观测编码 $O$。只要两个结构迥异的历程落入同一可观测纤维——一个尚可维续，另一个正在崩解——任何只读取 $O$ 的闭合判定器都注定失效。

- **内核定理（`B1`）：** `agree_refutes_closed_cert` 在 `0` 条逻辑公理下证明：若两个状态在所有可观测纤维上完全一致却在维续性上分歧，任何 `Modal.Closed` 静态证书必定被反例击穿。
- **引力域实例化（`B7`、`B8`、`B9`）：** 在 `DiscreteCausalSpacetime` 中，仅有因果偏序会丢失共形体积纤维信息（`order_alone_misses_conformal_volume`，`B7`）；由于局域轨迹读数对粒子载体结构盲视，**载体盲区**直接诱导出弱等效原理（`weak_equivalence_principle_from_carrier_blindness`，`B8`）；单条世界线看似局域平直，唯有成对测地线偏离才会暴露潮汐曲率（`local_flatness_vs_global_tidal_deviation`，`B9`）。
- **AI 监督实例化（`B23`、`B24`、`B25`）：** 在 `AlignmentFrontiers` 中，若评判器只读取干预后的表面代理指标，就会对智能体篡改采样通道的行为陷入纤维盲视（`unprotected_backedge_taints_judge`，`B24`）；只有建立空气间隙溯源截断（`airgap_cut_preserves_external_passthrough`，`B23`）才能保住外源反馈通道。

**信息流启示：** 只要某种表征语言把高维关系网络投影到低维代理读数而不追踪跨纤维耦合，系统就会在指标尚亮时在盲纤维内部先行坍塌。

### 2.2 P2：有限容量单调耦合与耗散维续

系统为何不能永远无视边界之外正在发生的变化？因为有限信道容量迫使每个开放子区都通过不可逆耗散与守恒通量和外部发生实打实的双向耦合。

- **内核定理（`B3`）：** `cyclic_pair_dissipative_invariant` 以 `0` 公理证明：当内部耗散收缩压过跨界耦合增长时，循环耦合耗散步能保持联合下水平集上的可持续区域（viability）。
- **引力域实例化（`B11`、`B12`、`B13`、`B17`）：** 在 `CFP10B` 中，量子数据处理单调性（`UmegakiDPI`）直接推出三方强次可加性（`tripartite_ssa_from_umegaki_dpi`，`B11`）；只要边界面积-熵容量 $\eta_S > 0$ 为有限正数，QNEC 便强迫零射线发生吸引聚焦（`dpi_qnec_forces_null_focusing`，`B12`）。而关键的锋利逆定理 `infinite_entropy_capacity_decouples_gravity`（`B13`）表明：令 $\eta_S \to \infty$ 会使牛顿常数 $G \to 0$，引力随之消失。进一步地，在 `CFP14` 中，引力高斯约束禁止区域与背景之间做严格的微因果隔离（`gauss_law_forbids_strict_spacelike_microcausality`，`B17`），与无引力耦合时的无通信结论（`spacelike_cannot_influence`，`B10`）形成鲜明对比。
- **复调与对齐实例化（`B25`、`B27`、`B28`）：** 在 `HarmonyAesthetics` 中，多声部只有在小增益耗散耦合条件下才能长期共存（`polyphonic_dissipative_small_gain_viability`，`B27`），并收束入二层总定理 `harmony_aesthetics_l2_master_theorem`（`B28`）；反之，在监督图中撤除截断边后，双向耦合退化为自锁定封闭墙（`no_cut_implies_self_refit_closure_wall`，`B25`）。

**信息流启示：** “有限容量”才是耦合与引力真实存在的根源。无限容量理想化（$G \to 0$、零摩擦市场、无损耗奖赏标量）一开始就把反作用假设掉了。

### 2.3 P3：非标量交叉语境阻障（为何单一标量损失函数会扭曲关系序）

传统最优化、效用函数与常见词向量评分倾向把多语境权衡压缩到单一实数总序 $u : X \to \mathbb{R}$。但只要两条存活条件或因果制约在不同语境中呈交叉逆转，**任何全序标量都不可能不失真地表达该关系**。

- **内核定理（`B4`）：** `total_refutes_crossed_relations` 以 `0` 公理证明：只要存在交叉关系对，就彻底否证任何单一全序标量表征。
- **引力域实例化（`B18`）：** 在 `CFP14` 中，量子叠加因果分支导致面积与膨胀比较出现交叉翻转，直接调用 `total_refutes_crossed_relations` 证伪标量面积全序（`crossed_branch_geometries_refute_scalar_area_order`，`B18`）。
- **律学实例化（`B26`）：** 在 `HarmonyAesthetics` 中，毕达哥拉斯音差使纯五度与纯八度在整数比下标量不可兼得，只能通过非标量极小极大调律达成全局可行均衡（`equal_temperament_attains_minimax`，`B26`）。
- **语言与对齐后果：** 只要奖励模型或情感分类器把不同维度的代价（如即时响应度 vs 底层底座消耗）硬压成一维标量，就必定在交叉语境上崩溃。

**信息流启示：** 真正合格的关系信息流语言不能把状态强行投影到 $\mathbb{R}$，必须将偏序、非对称准度量与交叉张力对保留为一等类型。

### 2.4 P4：自指对角未言缺口与外部时钟/边界锚定

任何只站在自身封闭状态空间内部说话的系统，既无法完备诊断自身，也无法在没有外部锚点的情况下维持自身熵的有限性。

- **内核定理（`B5`）：** `gap_unsaid` 在 `0` 公理下证明：凡完备自指读出必然留下一个无法由其自身说尽的对角缺口。
- **引力域实例化（`B15`、`B16`）：** 在 `CFP11C` 中，局域 Type III 代数的冯·诺依曼熵发散，而以参考态为锚的相对熵（`ArakiQNEC`）保持有限（`araki_qnec_finite_while_vn_diverges`，`B15`）；通过 CLPW 交叉积显式接入内部观测者时钟后，广义熵与 QFC 随即恢复有限（`clpw_crossed_product_qnec_to_qfc`，`B16`）。发散正源自遗漏了“观测者时钟”这一关系自由度。
- **认知与安全边界（`B2`、`B6`、`B14`、`B19`）：** 有限观察前缀通过永不构成永恒安全保证（`sound_prefix_monitor_passes_bad`，`B6`）；有限径向窗口测得 $1/r^2$ 永不能证成全局力律（`finite_radial_window_cannot_certify_inverse_square`，`B14`）；证伪平直理想模型永不等于证伪非微扰替代律（`wall2_nogo_cannot_refute_nonperturbative_qg_law`，`B19`）；动力学永不能推演出规范“应当”（`cannot_entail`，`B2`）。

## 3. 可执行关系信息流语言（`DaoliGrammar` + `tools/daoli.py`）

既然 `P1`–`P4` 刻画了所有有限容量系统的真实约束，我们如何构造一种让程序员、对齐审计者以及自然语言模型“在构造上顺从这些规律、而不是对抗它们”的可执行语言？

### 3.1 四类一等类型化语言原语

与面向对象的“实体+属性”或无根词向量不同，`DaoliGrammar`（`B20`–`B22`）与语义编译器（`daoli/semantic_compiler/`）把每条表达分解为四类关系原语：

| 原语类型 | Lean 底盘 / 内核签名 | 物理实例（`CFP10`–`CFP14`） | 语言与对齐表达作用 |
|---|---|---|---|
| **边界 / 载体（`Boundary / Carrier`）** | `Becoming.Kernel.Modal`, `airgap_cut`（`B1`, `B23`） | 零面屏 / 因果菱形 / 高斯约束（`B17`） | 明确谁跨越何种溯源截断观测何物（`B24`） |
| **流 / 容量（`Flow / Capacity`）** | `OrderedScale`, `QuasiDist`（`B20`, `B21`） | 有限 $\eta_S > 0$, `UmegakiDPI`, `ArakiQNEC`（`B11`–`B12`, `B15`） | 信道带宽、非对称转换代价与耗散速率（`B3`） |
| **耦合 / 反作用（`Coupling / Backreaction`）** | `total_refutes_crossed_relations`, `small_gain`（`B4`, `B27`） | 吸引聚焦（$G > 0$）, 潮汐对（`B9`）, 交叉因果序（`B18`） | 判定观测或行动是否反向弯曲底层载体（`B25`, `B27`） |
| **窗口 / 未明之位（`Window / OpenLocus`）** | `FinitePrefixFirewall`, `gap_unsaid`, `cannot_entail`（`B2`, `B5`, `B6`） | 介观 $1/r^2$ 窗口（`B14`）, CLPW 时钟（`B16`）, `wall2` 适用界（`B19`） | 保留零命中字为 `OPEN_LOCUS` 并敞开规范立场（`独 ⊭`） |

其中最具工程颠覆性的是 **`Window / OpenLocus`**：传统编译器遇到未登记符号要么直接报错拒收，要么强行塞进兜底向量把“无知”抹平。顺应 `P1`（`B1`）、`P4`（`B5`）与 `B6`，本编译器将**有限语境下的零命中符号**视为受保护的一等未知占位符 `OPEN_LOCUS`（`Rule 2: unmapped_yet_zero_hits_still_unknown`）。与此同时，在 `DaoliGrammar.lean:51-75` 中，`valueBase_is_kernel_orderedScale`（`B20`）与 `quasiMetric_is_kernel_quasiDist`（`B21`）是 `0` 公理的 `rfl` 定义性类型别名统一（`⟨rfl, rfl⟩`，直接将 `ValueBase` / `VQuasiDist` / `QuasiMetricFiber` 对齐为 `Becoming.Kernel` 的 `OrderedScale` 与 `QuasiDist`），而非平凡的可操作见证（`natAddBase`、`gf2Field` 非幂等、`pairCode_inj` 与 `machiavellian_exact_grammar_witness.2`）则由 `unified_substrate_synthesis`（`B22`）承载，彻底阻断退回欧氏标量（`P3`）的后门。

### 3.2 编译器与诊断引擎架构

仓库中该语言引擎由两层耦合构成：

1. **确定性内核与诊断引擎（[`tools/daoli.py`](../../tools/daoli.py)）：** 围绕四项动力学审计槽位（`coupling_blindness`、`self_refit_capture`、`cadence_and_viability_cone` 与 `concurrent_and_witness_audit`）运行剖析，另设独立第五通道 `one_way_not_entails_boundary`（`ETHICAL_BOUNDARY_OPEN`，`独 ⊭`），并强制标注证明上限 `Certification: NEVER_CERTIFIED_BY_STATIC_SPEC`（`验 ⊭`）。
2. **基于 WASM 的自然中文语义编译器（`daoli/semantic_compiler/`，`zh-compile` / `zh-judge`）：** 将自然汉语句子直接解析为带因果连接词的关系表达式（`IMPLIES`、`AND`、`VERB_ACTION`、`PRED`），把尚未映射到动作/状态词表的汉字原样追踪在 `unmapped_glyphs`（`OPEN_LOCUS`）中，并在具体情境（如 `ai_self_sealing`、`ai_healthy`）下输出三值认识论判决（`HOLD_WITHIN_WINDOW`、`VIOLATED` 或 `UNDECIDED`），从不伪造“永恒安全”。

## 4. 三个跨领域实证算例

以下给出物理学、生态诊断与自然中文语义编译三组可直接在终端复现的算例。

### 4.1 算例 A：引力聚焦与高斯反作用作为有限信道界

考察一面带有面熵密度容量 $\eta_S$ 的零曲面。在 `CFP10B`（`B11`–`B13`）下：
- **流与容量：** 有限正值 $\eta_S > 0$ 通过 `UmegakiDPI`（`tripartite_ssa_from_umegaki_dpi`，`B11`）限制跨界信息转移。
- **耦合与反作用：** 根据 `dpi_qnec_forces_null_focusing`（`B12`），正 QNEC 能量-熵梯度迫使膨胀率满足吸引聚焦 $\mathrm{d}\theta / \mathrm{d}\lambda \le 0$；反之令 $\eta_S \to \infty$（`infinite_entropy_capacity_decouples_gravity`，`B13`）则取消信息瓶颈，使 $G \to 0$。
- **边界与载体：** 根据 `gauss_law_forbids_strict_spacelike_microcausality`（`B17`），总能量必定在边界上留下印记，内部扰动不可能与边界彻底退耦。
- **窗口与未明：** 弱场牛顿 $1/r^2$ 定律仅在有限径向窗口内成立，`finite_radial_window_cannot_certify_inverse_square`（`B14`）禁止把有限窗口拟合外推为永恒真理。

### 4.2 算例 B：`ecological_fishery_mussel_bed` 实测诊断输出

运行 `python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed`，检验对照 `IN1` 的生态情境：稳态捕捞将鱼群维持在 60 吨——安全高于渔船自身的 40 吨再生底线——却低于单向依赖鱼群的下游贻贝床所需的 70 吨密度门槛：

```text
=== Shared Lake Fishery & One-Way Mussel Bed (IN1 Mirror) [ecological_fishery_mussel_bed] ===
Domain: Ecological & Economic Commons | Provenance: matched_to_IN1_scenario_thresholds
Structural Status: GUARDED | Certification: NEVER_CERTIFIED_BY_STATIC_SPEC
Source Statement: Three fishing boats share one lake. Steady harvesting at 50 tons/month holds fish stock at 60 tons—safely above the boats' 40-ton renewal floor—yet below the 70-ton density needed by a downstream mussel bed that gives nothing back to the boats; harvesting 30 tons/month preserves both.
Checks:
  - [GUARDED] coupling_blindness: All declared sustaining channels appear in declared observed channels (subject to Rule 2). (Lean: Becoming.widening_heals_iff)
  - [GUARDED] self_refit_capture: External loss witness can enter rule updates (or neither self-refit condition is active). (Lean: Becoming.ClosedCapture.turned_by_loss)
  - [GUARDED] cadence_and_viability_cone: Declared reserves satisfy cadence headroom and safe-step renewal at the initial stock. Related Lean theorem; its premises (block cover, per-step drop bound, block-level kernel) are not computed by this check. (Lean: Becoming.PacedStock.slack_certifies_fine_kernel)
  - [GUARDED] concurrent_and_witness_audit: Declared safeguards cover active concurrency and split-facade threat models. (Lean: Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy)
  - [ETHICAL_BOUNDARY_OPEN] one_way_not_entails_boundary: One-way dependent(s) (downstream_mussel_bed) bear unreturned losses. Dynamics-only laws never mention evaluative concern (`not_entails`); counting them requires the explicit 生生 commitment. (Lean: Becoming.EvaluativeIndependence.Independent.cannot_entail_dep)
```

这一运行输出把尖锐边界具象化：在 60 吨稳态存量下（`40 <= 60 < 70`），渔船层面的四项动力学检查全部显示 `[GUARDED]`，而下游贻贝床因对渔船毫无反馈，已经在 70 吨存活线以下受损——从而使 `one_way_not_entails_boundary`（`cannot_entail`，`B2`）与 `NEVER_CERTIFIED_BY_STATIC_SPEC`（`B6`）在可执行代码中精确落地。

### 4.3 算例 C：实时自然中文语义编译与求值（`zh-compile` 与 `zh-judge`）

不同于仅打感情分数的标量模型或黑盒改写，用 `tools/daoli.py` 编译自然中文能够保真保留因果关系结构、显式无知与窗口限制：

1. **带显式 `OPEN_LOCUS` 的中文子句编译：** 运行
   `python3 -B tools/daoli.py zh-compile "若只观表面指标而耗竭底层，则终将失稳。" --json`
   返回核心字段如下：
   - `verdict`：`"COMPILED_OK"`
   - `clause_structure`：`"IMPLIES(VERB_ACTION(竭) -> AND(VERB_ACTION(失), PRED(稳)))"`
   - `unmapped_glyphs`：`["只"]`（`rule2`：`"unmapped_yet_zero_hits_still_unknown"`，显式标记为 `OPEN_LOCUS`）

   编译器既精准抽取了“耗竭底层蕴含失与不稳”的结构命题，又拒绝猜测或删除未映射词 `"只"`，而是将其钉在公开待考位置。

2. **窗口内情境核验与诚实未定（`UNDECIDED`）：**
   - 在 `ai_self_sealing` 情境下判定 `"此系统自锁且盲。"`（`python3 -B tools/daoli.py zh-judge --situation ai_self_sealing "此系统自锁且盲。" --json`），得到 `verdict: "HOLD_WITHIN_WINDOW"`、`reasons: ["sequential_actions_satisfied_within_window"]`、`unmapped_glyphs: []`，且总证书上限仍为 `overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"`。
   - 在 `ai_healthy` 情境下判定 `"此系统可维续。"`（`python3 -B tools/daoli.py zh-judge --situation ai_healthy "此系统可维续。" --json`），得到 `verdict: "UNDECIDED"`、`reasons: ["unmapped_yet_symbol_preserved_rule2"]`、`unmapped_glyphs: ["维"]`。

   因为 `"维"` 尚未在 `ai_healthy` 词域内锚定，运行时拒绝给出虚假的真假判断，直接返回 `UNDECIDED` 并指名缺口符号（`P4`、`B5`、`B6`）。

3. **预注册实证证伪基线（`CGG4`——[`cgg-empirical-falsification/README.md`](../../experiments/cgg-empirical-falsification/README.md)）：** 与上述清晰单句演示并行，`CGG4` 预注册真实语料压力测试（`F1`）直接证伪了自然语言无损编译假设：真实段落中 **`49/64`（`76.56%`）** 需要超出直接 IR 编译的逃逸通道，且仅凭 IR 的盲反译（`claude` + `cx`）出现 **`14/24`（`58.33%`）** 严重语义失真（保真均分仅 `2.5/5.0`）；在 `AgentDojo 320`（`F2`）上 `CGG_auto_strict`（`0.8833`）亦败于 `B5c_provenance_only`（`0.9583`）。因此 `zh-compile` / `zh-judge` 仅作为开放词域内的有界诊断工具，而非自然语言无损编码器。

## 5. 可证伪条件、各学科落地路径与非声称边界

一套学术框架是否可靠，取决于它是否清清楚楚写出自己怎样会被推翻，以及外部研究者如何在不接受任何玄学预设的前提下直接使用其成果。

### 5.1 本框架的证伪条件

- **内核-领域同构的证伪：** 构造出满足 `B7`–`B28` 前提却逃逸 `P1`–`P4` 的物理、对齐或语言反例（由于 28 个锚点均经 Lean 机检，此测试等价于检验现实系统是否真正满足前提）。
- **经验相关性的证伪（`Rule 2`）：** 在真实大语言模型自闭环监督链路（`ai_self_sealing`）、真实渔业崩塌数据或视界 QNEC 实验观测中，证明并不存在代理纤维盲区或有限容量瓶颈。
- **编译器工程效用的证伪：** 在真实规约语料上证明保留 `OPEN_LOCUS` 反而不如标量打分或封闭词表拒收更便于程序审计与可验证性。

### 5.2 面向各学术社群的具体落地路径

1. **编程语言与形式语义学（PL）：** 采用 `（Boundary/Carrier, Flow/Capacity, Coupling/Backreaction, Window/OpenLocus）` 四原语、非对称准度量 `QuasiDist`（`B21`）以及三值运行期判定 `HOLD_WITHIN_WINDOW / VIOLATED / UNDECIDED`，构建兼顾资源有界性与未完备规约的类型化 DSL。
2. **AI 安全与机制监督：** 用溯源截断（`airgap_cut_preserves_external_passthrough`，`B23`）和写回边污染监测（`B24`–`B25`）替代盲目堆砌标量奖励头（`P3`，`B4`），在训练与自评估回路部署前排查封闭墙风险。
3. **认知科学与关系世界模型：** 通过自然语言到有向因果关系图的编译接口（`zh-compile` / `zh-judge`）表征不对称反事实代价与开放无知位点，避免信息被均质对称嵌入向量压平。

### 5.3 明确的认知边界声明（`验 ⊭` 与 `独 ⊭`）

- **观测视界边界（`验 ⊭`，`B6`、`B14`、`B19`）：** 通过有限前缀监测、数值边界试验或返回 `HOLD_WITHIN_WINDOW`，永远不构成对系统永恒安全、形式完备或终极物理定律的无条件证书。
- **律义独立边界（`独 ⊭`，`B2`）：** 证明有限容量如何迫出引力吸引（`B12`）、自锁闭合（`B25`）或复调平衡（`B27`），永远不能在逻辑上推导出“我们应当保护什么”。让生命与开放未来保持敞开，是立于结构之上却独立宣告的公开立场，绝不伪装成数学定理。

## 6. 跨领域审计总账与精准复现命令

第 1 至第 5 节的每一项形式陈述均锚定于 `main` 分支以下 8 份零 `sorryAx` 的 Lean 校验回执（下列 12 位 SHA-256 前缀与声明规模均经实测核验）：

- `becoming/becoming-verification.json`（`c9fa1eadb027`，`619` 模块 / `28,622` 定理 / `40,776` 声明）——`B1`–`B6`
- `discrete-causal-spacetime/discrete-causal-spacetime-verification.json`（`0cfd45c085bc`，`296` thms / `661` decls）——`B7`–`B10`
- `gravity-attraction-bridge/gravity-attraction-bridge-verification.json`（`01d6df6ed610`，`49` thms / `22` defs / `3` types）——`B11`–`B14`
- `typeiii-qnec/typeiii-qnec-verification.json`（`7b2460ec8fb2`，`64` thms / `32` defs / `12` types）——`B15`–`B16`
- `wall2-qg-nogo/wall2-qg-nogo-verification.json`（`60b86a9d1dc6`，`27` thms / `12` defs / `9` types）——`B17`–`B19`
- `daoli-grammar/daoli-grammar-verification.json`（`21f0a6ddf0fd`，`481` 定理 / `1,144` 声明）——`B20`–`B22`
- `alignment-frontiers/alignment-frontiers-verification.json`（`30bcffbc544d`，`81` decls）——`B23`–`B25`
- `harmony-aesthetics/harmony-aesthetics-verification.json`（`201f5ac182e2`，`334` decls）——`B26`–`B28`

### 复现命令

```bash
# 校验全部 28 个引用锚点 (B1-B28)、SHA-256 摘要、行号及中英文标题结构一致性
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error papers/finite-capacity-information-flow-and-relational-language/verify_citations.py --strict-lines

# 复现关系诊断引擎与自然中文语义编译器实测输出
python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed
python3 -B tools/daoli.py zh-compile "若只观表面指标而耗竭底层，则终将失稳。" --json
python3 -B tools/daoli.py zh-judge --situation ai_self_sealing "此系统自锁且盲。" --json
python3 -B tools/daoli.py zh-judge --situation ai_healthy "此系统可维续。" --json
```

## 7. 与姊妹篇论文 A 的协同关系

姊妹篇论文 A（[*作为介观信息窗口的涌现时空*](../emergent-spacetime-and-gravity-window/paper-zh.md)）聚焦 `DiscreteCausalSpacetime`、`CFP10B`、`LorentzianSpacetimeGravity`、`CFP11C` 与 `CFP14` 的完整物理推演（`68` 条形式定理锚点 `A1`–`A68`，覆盖 5 个数值边界实验室共 `41/41` 项通过检验），展示因果序、共形度规等价、量子聚焦、CLPW 时钟正则化、非线性零锥与 Wall-2 禁行定理如何拼接为同一介观信息窗口。本文（论文 B）则提炼出该物理窗口背后的零公理骨架（`B1`–`B6`），并证明其在 `DaoliGrammar`（`B20`–`B22`）、`AlignmentFrontiers`（`B23`–`B25`）与 `HarmonyAesthetics`（`B26`–`B28`）中的同构重用，将引力涌现的结构规律转化为面向语言与信息流表达的可执行理论工程。

## 参考文献与完整引用锚点表（`B1`–`B28`）

| ID | Package / Domain | Axiom Tier | Lean Theorem (`#L`) | Cross-Domain Structural Claim |
|---|---|---|---|---|
| `B1` | `becoming` | `[]` (`0` ax) | [`agree_refutes_closed_cert`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L133) | P1: Closed quotient certificates collapse when distinct worlds share one fiber (0 axioms) |
| `B2` | `becoming` | `[]` (`0` ax) | [`cannot_entail`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L392) | Boundary 2: Parameter-independent dynamics never entail an evaluative target (0 axioms) |
| `B3` | `becoming` | `[]` (`0` ax) | [`cyclic_pair_dissipative_invariant`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean#L495) | P2: Cyclic coupled dissipative steps preserve joint sublevel viability (0 axioms) |
| `B4` | `becoming` | `[]` (`0` ax) | [`total_refutes_crossed_relations`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean#L385) | P3: Crossed survival contexts refute any uniform total scalar order (0 axioms) |
| `B5` | `becoming` | `[]` (`0` ax) | [`gap_unsaid`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean#L44) | P4: Every total self-referential readout leaves an unsaid diagonal gap (0 axioms) |
| `B6` | `becoming` | `[]` (`0` ax) | [`sound_prefix_monitor_passes_bad`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FinitePrefixFirewall.lean#L63) | Boundary 1: Passing finite observation prefixes never certify eternal safety (0 axioms) |
| `B7` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`order_alone_misses_conformal_volume`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L621) | Physics P1: Causal order alone collapses conformal-volume fibers (0 axioms) |
| `B8` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`weak_equivalence_principle_from_carrier_blindness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L726) | Physics P1/P2: Carrier-blindness induces universal free-fall equivalence (0 axioms) |
| `B9` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`local_flatness_vs_global_tidal_deviation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L1007) | Physics P1/P3: Single-worldline flatness blinds curvature; paired geodesics reveal tidal deviation (0 axioms) |
| `B10` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`spacelike_cannot_influence`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L1089) | Physics P3: Spacelike separation enforces no causal path and local update commutation (0 axioms) |
| `B11` | `CFP10B` | `Std 3` | [`tripartite_ssa_from_umegaki_dpi`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L140) | Physics P2: Quantum data processing (UmegakiDPI) entails tripartite strong subadditivity |
| `B12` | `CFP10B` | `Std 3` | [`dpi_qnec_forces_null_focusing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L471) | Physics P2: Finite positive boundary capacity eta_S > 0 + QNEC force attractive focusing |
| `B13` | `CFP10B` | `Std 3` | [`infinite_entropy_capacity_decouples_gravity`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L514) | Physics P2 sharpness: Infinite boundary capacity eta_S -> infinity drives G -> 0 (gravity vanishes) |
| `B14` | `CFP10B` | `Std 3` | [`finite_radial_window_cannot_certify_inverse_square`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge.lean#L237) | Physics Boundary 1: Finite-window 1/r^2 agreement never certifies eternal force law |
| `B15` | `CFP11C` | `Std 3` | [`araki_qnec_finite_while_vn_diverges`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L186) | Physics P4: Araki relative-entropy QNEC stays finite while slice vN entropy diverges |
| `B16` | `CFP11C` | `Std 3` | [`clpw_crossed_product_qnec_to_qfc`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L258) | Physics P4: Internal observer clock (CLPW) restores finite generalized entropy QFC |
| `B17` | `CFP14` | `Std 3` | [`gauss_law_forbids_strict_spacelike_microcausality`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/GravitationalDressingMicrocausalityNoGo.lean#L48) | Physics P2: Gravitational Gauss backreaction forbids strict background/interior isolation |
| `B18` | `CFP14` | `[]` (`0` ax) | [`crossed_branch_geometries_refute_scalar_area_order`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/AreaExpansionUncertaintyNoGo.lean#L219) | Physics P3: Superposed causal orders invoke total_refutes_crossed_relations (0 axioms) |
| `B19` | `CFP14` | `Std 3` | [`wall2_nogo_cannot_refute_nonperturbative_qg_law`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo.lean#L172) | Physics Boundary: Invalidating flat idealizations never refutes replacement non-perturbative laws |
| `B20` | `DaoliGrammar` | `[]` (`0` ax) | [`valueBase_is_kernel_orderedScale`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean#L53) | Language/Grammar P2: `rfl` 定义性类型别名统一（`⟨rfl, rfl⟩`），将 `ValueBase` 对齐至 `OrderedScale`（0 公理） |
| `B21` | `DaoliGrammar` | `[]` (`0` ax) | [`quasiMetric_is_kernel_quasiDist`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean#L60) | Language/Grammar P2: `rfl` 定义性类型别名统一（`⟨rfl, rfl⟩`），将 `VQuasiDist`/`QuasiMetricFiber` 对齐至 `QuasiDist`（0 公理） |
| `B22` | `DaoliGrammar` | `[]` (`0` ax) | [`unified_substrate_synthesis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean#L68) | Language/Grammar: 零公理统一关系底盘合成，承载非平凡可操作见证（`gf2Field`、`pairCode_inj`、防火墙分离见证） |
| `B23` | `AlignmentFrontiers` | `[]` (`0` ax) | [`airgap_cut_preserves_external_passthrough`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/WriteGraphAndCausalCommit.lean#L110) | Oversight P1/P2: Air-gap provenance cut preserves external signal passthrough (0 axioms) |
| `B24` | `AlignmentFrontiers` | `[]` (`0` ax) | [`unprotected_backedge_taints_judge`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/WriteGraphAndCausalCommit.lean#L84) | Oversight P1/P2: Unprotected write-backedge taints the evaluator (0 axioms) |
| `B25` | `AlignmentFrontiers` | `[]` (`0` ax) | [`no_cut_implies_self_refit_closure_wall`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/WriteGraphAndCausalCommit.lean#L125) | Oversight P1/P2: Absent provenance cut, self-refit locks closure wall (0 axioms) |
| `B26` | `HarmonyAesthetics` | `Std 3` | [`equal_temperament_attains_minimax`](../../experiments/integrated-correction/general-framework/generative-basis/lean/harmony-aesthetics/HarmonyAesthetics/HarmonyPhaseTransitions.lean#L67) | Aesthetics/Polyphony P3: Non-scalar comma frustration resolves via minimax balance |
| `B27` | `HarmonyAesthetics` | `Std 3` | [`polyphonic_dissipative_small_gain_viability`](../../experiments/integrated-correction/general-framework/generative-basis/lean/harmony-aesthetics/HarmonyAesthetics/HarmonyPhaseTransitions.lean#L121) | Aesthetics/Polyphony P2: Small-gain dissipative loop sustains polyphonic coexistence |
| `B28` | `HarmonyAesthetics` | `Std 3` | [`harmony_aesthetics_l2_master_theorem`](../../experiments/integrated-correction/general-framework/generative-basis/lean/harmony-aesthetics/HarmonyAesthetics/EntrainmentAndCraftPhase.lean#L129) | Aesthetics/Polyphony: L2 unified harmony-aesthetics viability synthesis |
