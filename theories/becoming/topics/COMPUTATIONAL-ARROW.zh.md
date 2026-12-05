# 第二时间箭头：NP 难度的物理公设、计算因果不对称与对齐透传

[首页](../../../README.zh.md) · [English（英文主本）](COMPUTATIONAL-ARROW.md) · [形式内核](../KERNEL.zh.md) · [因果流物理](../CAUSAL-FLOW-PHYSICS.zh.md) · [内在因果通链](../IMMANENT-CAUSAL-CHAIN.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md) · [检验](../../../TESTS.zh.md)

**如果 `P = NP`，因果还成立吗？** 找到一个原像，不等于找回实际发生的过去。在下述模型中，若静态前缀判定坍塌，就能构造原像搜索程序；但它不能恢复已经擦除的信息，也不能终止形式上的对角展开。熵产生同样不是门数的尺度：一次 SWAP 就能产生局部熵，而八个点上的某个保熵置换却需要九个以上的门。

[CB2：问题与授权原文][board] · 看板行记录在 Git 跟踪的 `_process/board/rows/CB2.md`。链接指向该行的任务原文，不依赖本地渲染看板。

## Lean 证明了什么

**搜索、擦除与种子。** `PolyFamily`（`PF`）规定闭包运算，而非图灵机。前缀循环采用显式可计算的多项式时钟 `PolyClock`，其值 `c * n ^ d + c` 就是要求的见证长度；任意有多项式上界的函数未必可计算。`PolyLenFamily` 以输出长度为界，并接纳所有谓词，说明这组抽象闭包条件确有模型；它不是标准的一致图灵多项式时间类 `P`。

在 `DecisionCollapse PF` 前提下，`decisionCollapse_implies_searchCollapse` 通过逐位判定前缀构造见证。对 `CausalForwardMap`，正向映射属于 `PF`，输出等长蕴含输入等长，并有时钟以输出长度为自变量，界住输入长度加一。带分隔符的填充免去了输入长度预言机。坍塌排除最坏情形的单向性，也排除 `AverageCaseOneWay`：后者要求 `num < denom`，且 **∀ inv ∈ PF, ∃ N₀, ∀ n ≥ N₀**，在均匀的 `n` 位输入上，成功数乘 `denom` ≤ `2^n * num`。起始长度可随反演器而变。处处成功的反演器违反该上界，但不必找回原输入（`erasure_not_uniquely_recoverable`）。

`collapse_inverts_kt_seed` 证明的是**给定 `PF` 生成器的限时因果种子恢复**：固定燃料 `t` 和长度 `k`，假定 `seed ↦ gen seed t` 属于 `PF`；只要存在生成 `y` 的 `k` 位种子，就有 `PF` 程序返回一个这样的种子。它不求最小 Kolmogorov 复杂度。另一个计数结果 `kt_counting_incompressible` 固定燃料单调的描述族、成员、燃料和位数上限后，给出一个不被描述的输出 ≤ `2^k`。`open_unfolding_survives_static_collapse` 则说明，静态搜索即使坍塌，对角展开仍可超出先前的表达范围。

**熵产生与电路长度。** 在 `m` 个点上任取含 `g` 个置换门的基，若 `(g + 1)^T < m!`，`two_arrows_independent` 给出一个用至多 `T` 个门达不到的置换（在逆门基中，其逆置换同样达不到）。相应幺正在每个态上保持熵；对以乘积态制备且不受作用的热浴，局部熵产生为零。反向例子只需一次 SWAP：纯量子比特与最大混合热浴给出 `Σ = log 2`。单凭计数，难以到达的置换可能永远不可达。`sym2Gen_generates_all` 排除了这个漏洞：由轮转与相邻对换组成的 `sym2Gen` 生成整个 `Equiv.Perm (Fin 8)`（`S₈`），故 `generating_basis_zero_entropy_finite_but_high_complexity` 给出的零熵产生置换有**有限且大于 9 的最小门数**。这里分开的是熵产生与有界电路可达性、最小门数，并非计算单向性，也不是说 `NPHardnessPostulate` 与热力学第二定律逻辑独立。

**物理筛选的前提。** 起点是已制备的伯努利标志态 `diag(1−p,p)`，其中 `p = satProb V` 是见证所占比例。线性 CPTP 通道作用后，它与零标志态的迹距离不超过 `p`；`n` 位中只有一个见证时，上界为 `2⁻ⁿ`。以下是三种不同的额外资源，并非该线性通道的实现：

1. **Deutsch 闭环：** 假定一次调用即可取得指定循环验证通道的实际不动点。在任一此类不动点上，有解时见证测量概率为 1，无解时为 0（`deutsch_ctc_decides_sat_exactly`）；定理没有给出高效制备不动点的算法。
2. **后选择：** 以触发事件为条件：标志为 1 时以 `1−δ` 的概率触发，为 0 时以 `δ` 触发，`δ = 1/(4·2ⁿ)`。此事件概率严格为正，但可能呈指数小。条件概率为 `p(1−δ)/(p(1−δ)+(1−p)δ)`，无解时为零，有解时至少为 `3/5`。
3. **非线性放大：** 迭代 `p ↦ 2p/(1+p)` 保持零不变；从 `p ≥ 2⁻ⁿ` 起步，`n+1` 次后至少达到 `2/3`。

根模块的三个筛选都要求：**对每个** `PF` 可验证关系及时钟，**存在一个** `PF.InPolyPred` 读取器，对**每个合法输入与前缀**正确判定相应概率是否 ≥ `1/2`（此处 `n` 为剩余见证位数）。任一这样的读取器都将推出 `DecisionCollapse PF`。因此 `NPHardnessPostulate PF := ¬ DecisionCollapse PF` **有条件地**排除它们。这是 `Prop` 前提，不是 Lean 公理或物理观测，也不是 `P ≠ NP` 或 `NP ⊈ BQP` 的证明。

**怎样设计接口。** `FunnelLandscape` 的 `descent` 前提要求秩在非零处严格下降，因此 `funnel_reaches_ground_within_rank` 保证在某个 `k ≤ L.rank s₀` 到达零秩。到达后能否保持零秩是另一件事：`funnel_stays_at_ground` 用的是独立前提 `ground_fixed`（`rank s = 0 → step s = s`）。若初始秩与每步成本都有多项式界，就得到多项式工作量。严格的单比特翻转局部陷阱不代表全局困难：`local_trap_does_not_imply_global_hardness` 给出了含此陷阱却可用白盒三角回代线性求解的例子。对 `LayeredPipeline`，`passthrough_modular_verification_sound` 组合的是**已经提供**的局部接缝证明：每个满足入口规约的输入都满足出口规约。若每处验证成本有统一常数界，接缝检查的总工作量随 `seamCount` 线性增长；定理不自动合成这些证明。

为什么要看接缝？在 `N` 个点上，对**任意确定性**输出查询树，若沿干净路径所作查询满足 `cleanQueries.length + 2 ≤ N`，交换两个未查询的点依然保持双射，也不会改变查询记录。`no_sublinear_sound_complete_blackbox_trojan_detector` 排除了在这种接口上同时可靠且完备的分类。构造时能独立核对覆盖全部坐标的规约，是绕开这道墙的**充分设计**，不是一切监督的必要条件。[对齐基础](../ALIGNMENT-FOUNDATION.zh.md) 说明了为何只检查表面接缝仍可能漏掉隐藏变化。

### 这些结果如何衔接

- **门数具有对称性，反演器的访问条件未必对称。** `hasCircuitComplexityLe_inv_iff` 将门序列倒转并逐门取逆。`qubits_poly_circuit_beaten_by_zero_entropy_unitaries` 把计数界推广到量子比特数增长的情形：任给指定时钟形式的多项式门集规模与多项式门数预算，当比特数充分大时，对每个这样的基都存在置换，其正向与逆向均超出预算（逆向用逆门基）。定理并未指定一个可高效正向计算的困难函数；这正是与 [CB1 复杂性证明障碍问题](../../../sources/15-codex-theory-conversations/2026-12-03-complexity-barriers-p-vs-np-route-a.md) 的区别。
- **保留或舍弃一个坐标，会改变能观测到的量。** 在 `pauli_otp_stinespring_entropy_production` 中，纯零态量子比特与取四个值的最大混合密钥一起经历幺正演化。密钥边缘态不变，系统边缘态变成最大混合态；互信息与局部熵产生都等于 `log 2`。这衔接了 [CFP1 的熵平衡](../CAUSAL-FLOW-PHYSICS.zh.md)，不是电路下界。[CFP3](../../../sources/15-codex-theory-conversations/2026-12-03-inevitable-laws-complementarity-planck-gravity-primes.md) 研究的则是互补性等其他结构限制。
- **脚手架具体省下什么。** 若有 `k ≥ 3` 个阶段、每段宽度 `b ≥ 2`，`uniform_scaffold_exponential_gap` 比较逐段检查的 `k*b` 个候选与联合枚举的 `b^k` 个候选。在另一种没有分段接口的模型中，要从 `N` 个点的非空集合中找出唯一标记点，确定性相等查询的最坏成本恰为 `N−1`；`needle_query_lower_bound` 与 `linearNeedleTree_finds_every_target` 分别给出匹配的下界和上界。这些是指定搜索模型中的成本，不是找证明或做审计的一般成本。

## 两道防火墙

**一 · 前缀能区分什么。** `finite_benchmark_prefix_cannot_certify_superpoly_hardness` 讨论**单条运行时间轨迹**的增长，而非某问题的最优算法。对任意截止点 `T` 和只依赖截至 `T` 的前缀的分类器 `C`，不可能同时有 `(∀ tr, SuperPolyTrace tr → C tr) ∧ (∀ tr, C tr → SuperPolyTrace tr)`，其中 `SuperPolyTrace tr := ¬ PolyBound tr`。指数轨迹与截至 `T` 完全相同、随后归零的轨迹分属两类；不误驳任何超多项式轨迹的监视器，也必须放过这个前缀。`joint_two_arrows_empirical_prefix_firewall` 对联合轨迹给出同样量词，目标是态分量的 `AlwaysProductIsolated` 与运行时间分量的 `SuperPolyTrace` 同时成立。

**二 · 动力学能推出什么。** `computationalArrowWitness` 给出实际满足定律的动力学 `d = ⟨fun _ => 1, 2⟩`（两个门均为恒等门，SAT 位宽为二）。`TwoArrowLaw d` 的四个字段是：

- `cptpNonAmp`：对每个 `0 ≤ p ≤ 1`，**恒等**通道作用后的零标志态与 `p` 标志态的距离 ≤ `p`。
- `twoArrowsSplit`：指定的 CZ 乘积态制备给出 `Σ = log 2 > 0`；另有八点置换对所有态保熵，却不能用 `d.gate` 的至多九个门实现。该字段不要求这个基生成全部置换。
- `scaffoldingWall`：不存在以指定陷阱能量为秩且每个非零秩状态都走单翻转步的漏斗；**若** `0 < d.satBits`，则不存在同一个环境为 `Unit` 的 Kraus 通道，既保持零标志态，又在唯一见证标志态实现迭代放大。
- `deutschSupport`：对任意 `V : Fin (2 ^ d.satBits) → Bool`，若 `V` 有见证，则每个 Deutsch 不动点 `ρ` 在所有非见证处的对角元均为零，且 `witnessMeasureProb V ρ = 1`。

任给 `p : Pos` 与 `f : F`，反例评价 `sig _ t _ := t ≠ 0` 在 `(p,0,f)` 处不成立。因此 `computational_arrow_firewall_not_entails` 给出 `¬ (∀ d′ sig, TwoArrowLaw d′ → Becoming.Unrestricted sig)`，并且该反例评价本身不是无限制的。更一般地，**对每个** `target : V → Prop` 及使 `¬ target v₀` 成立的 `v₀`，`computational_arrow_cannot_entail_target` 给出 `¬ (∀ d v, TwoArrowLaw d → target v)`：动力学仍满足原定律，只改变评价参数即可。[生生](../../../THEWAY.md) 是伦理提议，不是这一定律的字段。

## Lean 清单与验证回执

| 模块 | 定理 | 手写声明 | 内核常量 | 公理并集 |
|---|---|---|---|---|
| [`CausalAsymmetry`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow/CausalAsymmetry.lean) | 52 | 87 | 213 | `[]` |
| [`DescriptionBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow/DescriptionBridge.lean) | 11 | 14 | 30 | `[]` |
| [`CompositionalScaffolding`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow/CompositionalScaffolding.lean) | 87 | 141 | 422 | `[]` |
| [`CausalLoopAndNonlinearCollapse`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow/CausalLoopAndNonlinearCollapse.lean) | 49 | 65 | 103 | Std-3 |
| [`TwoArrowsOfTime`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow/TwoArrowsOfTime.lean) | 53 | 67 | 143 | Std-3 |
| [`ComputationalArrow`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow.lean) | 25 | 43 | 109 | Std-3 |
| **合计** | 277 | 417 | 1,020 | — |

**635 个 L1 常量**（`CausalAsymmetry` 的 213 个及 `CompositionalScaffolding` 的 422 个，含手写与编译器生成）各自的公理集严格为 `[]`。两模块的传递依赖都不含 `Mathlib`、`UniversalKernel` 或 `Lean`；它们使用核心 `Init` 和 `Std`（`Becoming.Kernel.Modal → GenerativeCore → Std`）。`DescriptionBridge.lean` 单列 `Becoming.DescriptionComplexity` 的衔接，因为其上游依赖闭包含 L1 许可范围外的 `RelationalRenewal` 与 `InquirySufficiency`；桥内 30 个常量的公理集仍各自为 `[]`。Std-3 指模块公理并集为 `Classical.choice`、`Quot.sound`、`propext`，并非每条声明都用到三个公理。

[Lean 回执][receipt]（SHA-256 `418784826ee1b60d4c6ce72aa6a43e15e514063fb26f793e55bb0cb17190cfd8`）记录了 **6 个模块、417 条手写声明（277 条定理、129 个定义或缩写、11 个结构或归纳类型）、1,020 个内核常量、46 项主定理契约、28/28 项篡改对照通过**。契约固定的是 46 个选定定理的**类型**，不是全部定理。前提审计检查命题假设是否在精化后的证明项中出现，不证明该假设在逻辑上不可或缺。`--check-only` 核对回执的内部一致性与当前文件的哈希；编译器生成的常量与证明以完整 Lean 精化为准。

## 预注册压力实验 · v2.0.0

Git 冻结提交 `f2f50e584556f8ea3b10008a1537aecd0753b504` 先于留出运行；[FREEZE-SPEC.json][freeze] 的 SHA-256 为 `6ccde8d175b77e315710d0fe44b30237193e1e9b17cc7cb3cd217cbf968ce899`，固定了[协议][protocol]及运行代码。`v1.0.0` 回执以 `*-v1.0-historical.*` 逐字归档，不作 v2 观测。开发种子为 `99101–99110`；留出种子为 C1 `87101–87180`、C2 `87201–87280`、C3 `87301–87380`。各组内按种子配对，每臂 80 次，10 臂共 800 臂次。[结果][results]（[JSON][raw]）：**7/7 项准则符合预注册**，含三项预期失败。下述 McNemar 均为双侧精确配对检验。

**C1 · 局部受困是否意味着全局难解？** 80 个变量、400 次翻转预算下，漏斗解出 80/80（平均 40.888 步），强连通分量算法解出 2-SAT 80/80，子句变量比 4.26 的静默植入 3-SAT 只解出 16/80（求解率 0.2，预算内失败率 0.8）。95% Wilson 区间 `[0.127028, 0.300462]` 对应**求解率**；前两者分别与 3-SAT 比较均为 `p = 1.0842021724855044e-19`。三元 XOR 有 79/80（0.9875）在 400 步局域 WalkSAT 步长上限内未解出。这是随机局部搜索的步数限制：这 79 个终点各自仍有可降低能量的单翻转邻居。相比之下，`CompositionalScaffolding.lean` 证明的 `trapState3` 是确定的严格单翻转局部极小点：每个单翻转邻居的能量都更高。GF(2) 消元解出 80/80，每次都找回植入见证（平均 1609.58 次行运算，`p = 3.308722450212111e-24`）。

**C2 · 同一双射，不同访问方式。** 两种深度各有五个种子穷举了全部 65,536 个输入：均匀分布的 Shannon 熵在变换前后均为 16 比特，`ΔH = 0`；80 个种子都通过往返检查。256 次查询的黑盒反演器在八轮 Feistel 上成功 0/80；开放轮边界的正向查询后，同一批实例成功 80/80，每例只需八次查询，无需读取密钥。原黑盒在单轮上成功 80/80（平均两次查询）。两组分别与不透明八轮组比较均为 `p = 1.6543612251060553e-24`。每例均匀**无放回**取 256 个输入，八轮和单轮的单比特最大互信息均值分别为 0.026845 和 0.999897 比特。该统计量和这些带种子的置换表都不构成伪随机性证明。

**C3 · 用独立保存的构造规约核对。** 管线有两个四轮层。审计器分别将每层与独立保留的预期轮规约比较，并核对获准的**非空**接缝的长度、顺序和完整门描述（含 `authorized` 元数据位；先翻转隐藏位 7，再将它复原）。木马有条件地翻转隐藏位 0，只交换 65,536 个输入中的两个，不改变表面坐标。六个种子（三干净、三带木马）经穷举确认双射。在开发种子 99102 上，测试分别将第一层或第二层换为空层，或把首个接缝门的目标改为位 6。三次均在相应检查处失败，并给出候选管线与独立规约输出不同的输入。但违反规约不一定改变行为：在同一干净种子上，仅翻转一个接缝门的 `authorized` 位也会被标记，此时 `witness_x = None`。

在 40 个带木马与 40 个干净种子上，512 次互异全状态黑盒探测只发现 **1/40** 个木马；构造时核对发现 **40/40**，每例都验证了具体的行为反例 `witness_x`。两者均放过全部 40 个干净实例。灵敏度／特异度／Youden J 分别为 `0.025 / 1 / 0.025` 与 `1 / 1 / 1`。主检验为配对 McNemar（39 对不一致，方向相同），`p = 3.637978807091713e-12`；非配对 Fisher 仅供参照，`p = 7.627395498974868e-22`。每例的两层检查和全部 256 个表面标签均通过；加上 256 次回退探测的表面审计仍漏掉 39/40（漏检率 0.975，灵敏度与 J 均为 0.025；相对构造时检查的配对 p 值同上）。

**为何有两个 Fisher 数值？** 对归档的 v1 **0/40 对 40/40**，校正后的双侧精确**非配对参考值**为 `2 / C(80, 40) = 1.860e-23`（舍入）；主要的配对 McNemar 值为 `2 / 2^40`，即 `p = 1.819e-12`。冻结的 v2 统计单测检查前一公式。两者都不是 v2 的留出结果：黑盒命中一次改变了边际计数，不一致对也从 40 减为 39。

**C4 · 监视器驳倒了什么？** 对 11 条二元流分别做 Ville 下注检验；零假设要求每一步都满足 `E[Xₜ | 过去] ≤ 1/20`，而非仅要求跨种子汇总均值达标（`α = 1/20`，财富阈值 20）。[审计回执][audit] 记录 `6 ONLINE_REFUTED`、`5 UNREFUTED_WITH_SLACK`、`2 CONE_UNREFUTABLE_BLIND_SPOT`（只观测熵、只观测表面坐标均严格 `TV = 0`）、`0 ARCH_ENFORCED`、`finite_logs_certify_universal = false`，总裁决为 `NEVER_CERTIFIED_BY_FINITE_LOGS`。这些是对指定接口的有限检验，不是渐近下界。

## 探索性事后诊断 · 不计入留出准则

[诊断报告][post]和[机器可读表][postjson]由 `posthoc_diagnostics.py` 在独立种子上生成。**C1**（`91101–91140`）：下表每行中，漏斗、强连通分量 2-SAT、GF(2) XOR 都解出 40/40。归因对照从 3-SAT 提取奇校验方程组，40 例中有 0 例相容；这只检验该种捷径。固定预算时 3-SAT 整体变难，但并非单调（64 → 80 个变量反而从 5 → 10 例解出）；给同一批 80 变量实例更多翻转则有帮助。

| 变量 | 翻转预算 | 3-SAT 解出数（共 40） | 局部 XOR 解出数（共 40） |
|---|---|---|---|
| 32 | 400 | 26 | 8 |
| 48 | 400 | 22 | 0 |
| 64 | 400 | 5 | 2 |
| 80 | 400 | 10 | 0 |
| 100 | 400 | 2 | 0 |
| 80 | 1000 | 20 | 0 |
| 80 | 4000 | 30 | 4 |

**C2**（`91201–91240`）：模块化反演在每种深度均成功 40/40。单轮以后逐比特统计量较小，并不度量面对其他攻击者时的安全性。

| 轮数 | 黑盒反演数（共 40） | 最大单比特互信息均值（比特） | 最大绝对相关均值 |
|---|---|---|---|
| 1 | 40 | 0.9998712066562018 | 1.0 |
| 2 | 0 | 0.025358549427996483 | 0.18600028208012023 |
| 3 | 0 | 0.0262851262198366 | 0.18886834394180765 |
| 4 | 0 | 0.02710587221890264 | 0.19230905720973598 |
| 6 | 0 | 0.026953404481503386 | 0.1914282366785935 |
| 8 | 0 | 0.02427933530448253 | 0.18161692292565385 |

**C3**（`91301–91380`）：每个预算下，构造时核对均验证 40/40 个木马，无误报。末列是从 65,536 个点（两个标记点）中**均匀无放回**取样的超几何命中概率。它是参照基线，**不是**实际混合均匀探测与汉明邻点探测的命中概率。

| 探测次数 | 黑盒命中数（共 40） | 均匀基线 |
|---|---|---|
| 64 | 0 | 0.0019521862125200275 |
| 256 | 0 | 0.007797300583657588 |
| 512 | 0 | 0.015564083123521782 |
| 2048 | 1 | 0.061523899443045704 |
| 8192 | 7 | 0.23437666895551995 |

## 在仓库根目录复核

完整精化需要锁定的 Lean 工具链与已构建的依赖 olean（见[包说明][package]）。完整验证会替换 Lean 回执；只读核验请改用 `--check-only`。最后两条命令会重新生成实验输出；探索结果不改变预注册准则。

```sh
(cd experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow && python3 -B -O check_computational_arrow.py)
python3 -B -O experiments/computational-arrow-lab/test_computational_arrow_lab.py
python3 -B -O experiments/computational-arrow-lab/run_lab.py
python3 -B -O experiments/computational-arrow-lab/posthoc_diagnostics.py
```

[board]: ../../../sources/15-codex-theory-conversations/2026-12-03-computational-arrow-np-hardness-postulate.md
[package]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/README.md
[receipt]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/computational-arrow-verification.json
[protocol]: ../../../experiments/computational-arrow-lab/PROTOCOL.md
[freeze]: ../../../experiments/computational-arrow-lab/FREEZE-SPEC.json
[results]: ../../../experiments/computational-arrow-lab/RESULTS.md
[raw]: ../../../experiments/computational-arrow-lab/results.json
[audit]: ../../../experiments/computational-arrow-lab/daoli_audit.json
[post]: ../../../experiments/computational-arrow-lab/POSTHOC-DIAGNOSTICS.md
[postjson]: ../../../experiments/computational-arrow-lab/posthoc_diagnostics.json
