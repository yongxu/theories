# 可逆的整体，如何生出局部的时间箭头、经典界面与对称性破缺？

[首页](../../../README.zh.md) · [English（英文主本）](CAUSAL-FLOW-PHYSICS.md) · [形式内核](../KERNEL.zh.md) · [总图](CANONICAL-MAP.zh.md) · [内在因果通链](IMMANENT-CAUSAL-CHAIN.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md) · [检验](../../../TESTS.md)

## 1. 一眼看全图：从因果流内部看物理规律涌现

**不站到自然之外，怎样看见熵、对称性破缺、经典性以及基本物理规律，从同一条相互关联的因果流中产生？** 这是对 [Ren 在 2026 年 12 月 3 日所问问题](../../../sources/15-codex-theory-conversations/2026-12-03-causal-flow-physics-and-full-system-synergy.md)的理解。[CFP1](../../../_process/BECOMING-WORKBOARD.md) 给出三种具体回答。保留联合态，幺正演化不改变整体熵；只读系统，原本能在局部读出的差别，可以只留在**系统与环境的关联**里。再看自旋：正负两群的磁化强度可以相互抵消，使均值严格为零，哪怕零附近几乎没有概率质量。

```mermaid
flowchart TD
    U["整体可逆演化 (S ⊗ E, U)：熵与 traceDist 不变"]
    A["桥一 · 内部观察（46 条定理）：乘积制备且 SupportLe ρ'_E ω（满秩浴如吉布斯态自动满足）给出 Σ ≥ 0；贝尔或 SWAP 反例给出 −log 2"]
    B["桥二 · 指针记录（20 条）：CZ 配 I/2 给出 pinch 及 Σ = I = log 2；有偏浴给出 c₀₁ = 1/2"]
    C["桥三 · 集体自旋（38 条）：有限零场均值为零；超过 βJ = 1 后赤道受抑，正外场择出一侧"]
    P["已有物理支柱：连续性流、因果过去、开放系统的外部补给"]
    F["两道防火墙（9 条）：前缀相同不定终局；动力学不决定谁的未来算数"]
    R["向认知与监督交接：扩大界面、主动探测，或使交接可撤销"]
    U --> A
    A -->|同一局部通道，取受控幺正| B
    B -.->|换模型与观测量：自旋磁化| C
    C -.->|并读| P
    A --> F
    C --> F
    C -.->|怎样重新区分两种情形，或打破锁定？| R
    R -.-> F
```

两座量子桥之间的实线是同一次实验：受控 Z 门（`CZ`）既给出完全退相干，也给出严格为正的熵产生。虚线处换了模型。根模块给出同时满足两类模型条件的 `PhysicsLaw` 实例，**没有**从双量子比特门推出自旋哈密顿量。贯穿三桥的是一个可逐项回答的问题：选定观测界面和取极限的次序以后，哪些差别还看得见？

## 2. 三座桥与两道防火墙

### 桥一 · 熵去了哪里？

这里的内部观察者是子系统，不是额外加入的测量者。制备 $\rho_S\otimes\omega_E$，经 $U$ 演化，只保留 $S$，就得到 $\Phi_{U,\omega}(\rho)=\operatorname{Tr}_E[U(\rho\otimes\omega)U^\dagger]$。同一步，在整体上可逆，在局部则是一个量子通道。用撇号表示末态。还须满足 `SupportLe ρ'_E ω`：浴末态的支撑包含于初始浴态的支撑；满秩浴（`IsPosDef ω.mat`，如吉布斯态）自动满足此前提。此时 Reeb–Wolf / ELV 的精确熵收支为

$$\Sigma=\Delta S_S+\underbrace{\operatorname{Re}\operatorname{Tr}[(\rho'_E-\omega_E)(-\log\omega_E)]}_{\text{热浴熵流}}=D(\rho'_{SE}\Vert\rho'_S\otimes\omega_E)=I(S':E')+D(\rho'_E\Vert\omega_E)\ge0.$$

热浴熵流**不是**热浴冯诺依曼熵的简单前后差；其参照是**初始热浴态**。若为吉布斯热浴，该项等于 $\beta\Delta Q_E$，其中正热量指浴吸收的能量。有符号界为 $\beta\Delta Q_E\ge-\Delta S_S$。系统熵严格下降时，若 $\beta>0$，浴必吸热（$\Delta Q_E>0$）；若 $\beta<0$，热量反号；若 $\beta=0$，系统熵不可能严格下降。`past_hypothesis_necessary_bell_countermodel` 的贝尔反例解释了为什么必须说明如何制备：初始两个边缘态都是 $I/2$，联合态却是纯态。将它解纠缠至 $|00\rangle$，相对于原浴态的熵流为零，系统熵却下降 $\log 2$。原先藏在关联里的差别不只可以积累，也可以被消耗。

`singular_bath_support_necessary_swap_countermodel` 保留乘积制备：SWAP 交换 $I/2$ 和纯态浴 $|0\rangle\langle0|$，系统变纯，浴末态却占据初始浴态的核。全定义的 `matLog` 在特征值 0 和 1 上均为零，故浴熵流为零，$\Sigma=-\log 2$。这次失去的是支撑包含，而不是乘积制备。

### 桥二 · 何时可以把局部状态真正当作经典概率？

固定指针基，取 $U=\sum_i |i\rangle\langle i|\otimes V_i$，即每个指针值选定一个作用于浴的幺正变换。对环境取偏迹后，矩阵元 $X_{ij}$ 变为 $c_{ij}X_{ij}$，其中 $c_{ij}=\operatorname{Tr}(V_j^\dagger V_i\omega_E)$，且 $c_{ii}=1$。若异指标间重叠为零，剩下的恰是对角概率分布。`ClassicalL2` 的等距对应成立在**输出**上；这不是把全部量子输入等距嵌入经典空间，也不是从中选出唯一一次测量结果。

让 `CZ` 作用于 $|+\rangle\langle+|\otimes I/2$，末态的两个边缘态均为 $I/2$。浴的边缘态没有移动，仍有 $\Sigma=I(S':E')=\log 2>0$。局部相干项消失、熵产生为正，是**同一算例**的两个结论。此处“记录正交”指加权重叠为零，并不表示单凭末态的浴边缘分布就能读出指针值。只把初始浴概率改为 $(3/4,1/4)$，原相干项便保留一半。

### 桥三 · 赤道附近几乎没有自旋组态的权重，均值为何仍为零？

$k$ 个自旋向上时，$m=(2k-N)/N$。在零场中，$k$ 与 $N-k$ 的吉布斯权重相等、磁化相反，所以任何有限尺寸都精确抵消。平均场映射 $m\mapsto\tanh(\beta Jm)$ 也与反号变换可交换：即使零点**不稳定**，精确从零出发，也不会自行离开零。在 $0\le\beta J<1$ 时偏差衰减；阈值以上微小正偏差被放大，且存在两个非零不动点。这两点都不意味着有限零场系综的磁化均值非零。

随尺寸改变的是**概率质量的分布**。当 $N\ge1$、$p=k/N$ 时，二项式重数夹在 $e^{NH(p)}/(N+1)$ 与 $e^{NH(p)}$ 之间，$H$ 为二元熵。因此零场下每个自旋的对数权重由 $H((1+m)/2)+\beta Jm^2/2$ 控制；它在原点的曲率为 $\beta J-1$。超过阈值后，有一个远离零点的位置，比整个赤道带都高出一个正间隙。再加固定正外场，$\beta hm$ 项就使两侧权重失衡。固定 $J$，记 $M_N(h)=\mathbb E_{N,\beta,h}[m]$。在 $\beta>0$、$\beta J>1$ 时，**Lean 证明的次序分离**是

$$\forall N\ge1:\ \lim_{h\to0}M_N(h)=M_N(0)=0;\qquad \exists a>0\ \forall h>0:\ \text{当 }N\text{ 充分大时 }M_N(h)\ge a.$$

先撤场再取大尺寸，结果为零。反过来，对每个固定的正外场，**同一个**正下界都成立；所需尺寸可以依赖外场。因此反序二重极限**若存在**，就不低于这个下界。Lean 没有断言它存在，也没有把它认定为 $m^*$。

### 前提—定理—边界对照（第一层：形式数学）

表中定理名均属 `CausalFlowPhysics`。模块链接指向原始陈述与证明；计数依次是定理数／作者声明数。

| 来源 | 前提 | Lean 结论 | 边界或区分检验 |
|---|---|---|---|
| [InternalEntropyProduction · 46/63][entropy] | 有限维密度矩阵、联合幺正；比较相对熵时，两输入配同一乘积浴，输入态满足支撑包含 | `vonNeumannEnt_unitary_invariant`、`global_reversible_vs_local_arrow`：整体熵和可区分性不变；局部相对熵及迹距离不增 | 不要求每一通道都严格损失信息；没有整体熵箭头 |
| 桥一 | 乘积制备；浴末态的支撑包含于初始浴态的支撑 | `exact_quantum_entropy_production`、`exact_quantum_entropy_production_eq_zero_iff`：上述精确收支成立；取零当且仅当联合末态等于系统末态与原浴态的乘积 | `past_hypothesis_necessary_bell_countermodel`：去掉乘积制备；`singular_bath_support_necessary_swap_countermodel`：只去掉支撑包含。两例均得 $\Sigma=-\log 2$ |
| 桥一 | 非空有限吉布斯浴，厄米 $H$，实数 $\beta$，乘积初态 | `quantum_landauer_thermal_bound`：$\beta\Delta Q_E\ge-\Delta S_S$；两侧之差正是互信息加浴相对熵 | 热量按给定浴哈密顿量的能量变化计算 |
| 桥一 | 一族 Stinespring 通道；两态每步经同一选定通道，初始 `traceDist` 不超过 $\varepsilon$ | `stinespring_induces_willems_viability`：距离作 Willems 零供给储量（`WillemsDissipative`），态对属于距离约束的 `Becoming.Viability.Kernel` | 保住距离上界，不等于保住每对状态的可区分性 |
| [DecoherenceAndClassicality · 20/27][pointer] | 受控幺正族；要完全去相干，还须 `OrthogonalEnvRecords` | `pointer_decoherence_entry_law`、`orthogonal_records_eq_pinch_apply`、`orthogonal_records_eq_pinch`：矩阵元规律适用于任何矩阵；态输出为 `diagState (diagDist ρ)` | `cz_partial_decoherence_wall`：$c_{01}=1/2$，输出非对角元 $1/4$，不同于 `LayerJoins.pinch` |
| 桥二 | 异指标间的加权重叠均为零 | `orthogonal_records_traceDist_eq_tvDist`、`orthogonal_records_effects_joint_compatible`、`orthogonal_records_states_broadcastable`：输出迹距离等于经典全变差距离；任意两个拉回的效应相容；任意两个输出态可交换且可由同一通道广播 | 不是任意原始输入都可广播；`cz_einselection_entropy_and_classicality` 给出两桥共用的正例 |
| 桥二 | 有限扇区内有两个不同的重数指标；另有独立的计数前提：演化无损、输入互异、两投影合起来能区分状态，且输出落在有限列表中 | `subalgebra_commutant_blindness_and_healing`：局部代数的所有读数一致，对易子代数却有可区分二者的观测量。`lossless_global_compression_expands_environment`：输入数不超过两个输出列表长度之积 | 后者调用 `Becoming.LeastLoss` 模块的 `Becoming.Law.Lossless.narrowing_spreads`；这是计数界，不是熵恒等式 |
| [CurieWeissSSB · 38/52][spin] | 有限尺寸、零场；确定性平均场映射精确从零出发 | `cwExpectedMag_zero_field_eq_zero`；`cwMeanFieldStep_commutes_neg` 与 `cwMeanFieldStep_keeps_zero` 通过 `Becoming.Law.Commutes` 保持零点 | 零均值区分不了“集中在零”与“正负双峰” |
| 桥三 | $0\le\beta J<1$，管内初值 $\lvert m\rvert\le r$；另一侧取 $\beta J>1$ | `cwParamagnetic_certifies_kernel`、`cwParamagnetic_tendsto_zero`：`OperationalSpace.ContractiveTube` 给出可行核，迭代趋零。`cwFerromagnetic_zero_unstable`、`cwFerromagnetic_broken_fixed_points`：局部偏离零点，并有成对不动点 $\pm m^*$，$0<m^*<1$ | 两侧都是严格不等式；未给出临界点 $\beta J=1$ 的标度律 |
| 桥三 | 夹逼需 $1\le N$、$k\le N$；赤道抑制需 $\beta J>1$；正场倾斜另需 $\beta>0$ | `cwChoose_sandwich`、`cwWeight_sandwich`、`cw_equator_exponential_suppression`：存在 $\delta,c>0$，充分大尺寸下 $\Pr(-\delta\le m\le\delta)\le(N+1)^2e^{-Nc}\to0$。`cw_noncommuting_thermodynamic_limits` 给出上文的场／尺寸次序分离 | 估计的是平衡质量，不是切换时间或轨迹永久锁定 |
| [根模块 · 9/17][root]，防火墙一 | 任意有限时域 $T$；分类器只依赖共同前缀，或反驳器不误报隔离轨迹 | `local_observation_prefix_cannot_certify_global_isolation`、`local_sound_monitor_passes_bell_release`、`finite_magnetization_prefix_cannot_certify_permanent_lock` | 恒混合轨迹与贝尔释放轨迹到 $T$ 一致，至 $T+1$ 分开；单自旋读数也可先同为 $+1$ 再分开。前缀分类不能既可靠又完备 |
| 根模块，防火墙二 | `PhysicsLaw` 有实例（`CZ`、均匀混合浴、$\beta=1,J=2$）；物理规律不读取评价参数 | `causal_flow_physics_firewall_not_entails` 否定对 `Becoming.Unrestricted` 的蕴含；`causal_flow_physics_cannot_entail_target` 推广至存在反例参数的任意目标 | 保持动力学不变，取评价 $t\ne0$；在给定位置、形态的零时刻即不成立 |

两道防火墙回答不同的问题。第一道里，`AlwaysProductIsolated` 指每个局部读数都**相容于**均匀混合初态的局部幺正演化，不是对隐藏联合态做了层析。可靠的监测器没有反驳贝尔前缀，不等于证实它永远隔离。第二道里，即使完全知道指定的动力学，评价参数仍然可以改变。更多观测可能找回遗漏的关联，却不能补上一条从未给出的伦理前提。

## 3. 解释到哪里，物理又在哪里超出这张图？

这是**以构造模型支撑的原理性解释**：从系统内部更换可读代数、初态制备或取极限的次序，规律所能断言的内容也随之改变。`main` 上另有几条支柱说明，在别的模型里，什么必须跨过边界。[连续性][continuity]的 `balancing_iff` 证明：在无重复的有限列表上，指定区域的守恒等价于存在平衡流；[BalanceRegions][regions] 给出相应的区域判据。[Presence][presence] 区分因果过去与沿特定出生次序所读到的“现在”。在 [Continuation][feeding] 中，`Becoming.Flow.fed_from_beyond` 表明：若收支平衡且有耗散，一个有限、最终持续满足围合条件、并在任意晚时仍被取用的条件族，其外来补给不可能从某时起永久截断。[Donsker–Varadhan][dv] 则把有限支撑上的风险敏感负担写成带 KL 惩罚的优化。这些是相邻的物理结果，不是 `CZ` 的推论。

CFP1 没有构造标准模型或广义相对论的拉格朗日量，没有推出诺特定理、连续李群的戈德斯通或希格斯机制，没有构造 II/III 型冯诺依曼代数量子场论，也没有推出洛伦兹度量。贝尔反例说明普遍的符号结论需要**某种初态限制**，并非每个关联初态都使熵产生为负，更不是导出了宇宙学的过去假设。持续活动也不必然耗散：[物理覆盖研究][coverage] 区分平衡持续电流本身与维持实验装置的成本。

**规则二如何落地：**要认定实际系统是某定理的实例，先写明热浴如何制备、指针基和重叠如何确定，或外场如何撤去、比较哪些有限尺寸。若反复测得的剩余非对角元超出预先声明的误差，就有依据反对该基下的完全退相干；若有限系**系综均值**显著偏离零，就有依据反对所认定的零场对称制备，单次测到很大的磁化却不是反例。检验针对第二层的经验对应，不是否定形式蕴含。[生生](../../../THEWAY.md) 仍是第三层公开提出的方向。

## 4. 四层脏器图：谁把什么交给谁？

Ren 的第二个问题是：这些工作**合起来**能做什么？最值得交接的，是一个界面遗漏、而另一个界面能检验的差别。下表为合流版提出具体接口，不新增 Lean 导入关系，也不把所有在办工作写成已经落地。

| 层次 | 提供方 → 接收方 | 交接的对象；验收的办法 |
|---|---|---|
| 一 · 物理与基底 | CFP1 ↔ [FB2](../../../_process/BECOMING-WORKBOARD.md) ↔ [LR0](../../../_process/BECOMING-WORKBOARD.md) / [LR1](../../../_process/BECOMING-WORKBOARD.md) / [LR2](../../../_process/BECOMING-WORKBOARD.md) | 传递有限量子通道、以距离作储量的证明和可广播的输出态对，不传递“所有基底都服从量子力学”的假设。对照 FB2 的混合 I 型 $\ell^1(\mathbb N,M_2(\mathbb C))$、`gbit`／PR 盒与 BBLW 不可广播范围：PR 盒的 CHSH 值 $4$ 不是 LR2 的量子齐雷尔松界 $2\sqrt2$。LR0 检查前提；LR1 保持导入无环；LR2 的 $n$ 节点 Willems M 矩阵检验还需网络增益，不能只交一个态对的数据处理不等式。 |
| 二 · 生命、心智与社会吸引子 | CFP1 + [FB1](../../../_process/BECOMING-WORKBOARD.md) → [JD1 / SeeingTheWay][seeing]、[JD2 / ImmanentChain][chain]、[EA1][affect] / [EA2](../../../_process/BECOMING-WORKBOARD.md) | 交出**两种不同的极限方案**：固定温度取 $N\to\infty$；或在有限种群 KMR 链中固定 $N$，令突变率 $\varepsilon\to0^+$。FB1 还问何时能由选择揭示偏好。解释知足与贪求、嫉妒、递归心智推断与偏执时，先给出状态、反馈和扰动，再谈吸引域。两种极限都不直接证明心理学或伦理命题。 |
| 三 · 情境追踪与真实学习器监督 | CFP1 → [PRC3](../../../_process/BECOMING-WORKBOARD.md) → [FB3](../../../_process/BECOMING-WORKBOARD.md) / [FB4](../../../_process/BECOMING-WORKBOARD.md) | 以贝尔前缀碰撞测试 `ProjectionAudit`：$X_{\rm full}\mapsto(X_{\rm verbal},\mathrm{Loss}(\pi_{\rm lang}))$。定位被删坐标，并区分话轮交界丢失与模型内部丢失。FB3 提出用 Gram–Schmidt 正交化长出新特征；检验新特征能否分辨原来的两例而不破坏旧读数。FB4 将写权限分离，并比较四个不依赖真值预言机的探针：`canaryDisagreement`、`witnessDivergence`、`auditLoad`、`writeCoupling`。它们都不是在学习器中测量量子互信息 $I(S':E')$。 |
| 四 · 可移植检查与跨传统公地 | [PRC1](../../../_process/BECOMING-WORKBOARD.md) → [PRC2](../../../_process/BECOMING-WORKBOARD.md) / [PRC4](../../../_process/BECOMING-WORKBOARD.md) → [WS](../../../_process/BECOMING-WORKBOARD.md) / [WT](../../../_process/BECOMING-WORKBOARD.md)；[SH1](../../../_process/BECOMING-WORKBOARD.md) → [HC1](../../../_process/BECOMING-WORKBOARD.md) | 给前提与反驳编译器同一算例；数学符号与中文组合语法必须生成同一有类型中间表示和判断。PRC4 的目标是浏览器原生、`<150 KB` 的 `wasm32` `Daoli-μCIC` 检查内核，加上自举的三表面「文」**编译器**；自举的不是可信内核。WS/WT 的 33 语种公地传递的是解读，不增加证明权威。SH1 负责结构整洁；HC1 把已冻结、已核验的版本排入合并列车。 |

## 5. “都合流的版本”：三个可以马上约定的接口

1. **S1 · 一个物理测试样例，要带上反例和投影（CFP1 + PRC3 + PRC1/2/4）。** 拟导出三例 `Map / Projection`，每例都交付制备、保留读数、丢失差别、Lean 锚点与预期判断。**贝尔态：**保留初始局部 $I/2$，丢失联合关联；反驳无条件 $\Sigma\ge0$（实为 $-\log 2$），相同前缀仍判未定。**有偏浴：**保留指针布居，遗漏 $c_{01}$；反驳完全去相干（输出非对角元为 $1/4$）。**有限自旋：**保留零场系综均值，遗漏 $m$ 的分布；反驳有限系均值为正，不由均值为零推出集中在零。验收：PRC3 能定位各例损失；PRC2 两种表面和 PRC4 能复现 PRC1 的同一判断。浏览器引用 Lean 证明，不必重证矩阵分析。
2. **S2 · 依赖始终无环（CFP1 + FB1/2 + LR1/2）。** CFP1 直接使用 `OperationalSpace`、`UmegakiDPI`、`QuantumMultiBody` 等下层接口，四个模块均不导入 `UniversalKernel`。让它与 FB1/FB2 并列，不让基底反过来依赖说明它的算例。LR1 合并时先重建下层，再建各并列包，检查实际依赖图无回边，重跑 CFP1 的签名检查和审计。LR2 可以接过储量接口，不必把自旋或心理学引入内核。
3. **S3 · 共用一条阅读主线，不强求一条动力学方程（CFP1 + JD2 + EA2 + FB4）。** 沿第一节的图，从内部观测找到丢失的差别，再问：何种反馈会把盲点锁住？扩大界面、主动探测或可撤销交接，哪一种能让差别重新起作用？物理算例指出被略去的关联或外场方案；认知算例提出竞争解释与区分观测；监督算例给出学习器无权改写其通道的独立见证。验收时，每处交接都要带自己的前提、一项区分检验和两问：*记录结束后，什么仍可能改变？这里用的是谁给出的评价？*

## 6. 复核命令

源码计数：**113 条定理／159 项作者声明**（46/63 + 20/27 + 38/52 + 9/17）。本地 Lean 审计得到 **0 条警告**，**零未使用的顶层定理前提**；全包的公理并集恰为 `{Classical.choice, Quot.sound, propext}`，单项声明可使用更少。这不是零公理包。

从仓库根目录运行，使用上层 Lake 工程锁定的 Lean 工具链与已编译依赖。[检查器][checker]重建源码，拒绝导入闭包中任何 `UniversalKernel` 依赖，由 Lean 核对 36 份完整类型契约，运行 19 项具名[篡改与对照测试][tampers]，将四个模块及三个验证文件的 SHA-256 写入 [JSON 回执][receipt]。即使命令失败也应查看回执：Lean 无警告通过，不等于相对 `main` 合并基点的分支改动及工作树冻结路径检查（与 `main` 尖端的差异仅供参考）通过。整包通过需同时满足退出码为零、`status: passed`、`headline_contracts_verified: true`、`frozen_paths_checked_untouched: true`、`tampers_checked: true`。

```sh
cd experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics
rg -c '^theorem ' CausalFlowPhysics/*.lean CausalFlowPhysics.lean
rg -c '^(noncomputable )?(theorem|def|abbrev|structure) ' CausalFlowPhysics/*.lean CausalFlowPhysics.lean
python3 -B -O check_causal_flow_physics.py
python3 -Bc 'import json; r=json.load(open("causal-flow-physics-verification.json")); print(r["status"], r["tampers_checked"], r.get("error", ""))'
# 如需单独重放对照测试：
python3 -B -O test_causal_flow_physics_tampers.py
```

[entropy]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics/InternalEntropyProduction.lean
[pointer]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics/DecoherenceAndClassicality.lean
[spin]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics/CurieWeissSSB.lean
[root]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics.lean
[checker]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/check_causal_flow_physics.py
[tampers]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/test_causal_flow_physics_tampers.py
[receipt]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/causal-flow-physics-verification.json
[continuity]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Continuity.lean
[regions]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/BalanceRegions.lean
[presence]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Presence.lean
[feeding]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Continuation.lean
[dv]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/DonskerVaradhan.lean
[coverage]: ../../../_process/research/2026-10-05-generative-foundation-review/foundation-assessment/PHYSICAL-COVERAGE.md
[seeing]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/seeing-the-way/SeeingTheWay.lean
[chain]: IMMANENT-CAUSAL-CHAIN.zh.md
[affect]: AFFECTIVE-ATTRACTORS.zh.md
