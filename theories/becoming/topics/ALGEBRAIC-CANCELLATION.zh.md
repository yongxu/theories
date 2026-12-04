# 同样的置换求和，为何在电路和分束器里有不同结果？

[首页](../../../README.zh.md) · [English](ALGEBRAIC-CANCELLATION.md) · [形式内核](../KERNEL.zh.md) · [CB3 原始提问](../../../sources/15-codex-theory-conversations/2026-12-03-algebraic-cancellation-vp-vnp-bridge.md) · [复核方法](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/README.md)

## 1. 从三个方向看抵消

取一个元素全为 1 的矩阵。每个置换都贡献同一个乘积。自然数上的积和式把这 $n!$ 项全部相加。行列式给置换加上奇偶符号，在 $n\ge2$ 时，交换两行就能把各项配成符号相反的一对，结果为零。改动系数所在的环、电路允许的运算或乘法的次序，哪一步推理还能成立？

```mermaid
flowchart TD
    P["每个置换给出一个乘积"]
    P --> S["轴一 · 系数与置换符号"]
    S --> C["特征二：积和式等于行列式"]
    S --> D["2 ≠ 0：二阶可逐项变号，三阶起逐项缩放无解"]
    D --> G["改变维数：七阶行列式表示三阶积和式"]
    P --> M["轴二 · 变量交换，只准用单调算术门"]
    M --> J["n ≥ 3 时积和式至少需要 2^⌊n/3⌋ 个寄存器"]
    P --> W["轴三 · 可用带符号系数，保留字母次序"]
    W --> N["非交换分支程序：两种多项式的总宽度均至少为 2ⁿ"]
    P --> O["交换两个粒子：对称振幅或反对称振幅"]
```

**逐项缩放。** 在交换环上，把一行的倍数加到另一行，行列式不变。域上的消元也利用加法抵消来保持行方程的解。在 $2\ne0$ 时，每个 $n\ge2$ 都有使积和式改变的行加法。二阶时只需给右上角变号，$ad-bc$ 就成为 $ad+bc$。Pólya 的障碍允许每项乘任意固定系数，但从三阶起，任何同维缩放都无法对所有输入奏效。Grenet 改变了表示的维数，用原三阶矩阵的元素仿射地构造七阶矩阵，使其行列式恰等于原积和式。在 `CharP R 2` 下，正负号重合，任意阶的两种矩阵函数都相等。

**单调算术。** 自然数上的直线电路只能做加法与乘法。沿输出中的一个置换单项式往回追，会经过一个次数适中的寄存器。寄存器的单项式若能在同一上下文中补全，用到的行集和列集便受到约束。数出一个寄存器至多覆盖多少置换，就能得到 Jerrum–Snir 式的总寄存器数指数下界。具体地，若 $n\ge3$，且电路计算的形式多项式恰是积和式，则总寄存器数 $C.\mathrm{size}$ 至少为 $\binom n{\lfloor n/3\rfloor}$，从而至少为 $2^{\lfloor n/3\rfloor}$，常数和输入寄存器也计入总数。Jerrum–Snir（1982，第 4.3 节）专门计算乘法次数，给出的紧界为 $n(2^{n-1}-1)$。`permPoly_eq_matrix_permanent` 证明下界所用的形式多项式等于不定元矩阵的积和式。

**非交换算术。** 在分层代数分支程序（ABP）中，单项式是有序的字。在第 $k$ 个字母后切开，前缀与后缀组成的系数矩阵必须通过第 $k$ 层的顶点分解。对 `ncPerm` 和 `ncDet`，每个大小为 $k$ 的列子集各贡献一个非零对角元，得到宽度下界 $\binom nk$。各层相加即 Nisan 的 $2^n$ 下界，对任意域均成立。这里数的是各层顶点之和。一般交换算术电路还需另行证明。

## 2. 线性光学中的玻色采样桥梁

用两个单射 $S,T$ 指定 $n$ 个粒子在 $m$ 个输入与输出模式中的位置，两端均无重复占据。让同一个单粒子矩阵 $U$ 作用于每个张量因子。归一化对称态的跃迁振幅对所有交换都取权重 $+1$，故等于子矩阵的积和式 $\operatorname{perm}(U_{T,S})$。反对称态按置换奇偶加权，给出 Slater 行列式 $\det(U_{T,S})$。这两个恒等式对任意复矩阵 $U$ 成立。若将 $U$ 解释为无损线性光学演化，还需幺正性。

对平衡分束器 $U_H=\frac1{\sqrt2}\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$，输入与输出端口均各占一个粒子时，两条交换路径分别贡献 $-1/2$ 和 $+1/2$。玻色符合振幅为零，对应洪–欧–曼聚束。费米交换使后一项变号，符合振幅为 $-1$，其模平方为 1，对应反聚束。同一个 $U_H$ 诱导的单粒子通道对任意两密度态保持迹距离。证明中，OperationalSpace 的数据处理不等式给出一个方向，幺正性给出反向不等式。以上计算确定了振幅。若要推出抽样复杂度，还须建立分布与计算模型之间的联系。

**规则二如何落到实验。** 零符合预言假定粒子不可区分、分束器实现指定的平衡幺正矩阵，并且测量的是两端口符合。校正测量误差后仍可重复观察到符合信号，就会质疑这组前提。要区分是哪一项失效，需要分别校准模式重叠、损耗和探测器响应。

## 3. 前提—定理—边界对照（第一层：形式数学）

| 模块 | 定理 / 声明 / 主要签名 | 前提 | 定理 | 边界 |
| --- | --- | --- | --- | --- |
| [ArithmeticCircuits](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/ArithmeticCircuits.lean) | 13 / 28 / 11 | 交换环，两行的下标相异 | 行加法保持行列式。全 1 矩阵的积和式为 $n!$。 | 积和式不满足行加法不变性的反例要求 $n≥2$ 且 $2≠0$。 |
| [SignImpossibilityAndLowerBounds](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/SignImpossibilityAndLowerBounds.lean) | 47 / 81 / 16 | 固定逐项系数、单调算术电路或分层 ABP | Pólya 逐项缩放障碍，Jerrum–Snir 式总寄存器数下界，Nisan 的逐层与总宽度下界。 | Grenet 的升维表示与特征二恒等式划定缩放障碍的范围。两个规模下界各有自己的电路模型。 |
| [BosonSamplingPermanent](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/BosonSamplingPermanent.lean) | 17 / 25 / 9 | 输入输出端口为单射 | 任意单射对应的两种态均具有单位范数（`bosonicState_norm_one`、`fermionicState_norm_one`）；交换粒子时，玻色态不变，费米态乘以置换符号（`bosonicState_exchange_symm`、`fermionicState_exchange_antisymm`）。子矩阵的积和式与行列式分别给出跃迁振幅。Hadamard 分束器诱导的通道保持迹距离。 | 所算振幅对应无碰撞占据。真实装置需满足指定的态、幺正变换及测量条件。 |
| [AlgebraicBooleanFirewall](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/AlgebraicBooleanFirewall.lean) | 8 / 20 / 8 | 定律有实际见证且评价可变，或形式观测相同 | ParamIndep 排除动力学对任意评价的普遍蕴涵，ProjectionAudit 排除仅由机器观测精确判定语义。 | ComplexityWorld 中各坐标为命题真值。应用于复杂性类需要另外建立对应。 |
| [AlgebraicCancellation](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation.lean) | 2 / 7 / 2 | AlgebraicBenchmark 中任意有限的最小规模前缀 | 相同记录的延拓可使多项式有界性以及模型中的类相等性各取相反真值。 | 规模函数和有见证的族由模型给定。识别真实电路的最小规模需要独立证据。 |

复核记录共列出 **87 条定理、63 个定义（含缩写）与 11 个类型**，合计 161 个手写声明。46 项主要定理签名与 23 项对照测试全部通过。编译器生成的常量另列审计记录。

对任何有限的精确门数记录，根模块都构造出两种延拓。一种最终恒为零，另一种最终按 $(n+1)^{n+1}$ 增长。只读共同前缀的判别器无法准确判断超多项式增长。第二道防火墙中，维数固定为三，分束器取 $U_H$。此时系统定律各项都成立，而评价 $t\ne0$ 在零时刻失败。把维数改成二，就违反维数前提。只把分束器改成单位矩阵，其行列式就变为 $+1$。[定理签名](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/HeadlineContracts.lean) · [复核记录](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/algebraic-cancellation-verification.json)

## 4. 2026 年 11 月的 VP 与 VNP 进展

**截至 2026 年 12 月 3 日。** Anthropic 公开了约 70 页的论文与约 7.3 万行 Lean 4 形式化。其陈述对任意域上的哈密顿回路多项式给出超多项式电路下界，对积和式则要求域的特征异于二。公开验证使用 Lean 4 与独立内核 `nanoda`。OpenAI 独立公布了精确电路模型下 VP 与 VNP 的分离，并在 Strassen 张量渐近谱中发展了欧氏张量几何。其 Lean 目录分别给出算术层级定理，以及在 CAT(0) 非正曲率空间的欧氏凸坐标片上、满足相应凸性条件时成立的平均宽度公式。两套证明均已按各自的形式定义通过机器检查。截至 2026 年 12 月 3 日，尚未查到针对顶层陈述语义对应关系的已发表独立人工同行评审；PR #51 的独立内核复验和 issue #63 等对陈述等价性的比较已公开。读 Anthropic 的 `Statement.lean` 时，可以逐项核对怎样数门、次数受何约束、怎样对布尔见证求和。两套外部形式化均在 CB3 的导入图之外。[Anthropic 论文](https://github.com/anthropics/formal-math/blob/main/vp-vnp/paper.pdf) · [Lean 与 nanoda 的验证说明](https://raw.githubusercontent.com/anthropics/formal-math/main/vp-vnp/README.md) · [11 月 23 日发布记录](https://github.com/anthropics/formal-math/pull/51) · [Issue #63 陈述比较](https://github.com/anthropics/formal-math/issues/63) · [Statement.lean](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Statement.lean) · [OpenAI 的分离结果](https://github.com/openai/math/blob/main/preprints/VP-and-VNP-are-different-November-23-2026/README.md) · [OpenAI Lean 目录](https://github.com/openai/math/blob/main/lean/docs/379.md)

Bürgisser（2000）的蕴涵方向是 $\mathrm{GRH}\land\mathrm{NP}\nsubseteq\mathrm{P/poly}\Rightarrow\mathrm{VP}_{\mathbb C}\ne\mathrm{VNP}_{\mathbb C}$。在广义黎曼猜想下，代数分离是该非一致布尔下界的**必要条件**。反向推理还缺充分条件。`ComplexityWorld` 的各个坐标都是命题。`burgisser_and_vp_ne_vnp_not_sufficient_for_boolean` 给出一个具体真值赋值，使 GRH、编码的蕴涵和代数分离同时成立，而两项布尔分离均为假。另一定理 `algebraic_sep_cannot_entail_boolean_sep` 运用 `ParamIndep`：只要仅依赖代数坐标的定律在 True 处成立，布尔坐标仍可取两种真值。这两项结论都针对命题模型。实际复杂性猜想之间是否独立，还需要进一步的数学论证。[Bürgisser 原文](https://www.sciencedirect.com/science/article/pii/S0304397599001838)

语义上的缺口有另一个见证。固定解释 `semantics`，并取一个使形式陈述为真的点 `i`。两份 `FormalProofArtifact` 记录具有相同的形式陈述与肯定的内核判定标签。一份以该陈述的解释为预期谓词，另一份取其否定。`IsFaithful semantics` 要求解释与预期谓词逐点等价，`interpretedTruth semantics i` 还要求预期谓词在 `i` 处成立。只有第一份记录同时满足两项条件。`ProjectionAudit` 因此排除只凭共同机器观测的精确判别器，`FinitePrefixFirewall` 将结论推广到对机器观测相等关系封闭的判别器。[代数与布尔防火墙](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/AlgebraicBooleanFirewall.lean)

## 5. 复杂性三部曲与因果流的分工

| 研究行 | 交给下一位读者的问题 |
| --- | --- |
| [CB1 · ComplexityBarriers](../../../sources/15-codex-theory-conversations/2026-12-03-complexity-barriers-p-vs-np-route-a.md) | 哪些证明方法会遇到布尔复杂性的障碍？ |
| [CB2 · ComputationalArrow](../../../sources/15-codex-theory-conversations/2026-12-03-computational-arrow-np-hardness-postulate.md) | 计算的第二箭头怎样依赖 NP 难度物理公设？ |
| [CB3 · AlgebraicCancellation](../../../sources/15-codex-theory-conversations/2026-12-03-algebraic-cancellation-vp-vnp-bridge.md) | 哪些算术限制迫使电路或分支程序增大？同一置换求和如何进入跃迁振幅？ |
| [CFP1 · CausalFlowPhysics](CAUSAL-FLOW-PHYSICS.zh.md) | 联合演化可逆，只观察边缘态时怎样出现局部热力学第一箭头？ |
| [CFP3 · InevitableLaws](../../../sources/15-codex-theory-conversations/2026-12-03-inevitable-laws-complementarity-planck-gravity-primes.md) | 给定物理模型对同时观测或视界信息施加了哪些限制？ |

CB1、CB2 与 CFP3 是同期独立推进的研究行，均在 CB3 的导入图之外。CFP1 提供理解第一箭头的入口与具体系统防火墙的范例。光学计算共用的形式基础是操作空间层与量子层。每个接口各自承担所列前提。[模块清单与复核命令](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/README.md)
