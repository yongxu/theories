# 复数空间、区分情境与五个阶段的投影

[首页](../../../README.md) · [English](CAUSAL-SPACES-AND-PROJECTIONS.md) · [论文 11][paper] · [因果流物理](CAUSAL-FLOW-PHYSICS.zh.md) · [形式内核](../KERNEL.md) · [规范地图](CANONICAL-MAP.md) · [内在因果链](IMMANENT-CAUSAL-CHAIN.md) · [检验](../../../TESTS.md)

## 1. 四问全景

**改变系统的复合方式或观测方式，哪些原本不可见的差别会显现？**
`CausalSpaceProjection` 包（工作行 `CFP2`）在「见道」、映射道理与智慧的方向下，把 Ren 提出的四个问题接在一起。
共同的数学问题是：不同制备通过指定界面之后，是否仍可区分？

| 核心问题 | 简答 | 接着读 |
|---|---|---|
| 为什么需要复数？ | 实矩阵能模拟有限单系统实验，也能达到 CHSH 值 $2\sqrt2$。复合系统的层析与独立源网络才把两种理论区分开。 | 论文 11 §2；`ComplexNecessity`、`RenouNetwork` |
| 几种空间如何相接？ | 因果关系还需混合、效应与复合规则，才成为操作模型。希尔伯特向量表示纯态，密度算符也容纳混合态，波函数则是选定的坐标表示。 | §3；`SpaceHierarchy` |
| 哪六种情境区分模型？ | 保持受限观测不变，找出能分开候选项的干预、联合检验或互补读数。 | §4；`SituationalDiscrimination` |
| 五个投影阶段在哪里发生？ | 坐标、子系统限制、退相干、结果条件化，以及宏观量／模型／报告的摘要。各映射的定义域与损失不同。 | §5；`ProjectionTaxonomy` |

```mermaid
flowchart TD
    C["因果展开：可能的转变"] -->|"补入混合、效应与复合规则"| O["操作态空间：正锥与丢弃效应"]
    O --> R["实数量子模型"]
    O --> Q["复数量子模型"]
    O --> G["经典单纯形与后量子 GPT"]
    R --> T["第一问：层析与独立源网络检验"]
    Q --> T
    Q --> D["第二问：密度算符"]
    D -->|"纯态或在更大系统上的纯化"| H["希尔伯特向量"]
    H --> P1["第一阶段：波函数坐标（无损幺正映射）"]
    D --> P2["第二阶段：子系统限制（偏迹）"]
    P2 --> P3["第三阶段：退相干（零重叠时精确钳制）"]
    P3 -.->|"保留一次结果的记录"| P4["第四阶段：条件分支（玻恩权重为正）"]
    P4 -.->|"更换尺度与模型"| P5["第五阶段：统计量、模型与报告"]
    T --> S["第三问：六种情境及其区分检验"]
    P5 --> S
    S --> F["防火墙一：经验对应；防火墙二：评价独立"]
```

箭头梳理表示与实验可及性的关系，并不从一条因果关系推出全部模型。
尤其是，条件化需要测量仪器留下的结果记录；自旋模型另有自己的哈密顿量。

## 2. 为什么复合方式重要

复矩阵 $A+iB$ 的实化采用分块矩阵 $\left(\begin{smallmatrix}A&-B\\B&A\end{smallmatrix}\right)$。
对密度矩阵的编码再乘 $1/2$，便保留归一化与单系统的迹概率。
这个编码没有给出分别制备的实验室之间保持独立性的张量积模拟。

在有限维复数模型中，全部厄米乘积观测量可确定联合厄米矩阵，仅用物理上允许的乘积效应也足够。两个实数量子比特组成的系统中，有一对态在所有实对称乘积观测量上读数相同。归一化的联合二结果 POVM 对这两个态给出同一结果的概率分别为 $1$ 与 $0$，两态的基范数距离恰为 $1$（P1.8–P1.11）。

维数比较假定复合尺寸为 $d_A d_B$，且 $d_A,d_B\ge2$；其中的四元数计数并未构造四元数复合系统。

Renou 网络有两个独立、半正定且迹为一的源态，Bob 使用完备的四结果 POVM，Alice 与 Charlie 使用固定的厄米压缩算符。
对 Bob 的次归一化分支求和，得到 $\rho_A\otimes\rho_C$。
三组 CHSH 同时饱和所要求的三重乘积关联，在实数域上与这一因子分解矛盾。
有限维代数结论是：每个这样的实数策略均有 $\mathcal T<6\sqrt2$；一个显式四量子比特复数策略达到 $6\sqrt2$。

机器核验的证明把压缩条件给出的半正定项直接纳入 CHSH 平方和。要得到对所有维数一致的噪声裕量，还需要定量估计。Renou 等人在外部文献中用 NPA 松弛得到数值上界 $\mathcal T\lesssim7.66$。跨源共享参考资源可能破坏独立性前提。[论文 11 §2.3][paper]

## 3. 六模块阅读指南

五个专题模块与根模块共用一份[核验回执][receipt]。下表列出各项结论所需的前提。[论文 11 §6.2][paper]及[引用清单][citations]给出声明行号与公理依赖。

| 模块 | 必须保留的精确前提 | 机器核验的结论 | 边界 |
|---|---|---|---|
| [`ComplexNecessity`][complex] | 有限矩阵、半正定的归一化态；概率界另需幺正演化与合法效应。复数层析只需物理上允许的乘积效应；维数分离要求两侧尺寸均 ≥2。 | 实化恒等式、实数 CHSH 达成、实／复坐标维数、复数乘积层析，以及对实乘积观测不可分而可联合区分的态对。 | 单系统统计或 CHSH 本身均不迫使采用复数；四元数结论只涉及给定维数公式。 |
| [`RenouNetwork`][renou] | `RealNetworkModel`：有限指标类型、两个半正定且迹为一的源、四个半正定 Bob 效应之和为恒等算符、Alice 的三个与 Charlie 的六个厄米压缩算符。 | `renou_real_network_lt_six_sqrt_two`、`renou_complex_network_attains_six_sqrt_two`，以及与显式复数见证的严格比较。 | 未形式化约 7.66 的 NPA 界；不能由严格不等式推出一致间隙。 |
| [`SpaceHierarchy`][spaces] | 保持半正定性且保归一化的局部通道及 `ActsLocallyOnRight`；识别给定边缘映射另需 `MarginalCompatibleLeft`。纯化针对有限复数态；唯一性针对同一环境上、边缘态相等的两个归一化向量。 | 无信号性、环境维数等于系统维数的纯化构造、环境幺正意义下的唯一性、混合经典态无有限纯联合扩展、幺正坐标等距、Hadamard 与耦合见证。 | 因果可达关系本身不给出量子重构；连续位置表示与 II/III 型量子场论超出这些有限维定理。 |
| [`ProjectionTaxonomy`][projections] | 第一阶段需幺正；第二阶段需乘积制备及浴末态支撑包含于初始浴支撑；第三阶段需受控幺正，精确钳制另需加权重叠为零；第四阶段需有限完备的正交投影算符族（`IsOrthoProjFamily`）及严格正的所选玻恩权重；第五阶段为零场 Curie–Weiss，合并的有序区结论需 $\beta>0$、$\beta J>1$，随 $N$ 最终成立的下界另需每个固定 $h>0$。 | 无损坐标、边缘碰撞与熵收支、幂等钳制与有偏浴衰减的区别、选择性 Lüders 分支、诠释标签独立性、宏观盲点与双映射障碍。 | 浴重叠为零不保证单读浴即可辨别记录；条件化没有推出单一结果本体论，有序区界也没有给出切换时间。 |
| [`SituationalDiscrimination`][situations] | `OperationalSituationSplit`：粗观测相等、目标真值相反、拓宽读数不同；每个物理实例保留自己的态、效应与网络前提。 | 仅靠粗观测的分类器不能兼具可靠性与完备性；下列六种情境复用同包与上游结果。 | 分开一个态对弱于层析；六种情境不是同一条动力学轨迹。 |
| [`CausalSpaceProjection` 根模块][root] | 防火墙一：任意有限时域，以及对 `AlwaysProductIsolated` 可靠的反驳器；该谓词指观测到的局部轨迹与 $I/2$ 永远按隔离的局部幺正演化相容，未释放的贝尔对也给出同一局部轨迹。防火墙二：有明确的规律见证 $L(d,v)$（`CausalSpaceProjectionLaw`），规律独立于评价，且在同一 $d$ 下有明确的参数 $v_0$ 使 $\neg T(d,v_0)$。 | 贝尔释放的前缀障碍；显式 Hadamard／混合浴构型；不蕴含无限制评价，也不蕴含任何具有反例参数的目标。 | 有限一致不能证实与该隔离演化永远相容；物理方程不替人选择伦理目标。 |

## 4. 六种情境：保留一致，找到区分检验

情境 1、3a（实数局部层析）、5、6 有单一载体上的 `OperationalSituationSplit` 见证。情境 2、4 直接比较不同操作模型界面，同时列出共同的局部读数或约束。二元 SCM 例子直接指定被动分布与干预分布表。

| 情境 | 什么相同 | 什么能区分 |
|---|---|---|
| 一、被动观测与因果干预 | 两种二元因果方向有相同的被动联合分布；隔离与贝尔释放历史有相同有限前缀。 | `do(X=false)` 区分因果模型；稍后的联合释放区分量子历史。 |
| 二、经典与量子 | 公平经典比特与 $\lvert+\rangle$ 有相同的 Z 概率。 | 效应相容性、读出扰动、CHSH 局域性与普遍广播性区分模型界面。 |
| 三、实数与复数 | 单系统模拟与实数 CHSH 达成。 | 实数乘积观测盲点与复数层析的差异；独立源 Renou 得分。 |
| 四、量子与后量子 | 无信号性与基范数收缩不唯一确定复合系统。 | 量子 CHSH 上界 $2\sqrt2$ 与 PR 盒的值 4。 |
| 五、纯叠加与开放混合态 | $\lvert+\rangle\langle+\rvert$ 与 $I/2$ 的指针布居相同。 | X 正结果概率为 1 与 1/2；熵为 0 与 log 2；指定联合制备还可显露关联。 |
| 六、坐标对称与指针基选择 | Z 钳制与 X 钳制都固定 $I/2$。 | 对 $\lvert0\rangle\langle0\rvert$，Z 钳制固定原态，X 钳制则返回 $I/2$。 |

## 5. 五个阶段的投影，两道防火墙

1. **坐标：**保留复振幅，并一致地变换观测量；幺正换基可逆。
2. **子系统：**丢弃环境；不同联合态可能有相同边缘态。
3. **退相干：**保留指针布居；精确钳制幂等，有偏浴见证却先保留相干项 1/4，再用新制备的浴后保留 1/8。
4. **条件化：** 对有限完备的正交投影测量（`IsOrthoProjFamily`），概率为 $p_k>0$ 的条件分支与未读取结果时的态相距 $1-p_k$（迹距离）。两态相等当且仅当 $p_k=1$。对 $\lvert+\rangle$ 测量 $Z$ 时，每个分支的迹距离都是 $1/2$。
5. **宏观量／模型／报告：**零均值可以隐藏不同分布。模型已经丢掉的差别，任何只由该模型计算的报告都无法恢复。在 $\beta>0$、$\beta J>1$ 下，P5.11 检查 $N=2$ 的中心众数碰撞及中心带概率的指数抑制。极限次序界针对每个固定 $h>0$、随 $N$ 最终成立，并不证明极限极大点的精确位置。

**防火墙一：**应用网络或指针定理之前，先说明源独立性、可用效应、浴的制备方式及容许误差。
跨源关联挑战因子分解；超出预定误差的残留相干挑战精确钳制。
有限前缀全部通过，仍不能排除稍后的释放。

**防火墙二：**必须同时给出规律成立的明确见证 $L(d,v)$，以及同一动力学 $d$ 下使 $\neg T(d,v_0)$ 成立的明确反例评价 $v_0$。若规律独立于评价，这两个前提排除其对目标的蕴含。恒真目标没有这样的反例；P6.4 明确要求 `hFail : ¬ target v₀`，P6.3 则由 `p, f` 构造使 `Becoming.Unrestricted` 失败的评价。这是基本的逻辑欠决定性检查。
测量标签的应用同样把单一结果本体论留为开放问题；它并不宣称各种诠释的一切可能预言都相同。
[生生](../../../THEWAY.md) 仍是在物理结论旁公开提出的规范方向。

## 6. 阅读与核验

[核验回执][receipt]记录了六个模块中的 151 个定理、92 个定义和 7 个类型。56 项独立的定理类型契约全部通过，篡改对照也全部通过（21/21）。[论文 11 §6.2][paper]列出 57 个已核验的定理锚点，其中 P5.8 给出一般的 Lüders 距离公式。

在仓库根目录运行[引用核验程序][verifier]，可对照冻结回执与当前源码检查清单。

```sh
python3 -B -O papers/complex-spaces-situations-and-projections/verify_citations.py --strict-lines
```

[paper]: ../../../papers/complex-spaces-situations-and-projections/paper11-complex-spaces-situations-and-projections.md
[citations]: ../../../papers/complex-spaces-situations-and-projections/citations.json
[verifier]: ../../../papers/complex-spaces-situations-and-projections/verify_citations.py
[complex]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean
[renou]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean
[spaces]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean
[projections]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean
[situations]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean
[root]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection.lean
[receipt]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/causal-space-projection-verification.json
