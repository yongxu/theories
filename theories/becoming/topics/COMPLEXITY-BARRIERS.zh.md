# 对角线能分开什么？复杂性壁垒与受限模型中的分离

[首页](../../../README.zh.md) · [English](COMPLEXITY-BARRIERS.md) · [形式内核](../KERNEL.zh.md) · [总图](../CANONICAL-MAP.zh.md) · [CB1 工作板条目][row]

**本仓库没有证明 P ≠ NP。** CB1 构造了一个多项式时间之外的语言。对每一台带多项式时钟的机器，让它读自己的编码，对角语言就在这个输入上给出相反的答案。另一台机器能在指数时间内判定这个语言，于是有 $\mathrm P\subsetneq\mathrm{EXP}$。但这个构造没有为该语言的成员资格给出可在多项式时间内检验的见证。还有一道障碍。让判定机和验证机使用同一个预言机，一种预言机使两类相等，另一种使两类分离，而抽象对角论证在两种情形下都成立。要回答 P 与 NP 的问题，论证中必须有一步能区分这些情形，或用到无预言机计算特有的性质。[Ren 的原问][route] · [Lean 定理签名][contracts] · [克雷数学研究所的问题说明][clay]

## 1. 一眼看全图

```mermaid
flowchart TD
    D["Becoming.Kernel.Diagonal"]
    M["Becoming.Kernel.Modal"]
    F["Becoming.Kernel.FiniteCounting"]
    G["Becoming.LinearGluing · FieldElimination · StandpointReports"]
    A["ProjectionAudit"]
    T["TimeHierarchyAndBGS · 时钟与预言机"]
    P["PolymorphismAndReductions · 约束与报告"]
    H["ProofComplexityPHP · 反驳的长度"]
    Q["ProjectionVsComputation · 观测与代价"]
    R["ComplexityBarriers.lean · 完整输入、Horn 与 PHP 联结"]
    J["同一 PHP 子句集：无损观测 + 确实存在的长反驳"]
    E["防火墙一 · 有限证据"]
    V["防火墙二 · 评价独立性"]
    D --> T
    M --> T
    F --> T
    F --> H
    G --> P
    A --> Q
    M --> Q
    T --> R
    P --> R
    H --> J
    A --> J
    J --> R
    Q --> R
    R --> E
    R --> V
```

箭头表示依赖。同一条有限计数原理在这里做了两件事。在预言机计算中，它找出机器从未问到的一个串。在鸽巢公式中，它排除满足赋值。要进一步说明反驳必须有多长，还要研究证明系统允许怎样从一行走到下一行。PHP 联结始终针对同一子句集：完整子句的观测无损，反驳确实存在，且每个反驳都满足下界。全部 67 条主定理契约逐条列于第 7 节。

## 2. 时间层次与 Baker–Gill–Solovay 相对化防火墙

**什么算一步？** 路线草案称为“OracleMachine”的比特栈预言机定义在 `TimeHierarchyAndBGS.lean` 中。程序、输入和查询都是比特列表，Lean 名称为 `Machine := BitString` 和 `Oracle := BitString → Bool`。指令头可以双向移动，读取以一元编码写成的操作码和两个后继标号。机器有一个输入栈、两个工作栈和一个独立的查询端口。写入查询每比特花一步。发问也花一步，按回答选择分支，再清空端口。运行 $t$ 步至多发问 $t$ 次，每个查询至多长 $t$ 比特。通用装载程序在带定界编码的输入上，用 $t+2\,\mathrm{length}(M)+3$ 步再现被模拟程序的结果和依次发出的自适应查询记录。这个模拟比较的是比特栈模型内部的两次运行。若另行定义多带图灵机，要建立模型等价性，还需相应的模拟定理。[机器定义与模拟][time]

设输入长为 $n$。`InP O` 要求存在一台机器，在每个输入上均于 $c(n+1)^k$ 步内返回正确的布尔值。`InNP O` 要求一个输入为真当且仅当存在长度至多 $d(n+1)^m$ 的见证，使验证机在读入定界编码的见证与输入后，于 $c(n+1)^k$ 步内接受。`InEXP O` 允许 $2^{c(n+1)^k}$ 步。先用空见证，再把遍历有界见证树的搜索编译成机器，对每个 $O$ 都得到 $\mathrm P^O\subseteq\mathrm{NP}^O\subseteq\mathrm{EXP}^O$。

`emptyOracle` 对所有查询都回答假。将程序连同其时钟的系数和指数编码为一个串。读到编码 $z$ 时，`diagonalLanguage` 将 `clockedReading z z` 的结果取反。如果某台多项式时间机器能判定该语言，那么在自己的时钟编码上，它必须与自身的取反一致。`Becoming.Kernel.Diagonal.gap_unsaid` 排除了这种可能。上界则有另一段证明：编译出的机器解析编码、构造时钟、模拟限时运行，再把答案取反。内核给出矛盾，模拟的代价给出 EXP 上界。[时间层次证明][time]

| 预言机 | 怎样构造 | 机检结论 |
|---|---|---|
| $A$ | `recursiveOracle z` 以有界见证搜索回答带填充的验证请求。对内部查询 $q$，仅在 `q.length < z.length` 时递归求值，否则回答假。Lean 以 `z.length` 为良基递归的度量。填充保证验证机实际发出的每个查询都严格短于原请求，因此一次可在多项式时间内写出的请求就能得到整次搜索的答案。 | $\exists A,\ \mathrm P^A=\mathrm{NP}^A$。另有 `expHaltingOracle` 判定封闭程序是否在给定时限内接受，并由此得到 EXP 困难性结果。 |
| $B$ | `separatingOracle` 为每个有时钟的候选程序选取新长度 $n$，使该长度的串多于查询次数。在输入 $0^n$ 上保留整个查询记录，通过设定一个未查询串的回答，使候选程序误判长度谓词。后续阶段保留已经确定的回答。验证机只需猜一个长为 $n$ 的串，查询它是否得到肯定回答。 | $\exists B,L,\ L\in\mathrm{NP}^B\setminus\mathrm P^B$。这里问的是：是否**存在**一个与输入等长的串得到肯定回答。 |

形式上，设 `Law : Unit → Oracle → Prop` 在某个预言机上成立，且可以迁移到任意预言机（`ParamIndep Law`）。由它既不能对所有预言机统一推出两类相等，也不能统一推出两类不等。对任意固定的布尔读出族 $\psi$，“没有一行能表达取反后的对角线”恰好具有这种独立性。BGS 排除了两种全称蕴涵；特定于 `emptyOracle` 的问题仍然开放。[相对化定理签名][contracts]

## 3. 哪些约束系统有多项式时间解法？

多态运算逐坐标地组合满足关系的元组，所得元组仍满足同一关系。在 `Becoming.LinearGluing` 的可消去系统中，若三个受支持的赋值在每个受约束坐标上或前两个相同、或后两个相同，就可以用 Maltsev 运算组合它们。恒等式 $p(x,y,y)=p(y,y,x)=x$ 决定该坐标保留哪个值。域上的线性方程允许任取三个解，$p(x,y,z)=x-y+z$ 仍给出解。在二元域上，这就是三元异或。高斯消元判定布尔方程组；若拒绝，`affineSolve_false_certificate` 经 `Becoming.FieldElimination` 证明由各行加权组合而成的矛盾证书**存在**。求解器本身返回 `Bool`，并不返回该证书。[多态运算与归约][poly]

**Schaefer 布尔二分定理中可解的六类。** 下表中 $n$ 为变量数，$m$ 为输入子句数或方程行数。每个代价界都对应表中指定的表示。Schaefer 的经典分类针对**固定的布尔关系语言**。从具有相应多态运算的任意布尔关系到这些求解器编码的转换代价，以及将求解器编译为比特栈 `Machine` 步数的代价，均不在已证范围内。[求解器定义与代价模型][poly]

| 类型 | 保持关系的运算或输入承诺 | 怎样判定 |
|---|---|---|
| 0-有效 | 每个约束都接受全零元组。 | 全零赋值就是解。在有效性承诺下，`constantValidSolve` 为常值返回 `true`；不计输入扫描或检验承诺的代价。 |
| 1-有效 | 每个约束都接受全一元组。 | 全一赋值就是解，在有效性承诺下同样为常值返回；不计检验承诺的代价。 |
| Horn | 逐坐标与 | 传播被迫为真的变量；若无头子句被违反则拒绝。检查子句至多 $(n+1)m$ 次；这不是文字访问次数或比特栈步数。 |
| 对偶 Horn | 逐坐标或 | 在赋值语义上取反，复用同一 Horn 求解器，至多检查 $(n+1)m$ 次子句。 |
| 二文字合取范式（2-SAT） | 三元多数 | 对 $2n$ 个文字的蕴含图求传递闭包。若某个文字与其否定互相可达则拒绝。逐轮物化的 Warshall 矩阵单元计数器记录 $(2n)^2$ 个初始化单元、恰好 $(2n)^3$ 次闭包单元更新，以及至多 $n$ 次最终变量检验（每次至多读取两个单元）。 |
| 仿射 | 三元异或 | 在 $\mathbb F_2$ 上逐列消元。系数槽位计数至多为 $nm(n+3)+m$，包括枢轴扫描、稠密行更新（枢轴测试、$n$ 个系数及右端项），最后扫描右端项。 |

高斯消元界计算的是系数槽位，不是任意系数函数的求值代价。`affineMatrixSolve` 包装器接受 `Vector Bool n × Bool` 行，提供常数时间的系数索引读取；更新后的行也以稠密形式物化。2-SAT 矩阵表示二文字子句，并以重复文字表示单位子句。空子句须在矩阵求解器之外另行检查并拒绝；尤其在 $v=0$ 时，空矩阵是可满足的，不能编码空子句。

从两个文字增至三个，哪里变了？例如 $100,010,001$ 都满足三个正文字组成的子句，逐坐标取多数却得到 $000$。允许文字带正负号时，三文字子句族对两个常值运算、与、或、多数、三元异或**分别**有反例。对三种颜色上的 $K_3$ 不等关系，机检结论量化了该集合上的**所有** Maltsev 运算、多数运算和可交换二元运算。二元障碍**只要求交换律**，不再要求幂等性；因此也涵盖充当与、或的半格运算。常值运算又会将任意一对不等的颜色变为相等。这里机检的是六类求解器与这两个具体障碍。Schaefer 将其余每种固定的有限布尔约束语言判为 NP 完全的逆向结论属于外部定理。[Lean 中的反例][poly] · [Schaefer（1978）][schaefer]

**从真值赋值到报告。** 在 `Reporting a k` 中，每个立场获配 $k$ 种报告中的一种，所配报告须复现该立场给出的每个答案。因此，对同一问题作出相反回答的两个立场必须分属不同颜色。给定能够判定 $n$ 个立场间冲突的矩阵，广度优先二着色至多查询邻接矩阵 $n^2$ 次即可判定 `Reporting a 2`。三种颜色下的 $\text{3-SAT}\le_p\text{3-Coloring}\to\text{StandpointReports}$ 主张采用**显式变量规模 $v+m$**：$v$ 计入所有已声明变量（包括未出现的变量），$m$ 为子句数。图有 $3+2v+6m$ 个顶点，边表有 $3+3v+12m$ 项，均对该规模为线性。若以稀疏二进制仅声明 $v=2^k$ 个变量和零条子句，输出规模相对于编码长度就会指数膨胀。多项式工作量主张止于编号边表；报告等价式没有另行给出序列化回答的构造代价界。调色板三角形固定假、真、基准三个角色。每个变量及其否定与基准顶点组成三角形，因而必须取相反的真值色。每条子句接入两个三角形，当且仅当至少一个文字为真时才能补全着色。这样，满足赋值能延拓为着色，任何着色也都能解码为满足赋值。由边构造的回答恰好以图的邻接关系为冲突关系，因此 $\varphi$ 可满足当且仅当 `Becoming.StandpointReports.Reporting (reduceAnswers φ) 3`。[图的构造与报告等价式][poly]

构造器对复制子句、访问各块、写出边及给端点编号逐项收费，共计 $6+7v+26m$ 次操作。这个精确工作量界止于编号边表，不涵盖比特序列化、序列化 `reduceAnswers` 的构造，或从任意报告构造冲突矩阵的代价。

## 4. 为什么一句计数论证，在归结系统里却需要很长的反驳？

在 $\mathrm{PHP}_n$ 中，$n+1$ 只鸽子各须占据 $n$ 个巢中的至少一个，不同的鸽子不能占同一个巢。假设有满足赋值，为每只鸽子选一个被占的巢，排除冲突的子句就保证所得映射为单射。对这两个有限列表直接应用 `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`，即证每个 $n$ 的公式均不可满足。[鸽巢子句及其证明][php]

有向无环图（DAG）归结证明写成一个子句列表。每一行可以引入输入子句、弱化较早的一行，或以一对互补文字为枢轴对较早的两行作归结。较早的行均可反复引用。反驳须包含空子句。可靠性的理由是，满足输入的赋值必满足每一条推导行，而空子句没有满足赋值。证明大小按行数计，同一子句多次出现便多次计数。`php_resolution_refutation_exists` 证明对**每个** $n$（包括零），`phpCNF n` 都存在 DAG 归结反驳。因此下面的下界作用于非空反驳集，并非空泛成立。

Haken（1985）的下界还要用到证明的结构。在 Beame–Pitassi（1996）的限制论证中，临界赋值留下一只未匹配的鸽子，其余鸽子与巢一一对应。每个反驳都会经过一个中间子句，该子句的临界赋值迫使它在证明所用的单调展开中覆盖许多鸽子与巢的配对。固定一只鸽子与一个巢的匹配后，剩下的仍是较小实例的反驳。对关联配对计数，可以选到一个匹配，使达到固定阈值的大子句行至多留下原来的 $26/27$。做过 $r=\lfloor n/2\rfloor$ 次限制后仍须有一条大子句行留下。因此，对每个 $n\ge6$ 和每个 DAG 反驳 $\pi$，都有

$$27^r\le 26^r\,\mathrm{length}(\pi),\qquad \mathrm{length}(\pi)\ge(27/26)^r.$$

对任意 $k,c\in\mathbb N$，都存在 $n\ge6$，使这一规模下的**每个**反驳都超过 $c(n+1)^k$ 行。下界的范围由上述归结规则限定。Lean 中直接调用有限计数的短证明，恰好展示了换一个证明系统可以表达什么。[Lean 证明][php] · [Haken][haken] · [Beame 与 Pitassi][bp]

## 5. 即使看见完整输入，计算仍会困难吗？

`VerbalInvariant e L` 表示存在一个只读观测 $e(x)$ 的谓词，能精确恢复 $L(x)$。`Situational e L` 则给出一对观测相同、答案相反的输入。根模块引入 `PolyReadout O e L`，要求负责恢复的布尔语言相对于**观测串的长度**属于 $\mathrm P^O$。当观测为恒等映射时，这等价于 `InP O L`。下面的见证区分了信息的保留与计算答案或生成反驳的代价。[投影审计与代价][projection] · [根模块中的联结][root]

| 观测 | 保留了什么？ | 计算需要多少代价？ |
|---|---|---|
| 完整比特串 | 恒等观测保留任意谓词，包括是否属于 `diagonalLanguage`。 | 在空预言机下，同一个语言属于 EXP，却没有多项式时间读出。BGS 见证同样属于 $\mathrm{NP}^B$，而在同一个 $B$ 下没有多项式时间读出。 |
| `phpCNF n` 的完整子句 | 恒等观测精确保留该 PHP 公理集的成员资格：`VerbalInvariant id (phpCNF n)` 且 `¬ Situational id (phpCNF n)`。 | 同一集合确实存在 DAG 归结反驳；当 $n\ge6$ 时，每个反驳至少有 $(27/26)^{\lfloor n/2\rfloor}$ 行。这是证明长度下界，不是判定时间下界。 |
| 子句数或字长 | Horn 公式 $[x\Rightarrow\bot]$ 与 $[\top\Rightarrow\bot]$ 各有一条子句，只有前者可满足。串 $00$ 与 $01$ 也等长，但奇偶性相反。 | 给出完整公式后，Horn 传播判定的正是该可满足性谓词，$n$ 个变量至多检查 $(n+1)m$ 次子句。给出完整串后，两状态扫描每比特一次转移即可判定偶校验。 |

双向独立性有明确的量词。若审计有能通过、不能通过的两种编码，计算命题也有成立、不成立的两个模型，就可以固定一个参数，单独改变另一个。由此排除四个全称蕴涵：通过审计不能决定计算命题的任一真假结论，计算命题成立也不能决定审计的任一真假结论。该抽象定理名为 `projection_vs_computation_firewall`。[四个带量词的结论][projection]

根模块的 `php_full_input_resolution_lower_bound` 与 `php_full_input_resolution_superpolynomial` 则在**同一对象**上联结 `ProjectionAudit` 与 PHP。对每个 $n\ge6$，完整子句观测保留公理成员资格，反驳确实存在，每个反驳都满足上述指数行数下界。对每个 $k,c\in\mathbb N$，都存在某个 $n\ge6$，同时具备这些观测与存在性性质，且每个反驳都超过 $c(n+1)^k$ 行。被观测的谓词是子句是否属于 `phpCNF n`，受代价约束的对象是该集合的归结反驳。[同一对象上的 PHP 联结][root]

**改变电路的门集。** 不含非门的与或电路保持逐坐标序。普通异或从两个比特起就不满足单调性，偶校验从一个比特起就不满足。允许共享导线和非门后，奇偶网络恰用 $4n$ 个门。德摩根恒等式与香农展开给出消去的例子，如 $(\neg s\land a)\lor(s\land a)=a$。对 $(a\lor b)\land(c\lor d)$，带内部取反的电路用六个门，展开成单调析取范式则用七个；直接保留因式形式的单调电路只用三个。`non_monotone_cancellation_beats_expanded_monotone_dnf` 仅比较六门消去电路与七门展开单调析取范式，并非与最优的三门单调电路比较。奇偶性还给出下界不能普遍迁移的反例：当输入元数 $n\ge2$ 时，计算普通奇偶性的**单调电路集为空**，所以任意单调大小下界都空泛成立，而有限的一般电路确实存在。偶校验在 $n\ge1$ 时同样没有单调电路。这个反例不是两类有限最优电路之间的大小差距。[电路定理签名][projection]

**改变读取方式。** 在判定 $\mathrm{OR}_n$ 的确定性自适应查询树中，全零分支必须读遍每个坐标。否则翻转一个未读的比特，树仍会走原分支，却会给出错误答案。因此即使允许自适应选位、重复查询，深度也至少为 $n$。顺序扫描恰能达到深度 $n$，完整列表上的 OR 也有线性流式判定器。只要 $n>0$，就可将恒等观测、常值观测分别配上预算 $n$ 与预算零，在**同一个** OR 谓词上实现全部四种组合。[查询树与紧下界][projection]

## 6. 根模块的两道防火墙

**防火墙一 · 经验对应。** 设一个肯定证书只依赖长度不超过 $T$ 的代价，并且它对全局多项式上界是可靠的。任意观测曲线都能续接一条 $2^n$ 的尾部，因此该证书不能接受任何代价曲线。同理，一个预言机可以在长度不超过 $T$ 时与参考预言机完全一致，却在更长的查询上翻转回答。只看这些短查询且对处处一致性可靠的证书，连参考预言机本身也不能接受。反例精确保留了证书可获得的全部证据。[有限前缀定理][root]

**防火墙二 · 评价独立性。** `BarrierLaw L` 表示 $L$ 属于空预言机下的 EXP，且在恒等观测下没有多项式时间读出。对角语言就是见证。改变评价参数 $v$，该命题依旧成立。若所提目标在 $v_0$ 处失败，`ParamIndep.cannot_entail` 就排除了从壁垒到目标的全称推论。若立场类型和未来类型各有一个元素，一个在时刻零取假的评价即可反驳“对所有评价都有 `Becoming.Unrestricted sig`”的推断。要用计算代价为选择提供依据，还需给出评价前提。[评价独立性定理][root]

## 7. 前提、定理与边界对照表

下表列出全部 67 条经 Lean 4 逐一核对类型的主定理。模块名链接到源文件；所有声明均位于 `ComplexityBarriers` 命名空间下。例如第一行的首条声明全名为 `ComplexityBarriers.time_hierarchy_P_strict_subset_EXP`。[完整 Lean 签名][contracts]

| 前提 | 模块与已核验声明 | 结论及适用边界 |
|---|---|---|
| 包含关系固定任意预言机，严格分离取空预言机 | [TimeHierarchyAndBGS][time] · `time_hierarchy_P_strict_subset_EXP`, `inNP_imp_inEXP`, `inP_imp_inNP`, `inP_imp_inEXP`, `diagonalLanguage_not_inP`, `diagonalLanguage_inEXP` | P ⊆ NP ⊆ EXP 对任意预言机成立。带时钟的对角语言属于 EXP ∖ P，其 NP 成员资格未获证明。 |
| 两个预言机见证；防火墙要求命题有实例且独立于预言机。 | [TimeHierarchyAndBGS][time] · `bgs_oracle_collapse`, `bgs_oracle_separation`, `relativization_firewall_cannot_settle_P_vs_NP`, `diagonal_relativization_firewall` | 相等和分离都能出现。抽象对角事实不能统一推出其中任一结论。 |
| 全部约束接受指定的常值元组。 | [PolymorphismAndReductions][poly] · `zeroValid_sat_trivial`, `oneValid_sat_trivial` | 在承诺下可立即接受。检验承诺本身另属一个问题。 |
| 布尔高斯消元行，含稠密向量输入 | [PolymorphismAndReductions][poly] · `affineSolve_iff_sat`, `affineSolve_work_bound`, `affineMatrixSolve_iff_sat` | 接受当且仅当可满足。系数槽位界与稠密向量包装器见第 3 节。拒绝时证明证书存在，求解器返回 Bool。 |
| Horn 或对偶 Horn 子句，或二文字子句的稠密矩阵 | [PolymorphismAndReductions][poly] · `hornSolve_iff_sat`, `hornSolve_clause_inspections`, `dualHornSolve_iff_sat`, `twoSatSolve_iff_sat`, `twoSatSolve_steps` | 精确判定。Horn 与对偶 Horn 计子句检查次数；2-SAT 计逐轮物化的 Warshall 矩阵单元及最终变量检验。单位和空子句边界见第 3 节；未证明一般关系到编码的转换或 Machine 步数界。 |
| 离散域、布尔奇偶约束行，或可判定报告冲突的矩阵 | [PolymorphismAndReductions][poly] · `fieldAffineOp_isMaltsev`, `f2_parity_preserved_by_xor3`, `two_coloring_and_two_reporting_decidable_poly` | 分别得到 Maltsev 恒等式、三元异或封闭性，或至多 n² 次探测的双报告判定。 |
| 全部带符号的三文字子句，或 Fin 3 上的不等关系 | [PolymorphismAndReductions][poly] · `three_sat_breaks_all_six_schaefer_ops`, `k3_disequality_no_maltsev_or_majority` | 六种布尔运算都不能保持整个子句族。三色障碍排除 Maltsev、多数及可交换二元运算；二元部分无需幂等性前提。 |
| 显式计入变量数的任意 ThreeCNF | [PolymorphismAndReductions][poly] · `three_sat_iff_standpoint_three_reports`, `three_sat_iff_reduceGraph_three_colorable`, `reduceGraph_linear_size`, `reduceGraph_edge_count`, `reduceGraphRun_spec` | 可满足、可正常三着色、可用三种报告三者等价。规模对显式变量度量 v+m 为线性；精确工作量止于编号边表。报告等价式没有另附序列化回答的构造代价界（第 3 节）。 |
| 变量相等性可判定的归结反驳，或任意 n 的 phpCNF n | [ProofComplexityPHP][php] · `resolution_sound`, `php_unsatisfiable`, `php_resolution_refutation_exists` | 可靠性适用于任意输入子句集。鸽巢公式的矛盾另由有限计数直接给出；每个 n 都存在 DAG 归结反驳，因而其下界非空泛成立。 |
| n ≥ 6，给定 DAG 反驳，r = ⌊n/2⌋ | [ProofComplexityPHP][php] · `php_resolution_exponential_lower_bound_nat`, `php_resolution_exponential_lower_bound`, `php_resolution_size_exp_nat`, `php_resolution_size_exp_real`, `php_resolution_superpolynomial` | 自然数与实数形式分别给出以 27/26 为底的界及以 36/35 为底的较弱推论。任一多项式都不能统一束缚行数。 |
| 两个维度各有正反见证、一个类外语言，或偶校验扫描 | [ProjectionVsComputation][projection] · `projection_vs_computation_firewall`, `lossless_does_not_imply_tractable`, `situational_coarse_projection_does_not_imply_intractable` | 给定相应见证即可排除全称蕴涵。长度丢失奇偶性，完整输入流却可在线性时间判定它。 |
| 可共享导线的电路。普通异或的单调性障碍要求 n ≥ 2，偶校验要求 n ≥ 1。 | [ProjectionVsComputation][projection] · `parityCircuit_correct`, `parityNetwork_size`, `parityCircuit_size_le`, `parity_impossible_for_monotone_circuit`, `even_parity_impossible_for_monotone_circuit`, `monotone_circuit_is_monotone`, `monotone_lower_bound_cannot_entail_general_lower_bound` | 网络恰有 4n 个门（从而电路也满足 ≤ 5n 的界）。在所述元数下单调电路集为空，其空泛成立的下界不能普遍迁移到一般电路。 |
| 布尔恒等式与两座指定的四输入电路 | [ProjectionVsComputation][projection] · `de_morgan_cancellation`, `shannon_expansion_cancellation`, `non_monotone_cancellation_beats_expanded_monotone_dnf` | 取反及相同的余因子允许消去。六门消去电路只优于七门展开单调析取范式，并非优于最优的三门单调电路。 |
| 任意精确判定 OR 的确定性树；四种组合要求 n > 0。 | [ProjectionVsComputation][projection] · `or_queries_every_index`, `or_query_tree_depth_ge_n`, `query_lower_bound_witness_vs_whitebox`, `or_projection_budget_independence` | 深度下界 n 可达。完整输入扫描为线性时间。查询预算限制逐比特访问。 |
| 取恒等观测，语言和预言机均固定 | [ComplexityBarriers][root] · `full_input_readout_iff`, `full_input_outside_P`, `diagonal_full_input_outside_P`, `bgs_full_input_outside_oracle_P` | 存在多项式时间读出当且仅当语言属于相应的预言机 P。空预言机的 EXP 见证与 BGS 的预言机 NP 见证均无此读出。 |
| 有 n+1 个变量的 Horn 实例，观测子句数 | [ComplexityBarriers][root] · `horn_clause_count_misses_solver` | 子句数相同的公式可有相反的可满足性；完整输入求解器判定的正是该谓词，至多检查 (n+2)m 次子句。 |
| 同一 PHP 子句集；下界要求 n ≥ 6，增长结论量化任意 k,c | [ComplexityBarriers][root] · `php_full_input_resolution_lower_bound`, `php_full_input_resolution_superpolynomial` | 恒等观测无损保留公理成员资格，且反驳存在。每个反驳有 ≥ (27/26)^(⌊n/2⌋) 行；对任意 k,c，某个 n ≥ 6 的每个反驳都超过 c(n+1)^k 行。这是归结证明长度界。 |
| 肯定证书可靠，且在截至 T 的观测相同条件下封闭 | [ComplexityBarriers][root] · `finite_cost_prefix_cannot_certify_polyBound`, `finite_oracle_prefix_cannot_certify_agreement` | 有限证据不能认证全局多项式界或预言机的处处一致性。 |
| BarrierLaw 有实例，目标在某取值失败，或给定立场 p 与未来 f | [ComplexityBarriers][root] · `complexity_barrier_param_independent`, `complexity_barrier_cannot_entail_target`, `complexity_barrier_cannot_entail_unrestricted` | 复杂性命题独立于评价参数。不能由此普遍推出有反例的目标，也不能推出所有评价均满足 Unrestricted。 |

### 外部文献与开放问题

| 问题 | CB1 机检范围以外的结论 |
|---|---|
| 自然证明（Razborov–Rudich） | 在足够强的伪随机性假设下，不能用兼具可构造性和大密度的真值表性质排除多项式规模的一般电路。该条件性壁垒属于外部定理。[原论文][natural] |
| 代数化（Aaronson–Wigderson） | 在其代数预言机模型中，模拟一方还可访问预言机的低次扩张。P 与 NP 问题要求超出可代数化方法。CB1 的 BGS 证明仅使用普通比特串预言机。[原论文][alg] |
| 一般电路下界 | 无条件证明 SAT 对非一致、门集不受单调性限制的布尔电路需要超多项式规模，将推出 P ≠ NP，仍是开放问题。CB1 的行数、门集和查询下界各自针对第 4、5 节指定的模型。[P 与 NP][clay] |
| Tardos（1988）的指数差距 | 存在多项式时间可计算的单调函数族，其单调电路复杂度相对于一般电路有指数级差距。这里比较的是两类最优电路的渐近规模。CB1 中六门对七门的具体比较未证明这个结果。[原论文][tardos] |

## 8. 核验与复现

现有回执记录一次通过的运行，工具链为 `leanprover/lean4:v4.30.0-rc2`。四个支柱和根模块合计 **376 条自行撰写的定理**、**67 条主定理类型契约**。**30 项篡改、反例及对照检查**全部通过。将各模块的 `authored` 与 `other_constants` 两栏合计，审计覆盖 **3,010 个常量**，包括编译器生成的声明。所审计公理的并集恰为 `{Classical.choice, Quot.sound, propext}`，各常量使用其中的子集，导入闭包中 **`UniversalKernel` 导入数为零**。回执保存了五个 Lean 源模块和三个核验文件的 SHA-256 摘要。[JSON 回执][receipt]

| 源模块 | 自行撰写的定理 | 主定理契约 | 审计常量 |
|---|---:|---:|---:|
| [TimeHierarchyAndBGS][time] | 197 | 10 | 2,174 |
| [PolymorphismAndReductions][poly] | 89 | 20 | 443 |
| [ProofComplexityPHP][php] | 43 | 8 | 174 |
| [ProjectionVsComputation][projection] | 35 | 17 | 204 |
| [ComplexityBarriers][root] | 12 | 12 | 15 |
| **合计** | **376** | **67** | **3,010** |

经 eta 展开的未使用前提审计透明记录了**三个**编译器生成的 `mk.sizeOf_spec` 自反等式中四处仅出现在类型中的前提：`ComplexityBarriers.ComplexityModel.mk.sizeOf_spec` 的 `hardOutside`、`ComplexityBarriers.Extension.mk.sizeOf_spec` 的 `keeps` 与 `defeat`，以及 `ComplexityBarriers.StackCode.PolyMap.mk.sizeOf_spec` 的 `correct`。这些是回执的 `generated_type_only_binders`，并非自行撰写定理中的未使用前提。

回执明确写出的 `trust_boundary` 是：这是面向已经审阅源码的本地仓库核验工具；只读源码快照和临时构建目录，不构成防御任意不受信任 Lean 编译器插件的操作系统沙箱。

从仓库根目录运行下列命令，使用上层 Lake 工程已构建的依赖。第一条 Python 命令在临时目录重新编译，视警告为错误，核对主定理签名、执行对照检查并重写 JSON 回执。若要单独重跑对照检查，使用第二条 Python 命令。成功时退出码为零，回执的 `status` 为 `passed`，且 `headline_contracts_verified`、`tampers_checked`、`frozen_paths_checked_untouched` 均为真。[核验器][checker] · [对照检查][controls]

```sh
cd experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers
python3 -B -O check_complexity_barriers.py
python3 -B -O test_complexity_barriers_tampers.py
```

[row]: ../../../_process/BECOMING-WORKBOARD.md
[route]: ../../../sources/15-codex-theory-conversations/2026-12-03-complexity-barriers-p-vs-np-route-a.md
[time]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/TimeHierarchyAndBGS.lean
[poly]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/PolymorphismAndReductions.lean
[php]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/ProofComplexityPHP.lean
[projection]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/ProjectionVsComputation.lean
[root]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers.lean
[contracts]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/HeadlineContracts.lean
[receipt]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/complexity-barriers-verification.json
[checker]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/check_complexity_barriers.py
[controls]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/test_complexity_barriers_tampers.py
[schaefer]: https://doi.org/10.1145/800133.804350
[haken]: https://www.sciencedirect.com/science/article/pii/0304397585901446
[bp]: https://homes.cs.washington.edu/~beame/papers/focsclause.pdf
[natural]: https://doi.org/10.1006/jcss.1997.1494
[alg]: https://www.scottaaronson.com/papers/alg.pdf
[tardos]: https://doi.org/10.1007/BF02122563
[clay]: https://www.claymath.org/millennium/p-vs-np/
