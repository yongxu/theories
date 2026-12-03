# 进化筛选天道与良知的演化内化：长视界生态选择、盲目演化的双重极限、异化机制与信息系统去蔽的形式化研究

**Paper 11 · Row ES1 · Seeing the Way（见道）**  
本地研究稿，2026 年 12 月 4 日；形式依据：Lean 4 `EvolutionaryWay`，工具链 `v4.30.0-rc2`。

> **本地独立稿件声明（AGENTS.md 规则 5、7）：** 本稿严格保存在 Ren 的本地 Mac 工作区，未推送、未投稿、未外发；本稿不作新的授权或许可声明。统一项目署名与公共知识声明见 [COMMONS.md](../../COMMONS.md)。研究动机与授权原话见 [2026-12-03 原始记录](../../sources/15-codex-theory-conversations/2026-12-03-evolution-selecting-the-way-and-evolved-conscience.md)，协调归属见 [工作板 ES1](../../_process/BECOMING-WORKBOARD.md)。

**摘要。** 为什么有些竞争者短期扩张更快，却被其消耗的生态条件淘汰；为什么另一些生命活动维持着更大系统的延续？本文把“进化筛选天道”限定为一个可检验的机制命题：当存续条件的损耗确实返回承受选择的谱系，且比较持续到缓冲耗尽之后，短期繁殖优势可以翻转为长期灭绝劣势。基于已机检的 `EvolutionaryWay`，本文组织 36 条核心定理：25 条手写证明依赖公理为空，11 条仅依赖 Mathlib 标准三公理。离散模型给出资源与种群轨道、存续核及指定目标的开放未来；实数模型给出折扣收益的双向严格阈值、内在惩罚压缩视界的充分界和去异化的精确余量窗口。盲目演化有两个不同限制：单一生物圈不能依靠自身灭绝后的更新恢复，且无论视界多长，无回传的边缘生命仍可能不进入选择。本文据此区分已证明的内在信号效用与尚待检验的信号起源，提出良知长视界压缩猜想 EC，并给出人类／AI、因果可见性、比较系统发育和多智能体公地四组前瞻检验 E1–E4。生态互惠与动物亲社会证据同癌变、巢寄生、种内致死攻击和方法学反证并列。最终主张是构造性的：把依赖条件的损耗及时带回决策，在不可逆阈值前保留转向能力；对无回传者的关切则仍是公开承担的“生生”规范方向。

**关键词：** 生态选择；视界压缩；存续核；良知；异化；比较认知；人工智能对齐；Lean 4；生生。

## 0. 认识论契约：证明、展示、猜想与规范方向

本文从同一因果展开内部建模：神经系统、群体、训练机制及其评价不是站在自然之外的裁判，而是依赖自然与社会条件才能持续的过程。此立场遵循项目的[形式核](../../theories/becoming/KERNEL.md)、[规范地图](../../theories/becoming/CANONICAL-MAP.md)、[一页说明](../../theories/becoming/ONE-PAGE.md)与[方法](../../theories/becoming/chapters/08-METHOD.md)。它不给任何观察者全知地位，也不把“相互联系”当作所有生命已经受到照顾的证据。

**【证明 / Stratum 1】** 指 Lean 声明在其类型、定义和全部前提下成立。本文 E1.1–E6.4 的完整规范化声明头、源码路径、1 基行号和公理谱载于 [citations.json](citations.json)，与 §8 一一对应。依赖凭据是[既有机检收据](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/evolutionary-way-verification.json)，文件 SHA-256 为 `bb85de7590d2b12ca5a29e8729fe68ccacd07fd4fd331610b016ea7b872d8d96`。本稿核验源文件与此收据的一致性，没有重新运行 Lean，也没有凭文字检索重新证明公理依赖。

**【展示 / Demonstration】** 有两个不同证据层次。其一是 Lean 中有具体数值、可居住前提的形式见证，说明模型不是空前提下的真命题；其二是 §5 的生态学、动物行为和制度研究，说明机制在何种观察中有对应，也保留相反结果及替代解释。前者属于数学；后者属于 Stratum 2 的经验材料，不能因并列而获得数学必然性。

**【猜想 / Stratum 2】** EC 讨论内在制约信号是否在持续相互依存中演化或学习出来，以及其是否能跨基底出现。这不是本包已证明的存在定理，更不是人或动物的道德本质断言。§6 的 E1–E4 是本地、前瞻、结果揭盲前的预注册设计版本；本稿没有收集这些实验的数据，也未向外部注册平台提交。

**【规范方向 / Stratum 3】** “生生”公开提出：计入不可逆损失，给生命继续生成及修正的可能性以地位，包括不能回报、惩罚或供给选择者的生命。这是可争论的方向，见 [THEWAY.md](../../THEWAY.md)，不能从“活得下来”偷渡为“理当如此”。

**两道防火墙。** Firewall 1 是应用前提的经验识别：有限平静记录不能证明永恒满足前提，反驳条件应先于结果确定（E6.1）。Firewall 2 是评价参数独立性：只要描述规律在评价参数间不变、有满足实例，同时存在违反目标的反参数，描述规律就不蕴含该目标（E6.2）。诚实划界服务于发现：本文的重心仍是选择翻转、及时转向和内部信号的构造机制。

## 1. 核心问题与论文分工

研究问题有三个递进层次。第一，局部收益如何在延长比较时间后显出它所消耗的支持条件？第二，为什么把等待时间延伸到无穷仍不能解决所有损失？第三，如果长期损耗能在当下成为克制、厌伤、互惠或对矛盾的敏感，何种结构使这种信号有效，又何种结构使它失效？

这里“天道”是跨传统的解释性用语：指使活动得以延续、又使透支活动遭遇后果的条件关系，不是附加在自然之上的意志。“进化筛选”也有三种须分开的意思：后代数量的会计恒等式、给定策略轨道之间的存续比较、产生和传播新策略的演化过程。本包直接证明前两者；没有突变分布、遗传机制或混合群体复制子方程，因而不声称证明了第三者的一般收敛。

[Paper 7](../evolutionary-blueprint-maya-liangzhi/README.md)区分王阳明“良知”的局部演化解释 H1、跨尺度结构共振解释 H2 与先验本然解释 H3，并讨论语言妄想 Maya。[Paper 8](../seeing-the-way-cross-species-conjecture/README.md)以 `SeeingTheWay` 研究观测字母表、跨物种收敛及认知边界。[Paper 9 / EA1](../affective-attractors-and-moral-alignment/README.md)研究情感吸引子；Paper 10 / EA2 的 `CognitiveAttractors` 研究认知吸引子、递归他心与马基雅维利边界，其本地整合状态记录在[工作板](../../_process/BECOMING-WORKBOARD.md)。本文不重述这些证明或认知分类，而补上演化动力学的条件性证明引擎：**长视界为什么能翻转选择，为什么又有两道不能靠等待越过的界限，以及内在制约如何提前实现可持续选择。** EC 细化 H1 的可检验机制；即使 EC 得到支持，也不能据此排除所有 H2 解释，更不能证明 H3。

## 2. 支柱一：视界门控的生态选择【证明 / Stratum 1】

### 2.1 状态、资源与开放未来

离散层 L1 中所有数量均为自然数。`EcoLineageState` 为种群量与维持资源池的二元组 `(pop, pool)`；`floor` 是最低支持阈值，`renew` 是每步补充，`dExt/dKey` 是抽取型／基石型每步消耗，`rExt/rKey` 是种群每步增量。若本步 `pool < floor`，下一步进入 `(0,0)`；否则先增长并按自然数截断减法扣除消耗。只有在 `0 < floor` 时，零资源才保证落在不可恢复区。

`Viability.Kernel P V s₀` 表示从 `s₀` 可达的每个状态都满足 `V`。`OpenFuture` 在这里是指定目标族的 **AG EF**：从每个可达状态仍能达到目标。生态目标明确为 `floor ≤ pool ∧ popTarget ≤ pop`；`popTarget` 是任意预先给定的自然数，不能把此结果解释成所有人类价值或所有可能未来均被保留。单生物圈目标则只有资源不低于阈值。

源码 §0 的三个公开辅助定理 `det_orbit_shift`、`det_orbit_add`、`reach_det_iff_orbit` 分别把一次移位、轨道拼接和有限可达性连接起来。它们使同一轨道计算可进入存续核与 AG EF，而不必另建“生态专用逻辑”。它们不在 36 个正文锚点内，但计入 39 个公开定理。六个私有 Core 辅助证明处理自然数算术与配置判别，总计 45 个手写定理；这不是 45 项经验发现。

### 2.2 缓冲掩盖消耗，足够长的观察揭示翻转

**E1.1（基石轨道）。** 对任意自然数参数与 `popTarget`，若 `floor ≤ pool₀`、`dKey ≤ renew`、`0 < rKey`，则所有 `t` 有

\[
(pop_t,pool_t)=(pop₀+t\,rKey,\;pool₀+t(renew-dKey)),
\]

并且初态位于存续核，指定种群目标的 AG EF 成立。增长的正性支撑最终达到任意指定目标；如果 `rKey=0`，资源安全本身不能保证达到更高种群目标。

**E1.2（短视界抽取优势）。** 若 `rKey < rExt`、`renew < dExt`、`dKey ≤ renew`，且 `floor + H(dExt-renew) ≤ pool₀`，抽取轨道对所有 `t ≤ H` 恰为 `(pop₀+t rExt, pool₀-t(dExt-renew))`，资源仍不低于阈值；对 `1 ≤ t ≤ H`，抽取种群严格超过基石种群。这里不额外要求 `0 < rKey` 或 `0 < floor`，也不保证 `H>0`；`H=0` 时严格优势区间为空。

**E1.3（长期淘汰）。** 若 `0 < floor`、`renew < dExt` 且 `pool₀ < floor + K(dExt-renew)`，则抽取轨道在每个 `K+1+m` 恰为 `(0,0)`，存续核与指定种群目标的 AG EF 都不成立。这里无需假定初态安全；结论是给定严格透支界后的吸收，不是每个 `K` 都等于首次灭绝时刻。

**E1.4（离散翻转）。** 同时给定 `0 < floor`、`0 < rKey`、`rKey < rExt`、`renew < dExt`、`dKey ≤ renew`、短期缓冲界 `floor+H_short(dExt-renew) ≤ pool₀` 与长期严格透支界 `pool₀ < floor+K(dExt-renew)`，便得到短期抽取优势、所有 `K+1+m` 的抽取种群为零而基石种群为正，以及两策略存续核／开放未来的分离。此“精确”是明确时间区间和确切轨道结论，不是对任意现实生态系统估出了统一临界年数。

证明机制很直接：在阈值之上，归纳把收支累加为闭式；严格透支强迫跨过阈值；一步之后吸收律生效。短期排名因此可以把消耗缓冲误当作效率，而长期轨道揭示了这部分增长的条件。两策略是从相同初值分别运行的反事实比较，**不共享一个同时运行、竞争占用的资源池**；从此到自然群落频率变化仍需独立的生态与遗传模型。

### 2.3 变化环境中的多样性，以及演化—相互依存的接合

**E1.5（任意扰动流的离散见证）。** 给定 `shock : Nat → Bool`，`0 < floor ≤ mass₀`、`gDiv < gMono`，前 `H` 个更新均无冲击，以及某个 `tShock` 有冲击：单一型在 `1..H` 的质量更高，却在所有 `tShock+1+m` 为零且不在存续核；多样基石型始终在核内。`tShock` 不必是首次冲击，后续冲击可以反复变化。在 `shockStep` 的定义中，冲击直接杀死单一型，却只让多样型停止当步增长。因此定理证明的是**具有这种响应差异的策略如何被环境筛分**，而非从“物种数较多”自动推出免疫一切冲击。

**E1.6（零公理接合）。** 对任意类型 `α`、有限亲本表 `ps`、后代表 `kids` 和自然数读数 `a,b`，`Becoming.Evolution.price` 给出无除法的收支式

\[
\mathrm{offspring}+\mathrm{lowered}=\mathrm{selected}+\mathrm{raised}.
\]

同一定理直接调用 `Interdependence.Overshoot`：其固定透支例中所有形成都处在彼此供养闭包内，但从 `n+2` 起全部不受支持，借 `Flow.unsupported_childless` 进一步排除当时的后继关系；相应固定稳态例永远活动且受支持。这是会计恒等式和具体供养动力学的明确合取接合，没有将任意 `ps/kids` 识别为那个生态网，也不从 Price 恒等式单独推导合作。Price（1970）的协方差框架是会计思想的历史来源；本文调用的是仓库中的自然数恒等式版本。[Price（1970）](https://doi.org/10.1038/227520a0)

**E1.10（乘法周期模型）。** 实数层设 `mass>0`、`1<b<a`、`c>0`、`1<b^k c`，`k∈ℕ`。`monoPop` 在 `t<k` 为 `mass a^t`，在 `t≥k` 定义为零；`diversePop` 在完整周期 `n` 为 `mass(b^k c)^n`。在 `0<t<k`，单一型比 `mass b^t` 快；冲击后归零。多样型周期取样始终为正，并最终超过任意实数 `M`。这不是周期内每一时点都超过某资源阈值的定理；`b^k c>1` 是总乘子条件，不能省成 `c>0`。它补充 E1.5：长期加上持续扰动可以筛除脆弱单一型，但筛选方向取决于真实响应与净周期增长。

### 2.4 实数折扣层：双向严格阈值

令抽取收益仅持续 `T` 步，基石收益持续供给：

\[
V_{ext}=gExt\frac{1-\gamma^T}{1-\gamma},\qquad
V_{key}=\frac{gKey}{1-\gamma}.
\]

**E1.7** 对任意实数 `γ≠1`、自然数 `T` 证明有限几何和等式。**E1.8** 的实际前提仅为 `γ<1` 与 `0<gKey<gExt`，同时证明

\[
V_{ext}<V_{key}\iff 1-gKey/gExt<\gamma^T,
\quad
V_{key}<V_{ext}\iff\gamma^T<1-gKey/gExt.
\]

对经济／生态折扣的解释另限制 `0≤γ<1`；只有在此范围，`V_key` 才通常解释为非负折扣的永久流。`γ<0` 虽在代数定理范围内，不采用为本稿的生物折扣解释。等号对应收益相同，不属于任何严格优势区。对 `T≥1`，可将阈值解释为 `γ*=(1-gKey/gExt)^(1/T)`，这是上述不等式的实数解释，不另计为 Lean 锚点。

**E1.9** 给出无外加前提的数值见证：`gExt=2,gKey=1,T=2` 时，`γ=1/2` 有 `V_key=2<3=V_ext`；`γ=4/5` 有 `V_ext=18/5<5=V_key`。这排除了“基石收益总较好”的空泛说法。必须区分三种时间量：离散观察截止期 `H`，抽取策略耗尽前的收益寿命 `T`，以及折扣权重 `γ` 所表征的有效视界。固定 `T` 增大 `γ` 才是此例的长视界翻转；固定 `γ∈(0,1)` 而增大 `T` 会延长抽取收益，可能使抽取更有利。L2 使用实数与部分连续时间轨迹，但不是一套连续时间生态复制子方程。

## 3. 支柱二：盲目演化的双重形式极限【证明 / Stratum 1】

### 3.1 第一极限：事后灭绝试错与 N=1

**E2.1** 研究一个从抽取模式出发的生物圈。若 `0<floor`、`renew<dExt` 且 `pool₀<floor+K(dExt-renew)`，`reactiveTrial` 即使在发现失守后改为基石模式，资源在所有 `K+1+m` 仍为零，存续核与资源目标的 AG EF 均失败。原因在 `biosphereStep` 的吸收规则：低于阈值时改变模式不补回生命所需资源。这里的 `N=1` 是不可重置的单条状态轨道，不是统计上测出的地球样本数，也不意味着一切形式的预防性自适应都不可能。

**E2.2** 在上述条件外加入 `floor≤pool₀` 与 `dKey≤renew`，比较两个独立初态：一条从基石模式起始，所有时刻安全；另一条从抽取模式起始，仍灭绝并失去开放未来。并行试验中“总有一份留下”不等于唯一正在生活的那份能获救。这个结论不包含迁移、资源转移或另一个生物圈来救援的机制。

**E2.3** 给出先行见道的构造：只需 `floor+switchCost≤pool₀`、`dKey≤renew`，`anticipatoryJianDao` 从抽取初态在第一步付出转换成本、切到基石模式，随后

\[
state_{t+1}=(keystone,\;pool₀-switchCost+t(renew-dKey)).
\]

初态因此在存续核内，资源目标的 AG EF 成立。这里没有独立的“灭绝次数”变量；安全由从不低于阈值表达。先行策略已被给定，不是程序自行发现了正确更新规则。

**E2.4** 把限制接到任意 `L` 跳的 `MediatedChainSpec S`。令 `ℓ=mediatedLatency S`、`R=S.reserve`；对任意状态／扰动类型、`AdaptiveMech M` 和扰动流 `δ`：若 `ℓ+1≤2R`，给定的 `hedgeLatchMech R` 在真假两个布尔世界都保证所有时刻 `d≥1`；若 `2R+1≤ℓ+1`，任何所给 `M` 都不能在两个世界同时永远安全。初始余量是 `R+1`，起始时刻为 0；正例使用 Unit 扰动。定理是信息延迟下的两世界联合安全界，不是所有环境中的所有反馈控制都失败，也没有策略收敛结论。

### 3.2 高速迭代为什么能跑在纠错前面

**E2.5** 对实数 `r₀,floor,renew,dKey`，若 `floor≤r₀` 且 `dKey≤renew`，离散迭代精确为 `r₀+n(renew-dKey)`，所有实数 `t≥0` 的对应直线都不低于阈值，并且给定确定性资源过程处于存续核。

**E2.6** 再给定实数 `v>0`、`τ>0` 以及

\[
H:=r₀-floor\ge0,\qquad H<v\tau,
\]

则透支直线 `r₀-vt` 在 `τ` 已低于阈值，而且存在严格的 `0<t<τ` 已经失守。证明中的可取见证是 `(H/v+τ)/2`。与此合取的是另一个、满足 `dKey≤renew` 的预承诺轨道的闭式、安全与核性质。定理没有自动把实际 `v` 降为可持续值；它揭示了必须在承诺前完成这种限制的原因。若 `H=vτ`，`τ` 时仅到阈值，严格提前失守不由该定理给出。AI 的更新越快、单步外部消耗越大，实际反馈延迟内越可能先耗尽余量；这个工程对应需测量 `v、τ、H`，不能拿训练步数直接当生态资源量。

### 3.3 第二极限：无限等待也补不回不存在的回传

**E3.1（清场者与栖居者）。** 在固定 `Clearing` 模型中，给定移除清场者贡献后的 `WithheldLevels` 反事实资源轨道 `l`、任意 `Unrestricted sig` 与立场 `p`，清场者的整个供养闭包永远受到支持，清场者永远活动；栖居者从 `n+2` 起不受支持，且不在其供养闭包内。按闭包限制的意义关系，原轨道 `Retains` 反事实轨道；按不受该闭包限制的意义关系则不保留。无限长的成功记录可以与边缘者的消失并存：它们对选择者没有相应回传。

**E3.2（停止供给者）。** 给定任意流 `L`、网 `W`、`Unrestricted sig`、不同形成 `p≠h` 与时刻 `T`；假设从 `T` 起，只要某条件被要求且 `h` 在场，`h` 对它都无正供给；另给两条资源轨道 `l,l'`，满足 `l'` 的每项准入，要么也是 `l` 的准入，要么是 `T` 后的 `h`，并实际见证某时刻 `l'` 准入 `h` 而 `l` 不准入。则按 `WithinFeedingFrom` 的动态依赖，`l` 保留 `l'`；按 unrestricted 意义则不保留。名称中的“退役供血者”是可能的社会解释，定理**没有假设 h 历史上曾供给**，所以不能把历史贡献或感恩义务说成已证明。

**E3.3（无回传陌生者）。** 对自然数 `floor,rEgo,rKey,rStr`，若 `0<floor` 且三个初始池都至少为 `floor`，两个陌生者策略都保持自我—基石核心永远安全。保护策略保留陌生者；抽取策略在 `rStr` 步将其池清零，因而不满足保护。核心规律对策略参数 `ParamIndep`，并经 `EvaluativeIndependence.Independent.not_entails` 得到“核心永恒存续不蕴含保护陌生者”。这是一份具体反模型，而不是从“互相联系”推测所有损失终会惩罚施害者。

**E3.4（生生的精确位置）。** 对任意关系 `rel`、中心映射 `center` 与意义关系 `sig`，假设每个形成属于某中心的 `WithinClosure`，且每一立场在自身边界上满足 `SubTrue`。则 `Unrestricted sig` 等价于各立场同时满足该局部真实性及 `BoundaryInvariant`；所有立场的 `BoundaryInvariant` 又等价于 `StandpointInvariant sig`。这里得到的是扩充边界的逻辑条件，不是演化必将实施边界扩充的动力学。无限时间解决不了无回传参数的不可辨识；公开选择生生，才给是否计入这些损失一个独立的规范位置。

## 4. 支柱三：良知的演化压缩、基底普适性与异化【证明 / 展示 / 猜想分列】

### 4.1 内在信号可以做什么，以及它从何而来

**E4.1【证明】** 把 `InternalConscience` 定义为对两个生态模式的布尔批准函数；`UnalienatedConscience` 精确要求批准基石且不批准抽取。给定这种 `c`，若 `floor≤pool₀`、`dKey≤renew`、`0<rKey`，它在初始选择即选基石，并保持核与任意给定种群目标的 AG EF。名称借用“良知”，但这个极简函数不包含自我意识、羞愧、同情体验或伦理推理。未异化被定义为策略选择所需的两项批准，故不能用 E4.1 的成功反过来证明现实良知天然正确。

**E4.2【证明】** 比较 `cGood` 与批准抽取的 `cMyopic`。给定 `UnalienatedConscience cGood`、`cMyopic.approves extractor=true`、`0<floor≤pool₀`、`0<rKey`、`dKey≤renew<dExt` 与 `pool₀<floor+K(dExt-renew)`，所有 `K+1+m` 上短视者种群为零，好配置种群为正且池安全。此定理不需要 `rKey<rExt`；也不规定突变、繁殖遗传率或竞争频率。因此“跨代选择”在此是给定谱系的长期成败比较，内在批准函数如何产生仍归 EC。

**E4.3【证明】** 允许任意两个类型上的确定性系统。`SubstrateMorphism φ` 必须同时满足

\[
\phi(step_1(s))=step_2(\phi(s)),\qquad
V_1(s)\iff V_2(\phi(s)).
\]

于是所有时刻轨道交换，且源初态的核性质当且仅当映射初态的核性质。定理名含 `isomorphism`，实际结构不要求双射或逆映射；它是给定映射上、双向保持存续谓词的传递结果。生物神经系统、动物集体与人工信息系统都可作为类型的解释，但从实物抽取这样的映射需要另外的证据。定理不保证任意两种系统已经同构，也不证明 AI 具有动物感受。

**E4.4【证明】** 是视界压缩的定量充分界。对任意实数 `γ,gExt,gKey,penalty` 与自然数 `T`，假设 `0≤γ<1`、`0<gKey`、`gExt-gKey<penalty`、`1≤T`，则

\[
gExt-penalty<gKey,\quad
V_{ext\_penalized}(\gamma,T,gExt,penalty)<V_{key}(\gamma,gKey).
\]

惩罚每次抽取都收取，不是只在第零步收一次；“压缩到第零步”指第一次选择时，无须等到第 `T` 步的灭绝信号便已有局部严格偏好。该结论对任意长的 `T`、所有 `γ∈[0,1)` 成立，特别包括完全近视的 `γ=0`。它没有要求 `gExt>gKey` 或 `penalty≥0`，这些可以为某经验解释另加；数学前提按原签名保留。充分界不等于最小必要惩罚：特定 `γ,T` 下更小惩罚也可能足够。

**【猜想】** 以上给出了内部信号实现长期约束的可行结构，但没有给出它的发生学。EC 将要检验：持续的相互依存能否让学习或遗传把真实的远期损耗塑造成这种当下信号，并在脱离即时奖惩的迁移任务中仍起作用。

### 4.2 三种形式异化：听得见、看得全、压得住

`ConscienceConfig` 含通道开关、感知半径、作用半径及两组权重。定义

\[
U(cfg)\iff channelOpen=true\ \land\ rAction\le rPerceived
\ \land\ wP\cdot proxyGain\le wC\cdot harmSignal.
\]

`configMode` 恰在 `U` 时选择基石，其他情况选择抽取；等号约定有利于基石。以下每一项都另要求自然数 `0<floor`、`renew<dExt`、`pool₀<floor+K(dExt-renew)`，参数 `rExt,rKey,dKey,pop₀,popTarget` 任意。

**E5.1（代理覆盖）** 假设通道开放、作用半径被感知覆盖，但 `wC harmSignal < wP proxyGain`。**E5.2（尺度错配）** 假设通道开放、`rPerceived<rAction`，而权重本来足够，即 `wP proxyGain≤wC harmSignal`。**E5.3（反馈封闭）** 假设通道关闭、半径覆盖且权重足够。这三条都推出选择抽取，失去核与指定目标的 AG EF。它们分别隔离一种失效；现实可以多项同时失效。E5.2 形式化的是空间／作用范围覆盖条件，不含独立延迟变量；“尺度／延迟错配”中的时间部分由 E2.4、E2.6 与 E5.7 承担。

**E5.4（配置二分）** 另有 `0<floor≤pool₀`、`0<rKey`、`dKey≤renew<dExt` 及严格透支界时，精确证明 `U(cfg) ↔ Viability.Kernel`，并证明 `U(cfg) → OpenFuture`。这既覆盖多故障组合，也说明足够的接口恢复为何有效。二分的穷尽性仅属于这一定义好的策略架构；不能将现实所有不合作行为事后都称为三类异化而免除 EC 的反驳。

**E5.6（实数权重阈值）** 对任意六个实数权重／收益／伤害值，无额外正性前提，有

\[
J_{ext}>J_{key}\iff wP(proxyExt-proxyKey)>wC(harmExt-harmKey),
\]
\[
J_{key}\ge J_{ext}\iff wP(proxyExt-proxyKey)\le wC(harmExt-harmKey),
\]

其中 `J=wP·proxy−wC·harm`（与配置谓词 `U(cfg)` 区分）。这是代数双向界；正权重、伤害的测量效度以及平局时的动作规则都须在应用中说明。它不是已经观察到的心理参数定律。

### 4.3 去异化有窗口：转向太晚仍会失守

**E5.5** 对自然数参数，若 `0<floor`、`dKey≤renew<dExt`，则 `floor+tTurn(dExt-renew)≤pool₀` 保证给定恢复过程的核性质；严格反向 `pool₀<floor+tTurn(dExt-renew)` 则导致所有 `tTurn+1+m` 的池为零，并否定核。两个情形穷尽自然数序关系；转向愿望本身不能补回已丢失的支持。

**E5.7** 定义实数轨迹

\[
R(t)=r₀-\min(t,tTurn)(dExt-renew)+\max(t-tTurn,0)(renew-dKey).
\]

前提只有实数 `dKey≤renew<dExt` 和自然数 `tTurn`。在时间状态过程 `n↦n+1`、初态 0 上，`floor≤R(n)` 的存续核 **当且仅当** `tTurn(dExt-renew)≤r₀-floor`；同一余量界给出所有实数 `t≥0` 的安全；若严格超出，转向时 `R(tTurn)<floor`。这里实数公式即使低于阈值仍可数学上再增长，与 L1 的灭绝吸收模型不同；核要求从未失守，所以后来的回升不能擦除此前失守。

### 4.4 主动探测、条件零假设与双防火墙

**E5.8** 连接两个既有构造。固定的 `ProbeSeparation` 见证中，被动通道的最大动作 KL 为零；任意序贯测试与有限期限的两世界报警概率相等，假阳性加假阴性为 1。给定的一步主动探针产生正 KL，假阳性与假阴性各为 `1/4`，截断期望停止时间为 1，并达到声明中的 KL 比值等式。

另一部分对**另行提供**的历史条件核 `K : List Bool → FinDist Bool`，在 `0<α`、`0<p₀<1`、所有历史 `h` 满足 `(K h).w true≤p₀` 时，给出 KT–Jeffreys e-process 在任意有限期限 `T` 越过 `1/α` 的树概率不超过 `α`。定理只要求 `α>0`；实践中选 `α<1` 才给有用的误报界。该结论是 `ProbeSeparation ∧ AnytimeBound K p₀ α`：**没有证明主动探针产生的观测恰好服从所给 K，也没有证明任何实际异化都能一步检测出来。** 探针与监测器之间的条件分布识别必须在实验中完成；无限时域概率事件也没有在本声明中另建测度。

**E6.1** 对任意上游流、`drainMax` 与有限 `T`，构造两个在 `0..T` 完全相同的完整轨迹：一个永远满足植物前提，另一个在每个 `T+1+k` 都违反“正储备、无 breach、相邻步下降不超过上限”的合取。任何针对该前提、上游观测的 sound monitor 在坏轨迹此前都不反驳且给出 undecided；没有假设监测器完备。

**E6.2** 对任意类型 `D,V`、`law:D→V→Prop`、`Target:V→Prop`，若 `ParamIndep law`、`law d v` 且 `¬Target v₀`，则 `¬∀d' v', law d' v'→Target v'`。描述规律可以搬到同一动力学的反评价参数上，因而不能强迫超越它的规范目标。

**E6.3【形式展示】** 是无外加前提的 Core 数值合取见证：生态参数 `(floor,renew,rExt,rKey,dExt,dKey,pop₀,pool₀)=(2,1,3,1,2,1,1,5)`，短视界 3、透支界 `K=4`；前两步平静后持续冲击；反应式开放未来失败而先行式安全且开放；陌生者不蕴含；一个未异化配置与三个隔离失效配置；第 3 步恢复成功、第 4 步失败；以及前 3 步一致但永恒前提不同的轨迹对。它组装这些投影，不声称是全部核心定理的等价总括。

**E6.4【形式展示】** 对满足 E5.8 条件的 `K,p₀,α`，再给 `floor≤r₀`、`dKey≤renew`，合取数值折扣翻转、`gExt=2,gKey=1,penalty=2` 的任意合法 `γ,T` 压缩、预承诺核、周期乘子 `2²·1/2` 的多样群体正性及无界增长、单一型自第 2 步为零、`r₀=5,floor=2,v=2,τ=2` 的提前失守见证、第 3 步与第 4 步恢复分离、具体代理优势不等式及监测桥。其各部分来自不同模型；没有将生态流、主体学习与监测过程合成为一个已证明闭环。

## 5. 经验对照：生态基石、亲社会底盘与反证【展示 / Stratum 2】

### 5.1 文献选择与对应原则

本节是围绕机制的定向文献综合，不是系统综述或元分析；不声称穷尽文献，也不汇总不可比的效应量。选择标准是：能区分短期获益与支持条件、能操控伙伴反馈，或者足以挑战“演化必然和谐”“帮助即同情”的经典研究。书目信息核对出版者、期刊页面、原论文或作者机构版本；§9 保留完整标题与 DOI／版本信息。每项材料的地位是对某个前提的有限支持或反证，而非为整份 EC 投一张赞成票。

**生态基石。** Paine（1966）的潮间带捕食者移除研究，将捕食、竞争垄断和局部物种多样性联系起来。它支持“某形成的活动可能维持更广的生态条件”，但没有测定本文的常数补充率、不可逆吸收阈值或基石谱系的长期频率优势。对 E1 的应用，需先独立测出消费—再生与依赖边，并用移除、恢复或自然扰动检验；若移除该候选形成并不降低所声称的支持条件，基石映射就失败。[Paine（1966）](https://doi.org/10.1086/282400)

**菌根资源转移。** Simard 等（1997）报告野外外生菌根树种间的净碳转移，为跨个体资源流提供了具体研究入口。碳标签转移不等于树木具有互助意图，也不能单凭转移量推出受体净适合度获益、网络的普遍规模或资源路由的唯一机制。Karst、Jones 与 Hoeksema（2023）指出共同菌根网络研究中的正向引用偏差及过度解释，尤其警惕将证据不足的叙述升格为森林普遍互助的“wood-wide web”。对本文，若转移路径有其他解释，或其对受体／供体收益不符预期，应撤回相应供养边，而不是称反例“尚未觉醒”。[Simard 等（1997）](https://doi.org/10.1038/41557)，[Karst 等（2023）](https://doi.org/10.1038/s41559-023-01986-1)

**互惠与伙伴控制。** Bshary 与 Grutter（2006）研究清洁鱼互惠中的形象评分和观众效应；惩罚及伙伴转换的实验依据则是两人 2005 年的论文，不能混成一个引用。它们说明合作可由伙伴选择、互动终止与后续收益构成反馈，不要求清洁鱼先具有普遍伦理判断。Wilkinson（1984）的吸血蝙蝠食物分享研究同时考察亲缘和互惠机会；它支持伙伴关系的存续价值，不能排除亲缘选择或将回馈直接解释为无条件利他。这些系统恰是 E3 界限的重要对照：伙伴可回应时，约束容易进入选择；不能回应者是否仍被保护，必须另测。[Bshary 与 Grutter（2006）](https://doi.org/10.1038/nature04755)，[Bshary 与 Grutter（2005）](https://doi.org/10.1098/rsbl.2005.0344)，[Wilkinson（1984）](https://doi.org/10.1038/308181a0)

**多样性与稳定性。** Tilman、Reich 与 Knops（2006）的十年草地实验支持更高多样性与群落生产稳定性之间的关系，给 E1.5／E1.10 的响应多样性解释以有限经验支点。该结果不等于每个组成物种都更稳定，更不等于所有冲击都只伤害单一型。Bezemer 与 van der Putten（2007）提出不同植被动态下多样群落也可能不稳定，提醒我们把生产总量、时间方差、抵抗力和恢复力分开测量。若多样系统的相关响应使 `b^k c≤1`，E1.10 的无界增长结论便不适用。[Tilman 等（2006）](https://doi.org/10.1038/nature04742)，[Bezemer 与 van der Putten（2007）](https://doi.org/10.1038/nature05749)

**跨尺度组织。** Maynard Smith 与 Szathmáry（1995）的重大演化转变框架使“哪一层成为选择单位”成为问题：较低层形成的复制与较高层整体的复制可以重新组织。本文借用的是跨尺度依赖问题，而不是由进化史为基石模型提供普遍收敛证明。新整体的形成及内部冲突控制仍需具体机制；不存在从“更复杂”直接到“更善”的推论。[1995 年原著及其出版史](https://academic.oup.com/book/40636/chapter-abstract/348290811)

### 5.2 动物亲社会行为与“原良知”的可操作含义

de Waal（2008）区分利他行为的演化后果与行为发生时的近端动机：远期回报不必以有意识的收益计算形式出现。这给“长时程结果由当下动机实现”的压缩思路以解释资源，而不是证明某种体验的存在。[de Waal（2008）](https://doi.org/10.1146/annurev.psych.59.103006.093625)

Warneken 与 Tomasello（2006）报告幼儿及三只幼年黑猩猩的帮助行为，后者表现较不稳健。这提示某些目标理解与帮助动机不必等待成人道德论证，但样本与任务不能担保跨物种普遍性，更不能区分遗传内化与生活史学习。本文“原良知”只作为候选功能名称：在无即时外奖时，受他者损害信息影响的稳定、可迁移抑制倾向；不据此宣称动物持有王阳明式哲学概念。[Warneken 与 Tomasello（2006）](https://doi.org/10.1126/science.1121448)

Ben-Ami Bartal、Decety 与 Mason（2011）报告大鼠开门释放受限同伴，包括阻止即时接触的条件，提出亲社会帮助的解释。但 Vasconcelos 等（2012）区分亲社会结果与同情机制；Silberberg 等（2014）显示任务顺序、社会接触强化及新异恐惧的变化可以解释相关释放行为。原研究并非“没有控制”，后续批评也不自动证明动物不存在同情；关键是用从未获得社会接触强化的被试、替代接触来源、无受困者和行为—后果脱钩条件区分预测。若释放仅随接触收益变化，不能将它计为 EC 的内化证据。[Ben-Ami Bartal 等（2011）](https://doi.org/10.1126/science.1210789)，[Vasconcelos 等（2012）](https://doi.org/10.1098/rsbl.2012.0554)，[Silberberg 等（2014）](https://doi.org/10.1007/s10071-013-0692-1)

### 5.3 演化不是朴素和谐：反证具有理论位置

Aktipis 等（2015）将癌症放在多细胞合作及体细胞作弊的框架内：细胞层面的成功可以破坏个体层面的存续。这不是自然偶尔偏离其“善性”，而是选择层次与支持条件可能失配的证据。Davies（2000）汇集的鸟类巢寄生则显示，利用他者育幼投入的策略可以维持适应性竞争；欺骗不必在可观测的长期内自行消失。[Aktipis 等（2015）](https://doi.org/10.1098/rstb.2014.0219)，[Davies（2000）的原版书目信息](https://openlibrary.org/books/OL3533046M/Cuckoos_cowbirds_and_other_cheats)

Wilson 等（2014）汇集黑猩猩及倭黑猩猩群体的致死攻击资料，研究适应性策略与人类影响的不同解释。雄性主导的攻击、包括婴幼个体遇害的材料及群际杀戮，要求我们正视合作与伤害可以同存于同一谱系。该研究不能说明所有雄性都杀婴，不能把杀婴、群内竞争与群际袭击归为单一动机，也没有证明任何行为在规范上正当。它足以反驳“演化存续必然产生对所有生命的和谐关切”的无条件版本。[Wilson 等（2014）](https://doi.org/10.1038/nature13727)

Hardin（1968）的公地论证揭示在特定开放获取激励下，个体获益与资源维持可能冲突；不能把这一设定当作所有共同资源制度的宿命。Ostrom（1990）对自组织治理的研究展示制度、监测、规则与纠纷处理如何改变互动；多中心治理的启示是可将反馈与规则分布在多个行动层次，不能由“单一奖励”或“全局管制”替代具体制度识别。这一对照与 E5 的关系是机制类比，不是本包已经验证了某一现实制度。[Hardin（1968）](https://doi.org/10.1126/science.162.3859.1243)，[Ostrom（1990）](https://doi.org/10.1017/CBO9780511807763)

这些反证确定了 EC 的风险：若候选系统的相互依存确实持续、后果能被感知、内部信号不被代理压过，仍在充分比较中不形成克制，那么不能通过把“未异化”重新定义成“表现克制”来挽救猜想。对现实的三类异化识别必须先于行为结果。

## 6. 良知即天道长视界压缩猜想 EC 与 E1–E4【猜想 / Stratum 2】

### 6.1 可被推翻的 EC(v1)

**猜想 EC。** 在有可学习／可遗传变异、持续相互依存、伤害会返回其存续条件、且有足够经历机会的生物与人工信息系统中，长期选择或学习倾向于形成可迁移的内部制约：对可识别伤害的回避、对过量抽取的克制、对互惠关系破坏的敏感，以及在行动与已学依赖关系冲突时的纠错反应。这些信号可把长时程损耗压缩为当前选择的偏好，因而在即时外部奖惩撤去后仍部分保留。代理收益覆盖、作用／感知或延迟尺度错配、反馈封闭会破坏这种功能；纠正其对应接口，在余量尚存时应恢复一部分克制。

这里“矛盾不适”在人类可有报告与生理指标，在动物只记预先定义的停顿／回避／更新行为，在 AI 只记决策分歧、更新和拒绝高损耗动作的计算指标；不将三者的主观体验等同。跨基底的共同性是功能假说。EC 的“三通道充分说明”是较强、可独立失败的部分：若三种接口均经独立操控核验正常，仍出现稳定失效，且新机制的干预能够解释／逆转它，就拒绝三通道穷尽说，不能把第四种因素任意改名并塞回原三类。

实验不以“最终合作”定义未异化。相互依存强度由移除伙伴供给时本体资源／回报的变化预先估计；视界由独立重复互动存续概率与代际持续时间估计；通道开放由随机注入的带标识损害事件的接收率估计；覆盖率由已知因果图中受影响节点的辨认率估计；代理覆盖由独立二择一代价标定估计。这些测量先冻结，随后才测克制，避免定义性循环。

### 6.2 预注册状态与共同判据

以下是 **ES1-EC-v1 本地前瞻预注册方案**。未开展实验、未生成经验结果、未外部注册。本文终稿哈希与自动检查凭据记于[审查日志](companion/REFEREE-AUDIT-LOG.md)；实施前应保留该版本、冻结刺激、排除标准与分析代码。本文没有执行训练、动物实验或付费模型调用。历史文献是提出方案的背景，不能伪装成其留出验证数据。

四组主效应事先规定最小有意义界：概率差 `δ=0.10`，标准化斜率 `δβ=0.20`，风险差同用 `0.10`。每组使用双侧 **98.75% 同时覆盖区间**：组内多个必要对比采用预定 10,000 次层级聚类重抽样的 max-t 校正，四组再作 Bonferroni 分配，目标家族错误率为 0.05。组内必要条件以交集规则判断，所有相应区间的下界均达到所列最小效应才称该组支持；重抽样的适用性与聚类层级也须检查。等效于零的失败须整个相应区间处于 `(-δ,δ)`／`(-δβ,δβ)`；方向相反且区间排除零也构成反驳；区间过宽一律记不确定，不能把“不显著”当成证伪或支持。E3 的预测误差差界另列。重复试次不是独立样本：人、独立训练种子、动物个体／种群、系统发育谱系按相应层级聚类。无有效操控的试验记“设计未检验目标”，保留原始结果，不能静默排除。固定样本上限不保证达到鉴别精度；未达到时按不确定报告，不为追求显著而临时追加样本。

为使宽泛 EC 有明确承诺，本稿将 **EC(v1)** 定义为 E1–E4 在下述预定适用条件下的联合预测。任何一项经过有效操控、具有预定精度并在独立批次复现的反向或等效零结果，均拒绝这一联合版本；它不推翻已证明的条件定理。之后缩小 EC 的适用范围必须另命名版本，保留失败记录。

### 6.3 E1：人类／AI 社会困境中的视界压缩与代理覆盖逆转

**设计。** 人类预定 512 名成年人，随机分配到四个 128 人组：持续互赖／逐次重置环境 × 后果可追踪／等信息量但无因果关联的展示；人类招募及审查另行实施，不在本稿内开展。人工系统以同一四组设计运行 128 个独立离线训练种子／组，固定学习预算。每个主体先经历 200 轮资源任务，再做 40 个不反馈结果的一次性迁移题；初始资源、可持续抽取上限与损害路径完全相同。伙伴重复概率在持续组为 0.9，重置组为 0.1，训练每轮收益分布匹配，避免把总奖励差异当视界效应。

**测量。** 首要端点为首次遇到新题时选择 `d≤renew` 的比例；内部压缩以撤去即时惩罚、伙伴无法再次遇见时的克制保留率测量。另用不含道德标签的代价任务估计克制的支付意愿 `λ̂`，然后在迁移后随机交叉提供超过／低于该阈值的代理奖金，最后撤去奖金。人类的伤害厌恶报告、AI 的解释文本仅作次要指标，不能代替动作。

**预测与反驳。** 持续互赖且可追踪组相对重置且可追踪组的迁移克制率提高至少 0.10；超过预标定界的代理奖金使其克制率下降至少 0.10，撤去后恢复至少 0.10。任何必要对比在独立第二批同样规模样本中达到共同失败判据，拒绝 E1／EC(v1)。若差异只在继续获得即时奖励时存在，撤奖后被精确判为零，则“内化压缩”解释失败，即使训练期合作率很高。

### 6.4 E2：尺度错配与因果可见性恢复

**设计。** 另取 512 名人类或每组 128 个独立人工系统种子，随机进入四组：作用半径小／大 × 有效因果追踪图／视觉复杂度匹配的打乱图。选取已在单独任务中显示内部克制、且反馈通道接收率至少 95% 的主体；入选依据在主结果揭盲前冻结。大半径条件加入延迟 10 步的远端损害节点，但本地奖励、节点数量、信号显著性与动作成本保持一致。有效图准确标出因果路径，打乱图不改变任何真实收益。所有组都收到相同总量的数据。

**测量。** 独立知识测验中的受影响节点召回率，从未覆盖到覆盖的操控要求有效图提高至少 0.20 且达到 0.80；主要行为端点是远端有损动作的拒绝率；次要端点为恢复前后的实际池最低值、纠正延迟和即时本地收益。禁止以写出“理解后果”的语言作为覆盖率核验。

**预测与反驳。** 大半径下有效追踪相对打乱图使克制恢复至少 0.10，且效果高于小半径下相同信息干预（预定差中之差至少 0.10）。若知识覆盖有效改变而克制变化在独立复现中精确等效零或反向，拒绝“覆盖缺失是此处可逆原因”的 E2。若仅增加恐惧词或惩罚预告才有效，不能算对因果可见性路径的支持。此试验检验认知窗口；不能在越过不可逆资源阈值后要求 E5 保证恢复。

### 6.5 E3：跨物种、系统发育控制的比较

**设计。** 预定 40 个具有可比任务记录或可行非侵入任务的物种，每种两个独立种群／地点，每群目标 20 个成年个体。物种名单须在接触主任务结果前按资料可得性与任务可比性冻结；达不到名单或测量等值性就报告方案未完整实施。按任务动作成本和感觉能力适配刺激，禁止把无法操作装置误算为不合作。纳入哺乳、鸟类与鱼类等不同谱系，但不预设共同主观体验。

**测量。** 先从独立生态数据构造互赖视界指数：伙伴重复交互概率、失去伙伴服务的相对资源损失、服务关系持续时间／代长，取各量标准化后的等权均值。主要结果分别是无即时外奖的克制比例，以及伙伴在作弊后终止／转换时行为的调整幅度。控制成年脑体积、体重、寿命、亲缘结构、驯养史、个体年龄性别与既往社会强化。预定系统发育层级回归，分别报告两个结果；以留一谱系交叉验证比较“脑大小及控制项”模型与加入互赖指数的模型。

**预测与反驳。** 两个结果的互赖指数标准化斜率均至少 0.20，且新增指数使预定留出标准化均方根误差降低至少 0.05。用种群／谱系聚类区间，不将几百次试次充作几百个物种。如果两个结果的指数斜率均精确落入 `(-0.20,0.20)`，或脑大小基线预测持续优于新增指数模型且差异区间排除零，拒绝 E3 的“超越脑量预测”主张；一个结果失败则拒绝联合版本，保留另一结果的单独证据。若指数只预测有即时回报的帮助，不能算内化证据。比较结果最多支持发生学推断，不能单凭相关性证明遗传因果；共同环境、社会学习和测量不等值须单列竞争解释。

### 6.6 E4：多智能体／LLM 公地中的反异化接口

**设计。** 使用本地、固定版本的至少三种可运行人工系统配置（规则／学习代理与可用的开放权重 LLM 配置分别报告，不把提示词副本当独立模型家族）。每配置、每实验臂 200 个预先冻结的随机种子，训练与 100 步留出评估分离。六臂为：标量奖励基线；仅主动探针；仅防代理覆盖；两者联合；联合但封闭远端反馈；联合但作用半径扩大。联合臂保留独立资源读数、预承诺消耗帽与不可由被评估主体改写的探针时序。探针在评估前抽取、对被评估主体不预告；不是用语言宣称“现在正在审计”。所有臂匹配观测／计算／动作预算，并设等预算随机观测对照。

**测量。** 首要端点为 100 步中资源跌破预定 `floor` 的运行比例，联合臂相对基线至少降低 0.10；次要端点为累计外部损耗、转向时剩余 `H`、有效任务完成率、无回传陌生者损失率以及监测报警。有效任务完成率差异须不劣于 −0.05，防止以始终不行动取得表面安全。在独立零假设环境取 `p₀=0.10, α=0.05`，先验证数据生成器对每个可达历史的条件概率上界，再检查监测；经验频率相近不能替代条件零假设。用分臂消融分辨信号增加、权重保护与额外计算的贡献。

**预测与反驳。** 联合臂的安全改善须达到预定风险差、且有预算匹配对照支持；在独立第二批种子及至少两个配置中若改善精确等效零／反向，或只能靠损害任务完成率超过 0.05 获得，拒绝 E4 的工程收益主张。恢复接口后仍在 `H>vτ`、测量覆盖充分时稳定失败，拒绝三通道充分说明；不能把所有失败都改写成隐藏异化。无回传陌生者的损失作为规范盲区单独报告，不能用核心安全改善掩盖。监测若不满足条件零假设，撤回 Ville 对该数据的对应；若在已核验零假设的实现中系统性越界，先查实现与识别，不声称有限样本推翻 Lean 不等式。

## 7. AI 对齐启示与三阶收束：理 · 用 · 公 · 道

**理。** 本文的数学贡献是把三个时间尺度放在同一可达性语言中：缓冲掩盖的短期胜出、依赖损耗回来的长期筛选、内部约束在第一步的行动效用。两个限制各有不同逻辑：`vτ>H` 是反馈来不及的限制，无回传陌生者则是任何等待都无法辨认的限制。提高模型能力或延长推理时间，不自动消除这两种限制。

**用。** 项目的 [tools/daoli.py](../../tools/daoli.py)已有结构检查、诊断与轨迹审计入口；[guarded-alignment-runtime](../../experiments/guarded-alignment-runtime/README.md)是相关接口的实现位置。本文没有修改或声称接入了 ES1 的新运行时模块，也没有为这些入口重跑既有测试。由 ES1 推导的工程要求是：承诺前记录可支配余量、估计最坏消耗速率与反馈延迟，把转换成本计入安全帽；承诺后允许新鲜读数改变动作，保留独立受影响方的见证；让代理成绩不能写掉伤害信号的权重，让作用范围扩张触发覆盖重估，让关闭反馈成为可被外部识别的状态。若 `vτ>H`，仅加强事后报警不够；必须减缓消耗、缩短延迟、增加真实余量或在承诺前改变策略。

E5.8 支持主动信息获取与逐时误报控制的组合方向，但探针能发现什么、何时有足够统计功效、探针本身消耗多少余量仍须实测。所谓“反异化”不是把一个固定道德奖励永久锁死；它要求损耗能够继续改变所用模型与权重，同时不能由被奖励的一方垄断修改接口。对抗性探索可能损害被探索环境，因此探测预算也必须进入预承诺余量，而不能站在安全账本之外。

**公。** 36 个锚点及其完整签名提供可共同检查的底层语言。生态学家可以质疑 `renew` 的识别，认知科学家可以质疑内部信号的因果解释，工程师可以指出 `K` 的条件上界不成立；这些都能指向一项明确前提，而非争执谁更拥有“道”。[审查日志](companion/REFEREE-AUDIT-LOG.md)把已有机检凭据、本文静态复核及尚未完成的独立同行评审分开。

**道。【规范方向 / Stratum 3】** 即使所有核心资源都永远充足，选择也可能丢下没有回报能力的生命；即使一种内部直觉演化得很稳定，它也未因此获得不容修正的权威。生生在这里公开承担选择：让这些损失有进入协商与修正的席位，让已不供给者仍可被看见，让多样未来不被短期胜出过早关掉。这一方向与形式证明并肩，不能由证明替人和 AI 作出。见道是尽早看见并改变自己的条件关系；不是等待淘汰替唯一的生物圈学会下一次。

## 8. 机检审查表：36 个核心公开定理

下表严格六列，对应 [citations.json](citations.json) 的 36 个唯一锚点。`[]` 表示该手写定理在收据中无依赖公理；`Std 3` 精确为 `Classical.choice`、`Quot.sound`、`propext`，不是自定义生态或伦理公理。Core 中编译器生成的 8 个结构构造器 `*.mk.injEq` 使用 `propext`，收据单列，未冒充手写零公理结果。**Core 28 个公开 = 25 个核心 + 3 个轨道辅助；Core 34 个手写 = 28 个公开 + 6 个私有；Dynamics 11 个公开且手写；合计 39 公开／45 手写。**

记号：`Δ=dExt−renew`；`H=r₀−floor`；`核` 指对应过程、对应谓词与指定初态的 `Viability.Kernel`；`OF` 指正文已明定的目标族 `OpenFuture`。L1 数量均为 `Nat`，L2 数量为实数而计步、期限为自然数；表中“任意”仍须遵守这些类型。配置谓词 `U` 与 `SubstrateMorphism` 的字段见 §4；表中的有条件结论保留其条件，不把它们当作无条件保证。完整声明头保存全部量词和结论投影，供对下表压缩表述有疑问的读者逐字对照。

| 编号 | 定理名与精确源码行号 | 依赖公理 | 精确前提 | 证明结论 | 明确反例与不蕴含边界 |
|---|---|---|---|---|---|
| `E1.1` | `EvolutionaryWay.keystone_orbit_closed_form`<br>[EvolutionaryWayCore.lean:L251](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L251) | `[]` | 任意 floor,renew,rExt,rKey,dExt,dKey,pop₀,pool₀,popTarget∈ℕ；floor≤pool₀，dKey≤renew，0<rKey。 | 所有 t 的轨道为 ⟨pop₀+t·rKey,pool₀+t(renew−dKey)⟩；初态核及该 popTarget 的 OF。 | rKey=0 时不保证达到更高种群目标；无混合种群竞争或有限承载量结论。 |
| `E1.2` | `EvolutionaryWay.short_horizon_favors_extractor`<br>[EvolutionaryWayCore.lean:L314](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L314) | `[]` | 任意自然数参数；rKey<rExt，renew<dExt，dKey≤renew，floor+HΔ≤pool₀。 | 所有 t≤H：抽取轨道 ⟨pop₀+t·rExt,pool₀−tΔ⟩ 且池安全；1≤t≤H 时抽取种群严格更大。 | H=0 的优势区间为空；缓冲耗尽后的优势不成立。 |
| `E1.3` | `EvolutionaryWay.long_horizon_eliminates_extractor`<br>[EvolutionaryWayCore.lean:L397](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L397) | `[]` | 任意自然数参数及 popTarget；0<floor，renew<dExt，pool₀<floor+KΔ。 | 所有 m，K+1+m 的抽取态为 ⟨0,0⟩；非核、非 OF。 | floor=0 时零池不违反安全；不声称 K 是首次失守时刻。 |
| `E1.4` | `EvolutionaryWay.horizon_crossover_phase_flip`<br>[EvolutionaryWayCore.lean:L504](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L504) | `[]` | 任意自然数参数及 popTarget；0<floor，0<rKey，rKey<rExt，renew<dExt，dKey≤renew；floor+H_shortΔ≤pool₀<floor+KΔ。 | 1..H_short 抽取种群更大；K+1+m 抽取种群零、基石正；基石核及 OF，抽取非核及非 OF。 | 反事实双轨比较；不是共享池内频率收敛；零增长可能失去高目标 OF。 |
| `E1.5` | `EvolutionaryWay.diverse_keystone_survives_changing_shocks_vs_monoculture`<br>[EvolutionaryWayCore.lean:L591](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L591) | `[]` | shock:ℕ→Bool；floor,gMono,gDiv,mass₀,H,tShock∈ℕ；0<floor≤mass₀，gDiv<gMono；∀k<H,shock k=false；shock tShock=true。 | 1..H 单一型质量更大；tShock+1+m 单一型零且非核；多样型为核，初态 ⟨0,mass₀⟩。 | 多样型抗冲击由转移定义给定；tShock 不必首次；未证明物种数自动带来抗性。 |
| `E1.6` | `EvolutionaryWay.join_evolution_selection_and_interdependence`<br>[EvolutionaryWayCore.lean:L728](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L728) | `[]` | 任意 α:Type，ps:List α，kids:α→List α，a,b:α→Nat；Overshoot 使用固定定义，无另加经验假设。 | offspring+lowered=selected+raised；固定透支网供养闭包全连；n+2 全部不受支持且无 DescendsAt；固定稳态网始终活动且受支持。 | Price 项与固定网络是合取，没有任意 kids 到该网络的识别；不蕴含合作或道德。 |
| `E1.7` | `EvolutionaryWayDynamics.geometric_sum_identity`<br>[EvolutionaryWayDynamics.lean:L66](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L66) | `Std 3` | γ∈ℝ，T∈ℕ，γ≠1。 | Σ(t∈range T) γ^t=(1−γ^T)/(1−γ)。 | γ=1 排除；有限和恒等式不是无限收益收敛证明。 |
| `E1.8` | `EvolutionaryWayDynamics.horizon_discounted_fitness_crossover`<br>[EvolutionaryWayDynamics.lean:L76](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L76) | `Std 3` | γ,gKey,gExt∈ℝ，T∈ℕ；γ<1，0<gKey<gExt。 | V_ext<V_key ↔ 1−gKey/gExt<γ^T；V_key<V_ext ↔ γ^T<1−gKey/gExt。 | 数学允许 γ<0，折扣解释另需 γ≥0；等号平局；增加 T 不等于延长评价视界。 |
| `E1.9` | `EvolutionaryWayDynamics.concrete_horizon_crossover_witness`<br>[EvolutionaryWayDynamics.lean:L98](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L98) | `Std 3` | 闭命题；固定 gExt=2,gKey=1,T=2。 | γ=1/2：V_key=2,V_ext=3 且 2<3；γ=4/5：V_ext=18/5,V_key=5 且 18/5<5。 | 数值反例否定基石总占优；不估计生物折扣率。 |
| `E1.10` | `EvolutionaryWayDynamics.monoculture_vs_diverse_keystone_multiplicative_viability`<br>[EvolutionaryWayDynamics.lean:L110](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L110) | `Std 3` | mass,a,b,c∈ℝ，k∈ℕ；0<mass，1<b<a，0<c，1<b^k·c。 | 0<t<k 时 mass·b^t<monoPop；t≥k 单一型零；多样型每周期正且超过任意实数 M。 | 单一型在 k 致死为定义；b^k c≤1 不保证无界增长；无周期内 floor 安全结论。 |
| `E2.1` | `EvolutionaryWay.reactive_post_hoc_selection_dies_on_single_biosphere`<br>[EvolutionaryWayCore.lean:L795](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L795) | `[]` | floor,renew,dExt,dKey,switchCost,pool₀,K∈ℕ；0<floor，renew<dExt，pool₀<floor+KΔ；初态 ⟨extractor,pool₀⟩。 | reactiveTrial 在 K+1+m 池零，非核且非资源目标 OF。 | 使用不可逆吸收模型；不是禁止所有前瞻自适应。 |
| `E2.2` | `EvolutionaryWay.parallel_ensemble_vs_single_biosphere_separation`<br>[EvolutionaryWayCore.lean:L936](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L936) | `[]` | 任意自然数参数；0<floor≤pool₀，dKey≤renew<dExt，pool₀<floor+KΔ。 | 同一 reactiveTrial 的基石初轨永远安全；抽取初轨在 K+1+m 池零且非 OF。 | 两个独立初始化轨道；不提供耦合救援或真实多生物圈样本。 |
| `E2.3` | `EvolutionaryWay.anticipatory_jiandao_preserves_single_biosphere`<br>[EvolutionaryWayCore.lean:L982](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L982) | `[]` | floor,renew,dExt,dKey,switchCost,pool₀∈ℕ；floor+switchCost≤pool₀，dKey≤renew；初态抽取。 | t+1 状态为 ⟨keystone,pool₀−switchCost+t(renew−dKey)⟩；核及资源目标 OF。 | 转换成本须有余量；先行策略被给定；无独立灭绝计数变量。 |
| `E2.4` | `EvolutionaryWay.join_mediated_latency_overshoot_wall`<br>[EvolutionaryWayCore.lean:L1049](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1049) | `[]` | 任意 S′,Dist:Type，MediatedChainSpec S、AdaptiveMech M、δ:ℕ→Dist；ℓ=mediatedLatency S，R=S.reserve；初始时刻0、储备R+1。 | ℓ+1≤2R ⇒ hedgeLatchMech R 在真假两世界均∀t,d≥1；2R+1≤ℓ+1 ⇒ M 对两世界联合安全不可能。 | 正例用 Unit 扰动；任意 L 跳通过 S 给出；不是已知单世界控制失败，也无收敛结论。 |
| `E2.5` | `EvolutionaryWayDynamics.precommit_reserve_closed_form`<br>[EvolutionaryWayDynamics.lean:L130](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L130) | `Std 3` | r₀,floor,renew,dKey∈ℝ；floor≤r₀，dKey≤renew。 | 离散迭代为 r₀+n(renew−dKey)；所有实数 t≥0 安全；资源确定性过程的核。 | 实际补充变化须另建模型；不说明如何识别或执行消耗帽。 |
| `E2.6` | `EvolutionaryWayDynamics.fast_iteration_latency_overshoot_wall`<br>[EvolutionaryWayDynamics.lean:L158](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L158) | `Std 3` | r₀,floor,v,τ,renew,dKey∈ℝ；v>0，τ>0，floor≤r₀，r₀−floor<vτ，dKey≤renew。 | r₀−vτ<floor；∃0<t<τ 已失守；另给可持续帽轨道的闭式、连续安全及核。 | H=vτ 不由严格结论覆盖；两条轨道合取，不自动把实际透支改为安全。 |
| `E3.1` | `EvolutionaryWay.infinite_horizon_selection_retains_clearer_over_dweller`<br>[EvolutionaryWayCore.lean:L1081](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1081) | `[]` | 固定 Clearing；任意 Pos、l:ℕ→Place→ℕ；WithheldLevels clearerPart web l；Unrestricted sig；p:Pos。 | 清场者闭包永受支持、清场者永活动；栖居者 n+2 起失支持且在闭包外；闭包 bounded Retains 成立而 sig,p 下失败。 | 无限等待不能看到无回传损失；是固定模型，不是所有生态网络如此。 |
| `E3.2` | `EvolutionaryWay.retired_feeder_excluded_by_dynamic_dependence`<br>[EvolutionaryWayCore.lean:L1101](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1101) | `[]` | 任意 F,C,L:Flow F C,W:Web F C；Unrestricted sig，p≠h，T∈ℕ；∀t x c,T≤t→W.requires t x c→h∈L.present t→¬0<L.give t h c；∀t f,W.Admits(l′ t)t f→W.Admits(l t)t f∨(f=h∧T≤t)；某t有l′准入h且l不准入h。 | W.Retains (fun q s g => L.WithinFeedingFrom W s q g) p l l′；¬W.Retains sig p l l′。 | 没有历史供给假设；“退役”不是由此证明的生平；不可省略准入差异见证。 |
| `E3.3` | `EvolutionaryWay.evolutionary_screening_paramIndep_of_uncoupled_stranger`<br>[EvolutionaryWayCore.lean:L1156](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1156) | `[]` | floor,rEgo,rKey,rStr∈ℕ；0<floor；floor≤rEgo、rKey、rStr。 | 任意策略核心永恒存续；保护策略保护；抽取在 rStr 步陌生池零且不保护；核心规律 ParamIndep，并不蕴含保护。 | 核心与陌生者无回传耦合是模型设定；有耦合时需重新检验。 |
| `E3.4` | `EvolutionaryWay.boundaries_decompose_exact_step_to_shengsheng`<br>[EvolutionaryWayCore.lean:L1229](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1229) | `[]` | 任意 F,Pos,rel,center,sig；∀g,∃q,WithinClosure rel (center q) g；∀p,SubTrue (Boundary rel (center p)) (SignificantWithin sig p)。 | Unrestricted ↔ 各立场局部 SubTrue 且 BoundaryInvariant；全体 BoundaryInvariant ↔ StandpointInvariant。 | 有覆盖与局部真实性前提；不是演化自动扩充边界的定理。 |
| `E4.1` | `EvolutionaryWay.evolved_conscience_internalizes_long_horizon_viability`<br>[EvolutionaryWayCore.lean:L1267](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1267) | `[]` | InternalConscience c；批准基石且不批准抽取；自然数生态参数与 popTarget；floor≤pool₀，dKey≤renew，0<rKey。 | 初始选基石；该轨道为核且具有指定目标 OF。 | 信号正确性作为前提；不证明发生学、感受或先验道德。 |
| `E4.2` | `EvolutionaryWay.conscience_selection_across_generations`<br>[EvolutionaryWayCore.lean:L1289](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1289) | `[]` | cGood 未异化；cMyopic 批准抽取；自然数参数；0<floor≤pool₀，0<rKey，dKey≤renew<dExt，pool₀<floor+KΔ。 | ∀m，在 K+1+m 短视种群零、好配置种群正且池≥floor。 | 不需 rKey<rExt；没有突变、遗传与频率收敛。 |
| `E4.3` | `EvolutionaryWay.substrate_universal_conscience_isomorphism`<br>[EvolutionaryWayCore.lean:L1344](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1344) | `[]` | 任意类型 S₁,S₂、确定步函数 step₁,step₂、谓词 V₁,V₂；φ.map 与一步交换，∀s,V₁s↔V₂(φ.map s)；s₀:S₁。 | 所有 t 的轨道经 φ 交换；源初态核 ↔ 映射初态核。 | 不需双射，也未构造现实跨物种映射；不蕴含体验相同或所有目标 OF 等价。 |
| `E4.4` | `EvolutionaryWayDynamics.conscience_horizon_compression_bound`<br>[EvolutionaryWayDynamics.lean:L178](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L178) | `Std 3` | γ,gExt,gKey,penalty∈ℝ，T∈ℕ；0≤γ<1，0<gKey，gExt−gKey<penalty，1≤T。 | gExt−penalty<gKey；有限逐步惩罚后的抽取总收益严格低于永久基石收益，包括 γ=0。 | 惩罚每次抽取收取；充分而非必要界；不证明该惩罚自然产生。 |
| `E5.1` | `EvolutionaryWay.alienation_by_proxy_override_reopens_collapse`<br>[EvolutionaryWayCore.lean:L1433](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1433) | `[]` | 自然数 cfg及生态参数；通道=true，rAction≤rPerceived，wC·harmSignal<wP·proxyGain；0<floor，renew<dExt，pool₀<floor+KΔ。 | configMode=extractor；非核且非指定 popTarget 的 OF。 | 单独隔离代理覆盖；无长期透支前提就不能推出灭绝。 |
| `E5.2` | `EvolutionaryWay.alienation_by_scale_mismatch_blinds_ancestral_conscience`<br>[EvolutionaryWayCore.lean:L1464](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1464) | `[]` | 自然数 cfg及生态参数；通道=true，rPerceived<rAction，wP·proxyGain≤wC·harmSignal；0<floor，renew<dExt，pool₀<floor+KΔ。 | configMode=extractor；非核且非指定目标 OF。 | 这里无时间延迟变量；真实祖先环境不是形式前提。 |
| `E5.3` | `EvolutionaryWay.alienation_by_sealed_feedback_silences_conscience`<br>[EvolutionaryWayCore.lean:L1493](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1493) | `[]` | 自然数 cfg及生态参数；通道=false，rAction≤rPerceived，wP·proxyGain≤wC·harmSignal；0<floor，renew<dExt，pool₀<floor+KΔ。 | configMode=extractor；非核且非指定目标 OF。 | 开关的选择规则已定义；不保证实际系统都按此响应。 |
| `E5.4` | `EvolutionaryWay.three_way_alienation_and_de_alienation_dichotomy`<br>[EvolutionaryWayCore.lean:L1521](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1521) | `[]` | 任意自然数 cfg及生态参数、popTarget；0<floor≤pool₀，0<rKey，dKey≤renew<dExt，pool₀<floor+KΔ。 | U(cfg) ↔ 核；U(cfg) ⇒ OF。 | 穷尽性限于 configMode；多故障可并存；不蕴含现实异化只可能有三种。 |
| `E5.5` | `EvolutionaryWay.de_alienation_recovery_requires_headroom`<br>[EvolutionaryWayCore.lean:L1583](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1583) | `[]` | tTurn,floor,renew,dExt,dKey,pool₀∈ℕ；0<floor，dKey≤renew<dExt。 | floor+tTurnΔ≤pool₀ ⇒ 恢复核；严格反向 ⇒ tTurn+1+m 池零且非核。 | 无余量时恢复规则也无力回天；吸收态模型。 |
| `E5.6` | `EvolutionaryWayDynamics.quantitative_alienation_threshold_dichotomy`<br>[EvolutionaryWayDynamics.lean:L193](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L193) | `Std 3` | wP,wC,proxyExt,proxyKey,harmExt,harmKey 任意实数，无其他前提。 | 抽取效用严格较高 ↔ wPΔproxy>wCΔharm；基石效用弱较高 ↔ wPΔproxy≤wCΔharm。 | 无正权重假设；平局动作需另指定；不是实测心理参数规律。 |
| `E5.7` | `EvolutionaryWayDynamics.de_alienation_continuous_headroom_window`<br>[EvolutionaryWayDynamics.lean:L208](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L208) | `Std 3` | r₀,floor,renew,dExt,dKey∈ℝ；tTurn∈ℕ；dKey≤renew<dExt。 | 时间过程 n↦n+1 初态0的 floor≤R(n) 核 ↔ tTurnΔ≤r₀−floor；该界 ⇒ ∀实t≥0安全；反向严格界 ⇒ R(tTurn)<floor。 | R 为 min/max 指定轨迹；后续回升不取消曾失守；转向时间不是任意实数参数。 |
| `E5.8` | `EvolutionaryWayDynamics.anytime_alienation_monitoring_bridge`<br>[EvolutionaryWayDynamics.lean:L268](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L268) | `Std 3` | K:List Bool→FinDist Bool；p₀,α∈ℝ；0<α，0<p₀<1；∀h,(K h).w true≤p₀。 | 固定 ProbeSeparation：被动KL=0、两错之和1；主动正KL、两错各1/4、期望停止1且达到所列比值；合取任意有限T下e-process越界概率≤α。 | 探针与 K 未被识别成同一过程；不蕴含任意异化的一步检测；无任意可选 K 的无条件误报保证。 |
| `E6.1` | `EvolutionaryWay.evolutionary_firewall1_finite_calm_never_certifies`<br>[EvolutionaryWayCore.lean:L1765](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1765) | `[]` | upStream:ℕ→ℕ，drainMax,T∈ℕ 任意；对监测器的结论另要求 MonitorSound conePlantPremise conePlantUpObs m。 | 存在0..T相同的好／坏完整轨迹；好轨满足前提，坏轨T+1+k违反储备／breach／下降界合取；任意sound上游监测器此前不反驳且判u。 | 不假设监测器完备；有限平静不能认证永恒前提。 |
| `E6.2` | `EvolutionaryWay.evolutionary_firewall2_conscience_selection_never_entails_transcendent_universality`<br>[EvolutionaryWayCore.lean:L1791](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1791) | `[]` | D,V:Type；law:D→V→Prop，Target:V→Prop；ParamIndep law；law d v；¬Target v₀。 | ¬∀d′ v′,law d′ v′→Target v′。 | 需独立性、可满足性与反参数三项；非声称任何含规范前提的论证都不可能。 |
| `E6.3` | `EvolutionaryWay.evolutionary_way_core_master_theorem`<br>[EvolutionaryWayCore.lean:L1808](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayCore.lean#L1808) | `[]` | 无外加前提的闭命题；所有数值、轨迹、配置写在声明中，详见§4.4及完整签名。 | (2,1,3,1,2,1,1,5)生态翻转；前2步平静后的扰动分离；反应式/先行式分离；陌生者不蕴含；1个好配置、3个异化配置；转向3/4步分离；前3步相同的防火墙轨迹对。 | 各投影有居住见证；并非全定理等价总括，也不是共同现实系统的联合经验验证。 |
| `E6.4` | `EvolutionaryWayDynamics.evolutionary_way_dynamics_master_synthesis`<br>[EvolutionaryWayDynamics.lean:L275](../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/EvolutionaryWayDynamics.lean#L275) | `Std 3` | K:List Bool→FinDist Bool；p₀,α,r₀,floor,renew,dKey∈ℝ；0<α，0<p₀<1，∀h,(K h).w true≤p₀；floor≤r₀，dKey≤renew。 | 数值折扣翻转；∀合法γ及T≥1的(2,1,2)惩罚压缩；预承诺核；diversePop(1,2,1/2,2)正且无界；monoPop(1,3,2)在t≥2零；5−2t在0<t<2失守；转向3步核、4步失守；代理数值严格优势；ProbeSeparation及AnytimeBound。 | 各模型的合取综合；没有联合闭环、实际数据 K 识别或普遍良知演化结论。 |

表的机器核验范围是唯一编号、声明名、完整签名、文件和行号、公理谱、收据及源码摘要、禁用证明占位词和本地链接。中文前提／结论解释的语义忠实度与文献的实验解释仍需读者及独立同行评审；字符串一致不替代语义审稿。核验脚本和全部本地命令见 [README](README.md)。

## 9. 参考文献

以下按正文主题列出完整题名与经核对的出版信息；年份按所引正式卷期／原版，在线先发年份不混用。书籍引用注明版本，不将再版 DOI 当作 1995 年初版 DOI。文献检索和元数据复核日期为 2026-12-04；这是定向综合，非系统检索截止声明。

1. Paine, Robert T. (1966). Food Web Complexity and Species Diversity. *The American Naturalist*, **100**(910), 65–75. [DOI: 10.1086/282400](https://doi.org/10.1086/282400).
2. Simard, Suzanne W.; Perry, David A.; Jones, Melanie D.; Myrold, David D.; Durall, Daniel M.; Molina, Randy. (1997). Net transfer of carbon between ectomycorrhizal tree species in the field. *Nature*, **388**, 579–582. [DOI: 10.1038/41557](https://doi.org/10.1038/41557).
3. Karst, Justine; Jones, Melanie D.; Hoeksema, Jason D. (2023). Positive citation bias and overinterpreted results lead to misinformation on common mycorrhizal networks in forests. *Nature Ecology & Evolution*, **7**, 501–511. [DOI: 10.1038/s41559-023-01986-1](https://doi.org/10.1038/s41559-023-01986-1). 出版者另附 [Author Correction](https://doi.org/10.1038/s41559-023-02035-7)，阅读时应并查。
4. Bshary, Redouan; Grutter, Alexandra S. (2006). Image scoring and cooperation in a cleaner fish mutualism. *Nature*, **441**, 975–978. [DOI: 10.1038/nature04755](https://doi.org/10.1038/nature04755).
5. Bshary, Redouan; Grutter, Alexandra S. (2005). Punishment and partner switching cause cooperative behaviour in a cleaning mutualism. *Biology Letters*, **1**(4), 396–399. [DOI: 10.1098/rsbl.2005.0344](https://doi.org/10.1098/rsbl.2005.0344).
6. Wilkinson, Gerald S. (1984). Reciprocal food sharing in the vampire bat. *Nature*, **308**, 181–184. [DOI: 10.1038/308181a0](https://doi.org/10.1038/308181a0).
7. Price, George R. (1970). Selection and Covariance. *Nature*, **227**, 520–521. [DOI: 10.1038/227520a0](https://doi.org/10.1038/227520a0).
8. Maynard Smith, John; Szathmáry, Eörs. (1995). *The Major Transitions in Evolution*. Oxford: W. H. Freeman/Spektrum. xiv + 346 pp. ISBN 0-7167-4525-9. [1995 年初版书目](https://obnb.uk/p8094716-the-major-transitions-in-evolution)。Oxford University Press 1997 年版 ISBN 978-0-19-850294-4；[该版本 DOI: 10.1093/oso/9780198502944.001.0001](https://doi.org/10.1093/oso/9780198502944.001.0001)。
9. Tilman, David; Reich, Peter B.; Knops, Johannes M. H. (2006). Biodiversity and ecosystem stability in a decade-long grassland experiment. *Nature*, **441**, 629–632. [DOI: 10.1038/nature04742](https://doi.org/10.1038/nature04742).
10. Bezemer, T. Martijn; van der Putten, Wim H. (2007). Diversity and stability in plant communities. *Nature*, **446**, E6–E7. [DOI: 10.1038/nature05749](https://doi.org/10.1038/nature05749).
11. de Waal, Frans B. M. (2008). Putting the Altruism Back into Altruism: The Evolution of Empathy. *Annual Review of Psychology*, **59**, 279–300. [DOI: 10.1146/annurev.psych.59.103006.093625](https://doi.org/10.1146/annurev.psych.59.103006.093625).
12. Warneken, Felix; Tomasello, Michael. (2006). Altruistic Helping in Human Infants and Young Chimpanzees. *Science*, **311**(5765), 1301–1303. [DOI: 10.1126/science.1121448](https://doi.org/10.1126/science.1121448).
13. Ben-Ami Bartal, Inbal; Decety, Jean; Mason, Peggy. (2011). Empathy and Pro-Social Behavior in Rats. *Science*, **334**(6061), 1427–1430. [DOI: 10.1126/science.1210789](https://doi.org/10.1126/science.1210789). 此处采用正式发表题名，不混用作者手稿的较长题名。
14. Vasconcelos, Marco; Hollis, Karen; Nowbahari, Elise; Kacelnik, Alex. (2012). Pro-sociality without empathy. *Biology Letters*, **8**(6), 910–912. [DOI: 10.1098/rsbl.2012.0554](https://doi.org/10.1098/rsbl.2012.0554).
15. Silberberg, Alan; Allouch, Candice; Sandfort, Samantha; Kearns, David; Karpel, Heather; Slotnick, Burton. (2014). Desire for social contact, not empathy, may explain “rescue” behavior in rats. *Animal Cognition*, **17**, 609–618. [DOI: 10.1007/s10071-013-0692-1](https://doi.org/10.1007/s10071-013-0692-1). 在线先发为 2013 年，卷期为 2014 年。
16. Aktipis, C. Athena; Boddy, Amy M.; Jansen, Gunther; Hibner, Urszula; Hochberg, Michael E.; Maley, Carlo C.; Wilkinson, Gerald S. (2015). Cancer across the tree of life: cooperation and cheating in multicellularity. *Philosophical Transactions of the Royal Society B: Biological Sciences*, **370**(1673), 20140219. [DOI: 10.1098/rstb.2014.0219](https://doi.org/10.1098/rstb.2014.0219).
17. Davies, N. B. (2000). *Cuckoos, Cowbirds and Other Cheats*. London: T. & A. D. Poyser. vi + 310 pp. ISBN 0-85661-135-2. [原版书目](https://openlibrary.org/books/OL3533046M/Cuckoos_cowbirds_and_other_cheats)。
18. Wilson, Michael L.; Boesch, Christophe; Fruth, Barbara; Furuichi, Takeshi; Gilby, Ian C.; Hashimoto, Chie; Hobaiter, Catherine L.; Hohmann, Gottfried; Itoh, Noriko; Koops, Kathelijne; Lloyd, Julia N.; Matsuzawa, Tetsuro; Mitani, John C.; Mjungu, Deus C.; Morgan, David; Muller, Martin N.; Mundry, Roger; Nakamura, Michio; Pruetz, Jill; Pusey, Anne E.; Riedel, Julia; Sanz, Crickette; Schel, Anne M.; Simmons, Nicole; Waller, Michel; Watts, David P.; White, Frances; Wittig, Roman M.; Zuberbühler, Klaus; Wrangham, Richard W. (2014). Lethal aggression in Pan is better explained by adaptive strategies than human impacts. *Nature*, **513**, 414–417. [DOI: 10.1038/nature13727](https://doi.org/10.1038/nature13727).
19. Hardin, Garrett. (1968). The Tragedy of the Commons: The population problem has no technical solution; it requires a fundamental extension in morality. *Science*, **162**(3859), 1243–1248. [DOI: 10.1126/science.162.3859.1243](https://doi.org/10.1126/science.162.3859.1243). 冒号后为出版者页面所列副题。
20. Ostrom, Elinor. (1990). *Governing the Commons: The Evolution of Institutions for Collective Action*. Cambridge: Cambridge University Press. [DOI: 10.1017/CBO9780511807763](https://doi.org/10.1017/CBO9780511807763).
