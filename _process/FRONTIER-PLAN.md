# 道理研究的前沿推进计划

AI 编写（Codex），2026 年 11 月 29 日。本计划以 Lean 4 形式化证明为目标。每项数学结论以仓库中的定理声明、显式前提、证明和对应的核验回执为准。当前先收束在途 Lean 工作；下一项候选研究考察决策如何改变交接时可获得的证据，以及这些证据是否足以使继任者独立完成任务。

这页维护问题、依赖和下一步。认领及合入顺序见[工作板](BECOMING-WORKBOARD.md#now)，科学结论及其适用条件见[成果登记](../RESULTS.md)，经验结果见[检验记录](../TESTS.md)，项目方向见[方向页](DIRECTION.md)。

## 从哪里接手

| 要回答的问题 | 从这里取已有结果 | 可复用的结论与条件 |
|---|---|---|
| 什么区别能到达选择？哪些局部观察可以合用？ | [核 I、核 II](../theories/becoming/KERNEL.md)、[共同应答](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CommonResponse.lean)、[相遇后各自解决新题](../experiments/shared-encounter/README.md) | 查同一读数下各处境是否有共同可行动作；需要区分时，查两个观察合起来能否分开。 |
| 选择怎样锁定、耗尽储备，又怎样及时转向？ | [锁定与探测竞速](../theories/becoming/results/records/endogenous-detection-before-capture-lock.md)、[有限部分观察策略构造](../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesis.lean) | 能在指定模型上把信息、行动余裕和期限放在一起，判断有无安全且总有下一步的策略。 |
| 换尺度或换接手者，哪些义务和能力能保住？ | [Track A 开放本体](../theories/becoming/results/records/open-ontology-and-scale-condensation.md)、[交接后继续派送的 SQLite 实验](../experiments/continuation-after-handoff/RESULTS.md) | 有条件的安全交接已证明；实际更换进程也检验过核验权限和截止时间。该实验的接班策略是预先给定的。 |
| 新的关切怎样形成？谁仍可能被落下？ | [Track B 关切涌现](../theories/becoming/results/records/concern-emergence-and-open-ontology-phases.md)、[关切实验与反例](../experiments/concern-emergence-lab/RESULTS.md)、[生生](../THEWAY.md) | 在模型中可分别改变信息、利益回流和对下游的显式权重。把单向损失算入决定，是我们公开承担的选择。 |
| 别的系统或传统能否共用这些区分？ | [跨传统对读及分歧](../theories/becoming/results/atlas/CROSSWALK.md)、[跨场景检验](../TESTS.md)、[独立读者材料](../theories/becoming/review/README.md) | 形式等价、现实中的前提辨识、读者能否独立使用，各有证据入口。一项成立时，另外两项仍须各自检验。 |

## 当前顺序

核对基线为本地 `main` 的 `349717811`。下表按依赖排队。**“候选”表示尚未认领；实际开工人和范围随工作板走。** 分支合入或实验条件改变时，按末节更新此表。

| 工作 | 此刻的位置 | 下一步、完成标志与转向条件 |
|---|---|---|
| **先完成在途 Lean 工作** | A、B 及系统修复已入主线。Track C 的线性读出、稳定解码和校准探针等数学构件也已在主线。开放未来压缩 `9d59571d2` 和协调交接与连续量工作 `1376a6dca` 均已包含在 `feat/lean-elegant-completion-20261129` 的 `435d23709` 中。核对时这三次提交均待合入主线。 | 由原负责人和集成人继续 Lean 收束及既定后续阶段。按共同祖先接入一次，核对合入主线的声明与对应回执，再更新状态。遇到重叠改动交给现有负责人。查看分支原计划可运行 `git show 1376a6dca:_process/LEAN-ELEGANT-L2-RECON.md`。 |
| **前任决策与继任者的可辨识性** | 候选。已有[行动与证据](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ReadingLoop.lean)、[写回后的不可恢复性](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SharedCodes.lean)、[跨代授课与修复](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ResponseLearning.lean)。 | 先实例化 `GuardHorizon.uniform_policy_iff_fiber_feasible`。用同一转移关系构造两种前任策略，检查行动产生的记录能否分别推出继任策略存在与不存在。若现有定理已经覆盖该实例，登记复用。 |
| **再推进：在同一段运行中发现新区别并完成交接** | 候选。Track A 提供阶段交接，Track B 已有“把旧传感器改名也能通过抽象交接”的反例。第一项候选若产出及时校准条件，可在这里复用。 | 做一对旧读数相同的运行，一边的新测量能改变正确行动，另一边只是旧读数的副本。从系统当时可取得的观察触发探测，支付探测与切换成本，构造新表示并保住旧底线。若须预先告诉控制器该添哪一维，记录为**给定新维度后的交接**；若副本也被认作独立发现，保留为反例。[已有接地反例](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/ConcernEmergence/Core.lean) |
| **真实学习者能否事先认出来** | 神经 Track C 依 Ren 的安排留待另一台机器。当前可复用[线性读出的可辨识范围](../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTracking.lean)和[已校准探针](../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetection.lean)；实测归入经验层。 | 恢复时先冻结预测，再比较相同预算的固定表示、总是扩展、由独立证据触发扩展。用未见案例同时测有用新区别和无关新信号，记录误报、首次有效干预时间及样本外行动后果。若赶不上期限或不能胜过简单对照，收窄工程主张。 |
| **共用地图的人能否独立纠错** | 对读已记录，独立使用效果待检验。后续沿用现有读者材料；分歧和不可译之处也有记录位置。 | 让读者用自己的语言处理陌生案例，指出适用前提或反例。记录他能独立辨出的差别，以及提示后才辨出的差别。待项目进入相应读者检验阶段再做；真实分歧回到对读记录，取舍回到开放的伦理讨论。 |

## 交接研究的 Lean 证明目标

**待证命题。** 构造一个模型 $M$ 和两种前任策略 $\pi_0,\pi_1$。模型固定初始情形、转移关系、交接时刻 $\tau$ 和预算。两种策略均须在所有允许运行上安全完成本阶段任务。对每个初始情形，配对运行在交接时具有相同的任务状态、剩余资源、指令解释和后续行动机会。要证明

$$
\neg W_M(\pi_0) \;\land\; W_M(\pi_1).
$$

$W_M(\pi)$ 表示存在一个只依据继任者可见信息的策略，使 $\pi$ 所能产生的每条交接运行都按期成功。要说明差别来自传递的证据，还须在 $\pi_1$ 的同一组运行上单独擦除校准记录，证明擦除后统一策略不存在。这里的 $M,\pi_i,W_M$ 是待形式化的记号。

**状态转移。** 记配置为 $z_t=(m_t,x_t)$，其中 $x_t\in X_{m_t}$。结构 $m_t$ 指定该阶段的状态类型、观测函数、指令解释及记录访问规则。当前策略 $\pi$ 只读取可见历史 $h_t$。一步转移写为

$$
o_t=O_{m_t}(x_t),\qquad u_t=\pi(h_t),\qquad
(z_t,u_t,e_t,z_{t+1})\in T .
$$

$h_t$ 包含本次读数 $o_t$ 及仍可读取的过去信息。$e_t$ 是执行这条指令后实际产生的反馈。转移 $T$ 同时确定允许的下一阶段 $m_{t+1}$ 及其状态 $x_{t+1}\in X_{m_{t+1}}$。阶段本身是否可见，由观测和记录访问规则决定。在约定的交接点 $\tau$，接手者取得的信息 $r=I(\rho)$ 由该段运行 $\rho$ 的交接记录和接手时可用的读数构成。版本、校准结果或旧指令的含义，只有经交接仍可读取，才计入 $r$。

**复用已证定理。** 固定安全到达交接点的策略 $\pi$。取 Lean 定理中的状态类型 $S$ 为该策略的可达交接运行，观测类型 $O$ 为实际可得记录的像，令 $\mathrm{obs}(\rho)=I(\rho)$。记 $C_\pi(r)=\{\rho\in S\mid I(\rho)=r\}$。$U$ 为继任者的指令标记类型；$D_\rho(u)$ 为交接后的接口对指令 $u$ 的解释。令 $G(\rho,u)$ 表示 $D_\rho(u)$ 有定义，所得动作能在剩余预算内执行，至少有一个允许的后继，且每个允许的结果均守住底线并按期完成任务。已有定理给出如下等价式，从每组各有可用指令推出存在一套统一策略，使用显式前提 `Viability.ChoiceOver O U`。在有限实例中，若能完整枚举指令，且能判定给定指令对整组运行均有效，可逐组搜索并直接构造策略。[Lean 声明及证明](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GuardHorizon.lean)

$$
\bigl(\exists \sigma:O\to U,\ \forall\rho\in S,\ G(\rho,\sigma(I(\rho)))\bigr)
\quad\Longleftrightarrow\quad
\forall r\in O,\ \exists u\in U,\ \forall\rho\in C_\pi(r),\ G(\rho,u).
$$

```lean
import Becoming.GuardHorizon

open Becoming

example {S O U : Type} (I : S → O) (G : S → U → Prop)
    (pick : Viability.ChoiceOver O U) :
    GuardHorizon.UniformPolicy I G ↔ GuardHorizon.FiberFeasible I G :=
  GuardHorizon.uniform_policy_iff_fiber_feasible pick I G
```

这里需要在同一个 $r$ 上发出同一条指令。逐个情形各有解，甚至每两个情形都有共同解，仍可能缺少对整组都有效的指令。上式给出一步终局决策的判据。若允许先探测，证明目标改为存在一套覆盖全部相容运行的多步策略。相同的可见历史必须给出同一条可执行指令。探测产生新读数后，策略可按不同的可见历史分别行动。所有允许的后续都须守住底线、支付探测成本并在截止前完成任务。

**最小正反例。** 设隐藏参数 $\theta\in\{0,1\}$ 在交接前后稳定，读数 $x\in\{0,1\}$ 所需的终局动作是 $a=x\oplus\theta$，其中 $\oplus$ 表示异或。交接前，常规行动与校准行动耗时和耗费相同，均安全完成前段任务。常规行动留下相同记录。交接点两条可达运行的当前读数 $x$ 也相同，但所需指令相反，故 $\neg W_M(\pi_0)$。校准行动则在每条允许运行上都取得并传递可靠样本 $(x_*,a_*)$，其中 $a_*=x_*\oplus\theta$。继任者用同一规则 $a=x\oplus x_*\oplus a_*$，故 $W_M(\pi_1)$。擦除样本后，先前的两条运行再次不可区分。若放宽编码稳定的前提，同时允许指令解释在交接时保持原状或隐蔽翻转，则同一旧样本和当前读数仍相容于两种解释，所需指令相反。这个反例针对交接未提供可辨别版本或可靠转换的情形。

**需要在 Lean 中完成的证明。** 先把 `Becoming.GuardHorizon.uniform_policy_iff_fiber_feasible` 的 `obs` 和 `good` 实例化到上述可达运行。分别从两种前任策略的实际转移证明交接记录相同或可区分，再推出无统一后继策略或给出一个策略见证。在同时允许两种不可区分的指令解释时，证明旧样本不足以确定所需指令。待这条连接在 Lean 中通过核验，登记声明、依赖和源文件绑定的回执。仅写出待证公式时，状态为“候选”。

**经验对应。** 另行检验实际学习者能否实现形式模型允许的策略。匹配预算、训练时间和外界情形，比较有针对性的独立校准、只开放观测通道、公共报告及等成本无关练习。撤去辅助后在未见案例上测按期完成率和违规情况。若撤去辅助后仍能独立完成任务，收回“能力退化”的经验解释。若等成本无关练习同样有效，应重新检验校准是否有独立贡献。对应结果记入[检验记录](../TESTS.md)。

## 怎样持续更新

1. **接手时。** 从方向页进入本表，先查 `git log -1 --oneline main`、`git worktree list` 和[开放认领](BECOMING-WORKBOARD.md#open-claims)。用 `git merge-base --is-ancestor <提交> main` 核实分支是否已入主线；返回 0 表示已包含。用 `make research-find QUERY=关键词` 找结果及声明。若已有同一输出及相同前提，把证据带回原条目。
2. **开工时。** 在工作板认领准确范围与工作树。在原研究笔记用[结果工作流](RESULT-WORKFLOW.md#before-starting-or-continuing-a-study)写下复用声明、本次新增推论、能让它失败的情形，以及下一份证据会落在哪里。相邻工作先检查是否能交给原负责人。
3. **更新证明状态。** 对形式研究逐项标明待证命题、分支上已核验的声明、或已在主线核验的声明，并给出前提、提交、源码和回执。若有反例，写出它满足哪些前提、否定哪条结论。认领人更新本表相应行的剩余证明义务和下一步。经验研究的支持与失败另记在原实验及检验记录。
4. **选下一步时。** 优先选择能消去一个已命名前提、在同一运行上接通两个机制、或让两个竞争解释预测不同结果的工作。当候选只重复旧证明，关为“已覆盖”并链接原处；当反例成立，记录失效条件并缩小目标。每次把下一位可以实际接手的那一项留在表里。
