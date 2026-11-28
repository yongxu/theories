# 道理研究的前沿推进计划

AI 编写（Codex），2026 年 11 月 29 日。给 Ren 和下一位接手者。当前优先完成在途 Lean 收束；随后最小的研究切口是**当代安全的选择，能否也给下一代留下独立纠错的能力**。更远的问题是，旧表示失效时，系统怎样发现一个真正有用的新区别，并在来得及行动时采用它。

这页维护问题、依赖和下一步。认领及合入顺序见[工作板](BECOMING-WORKBOARD.md#now)，科学结论及其适用条件见[成果登记](../RESULTS.md)，经验结果见[检验记录](../TESTS.md)，项目方向见[方向页](DIRECTION.md)。

## 从哪里接手

| 要回答的问题 | 从这里取已有结果 | 它已经交给下一步什么 |
|---|---|---|
| 什么区别能到达选择？哪些局部观察可以合用？ | [核 I、核 II](../theories/becoming/KERNEL.md)、[共同应答](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CommonResponse.lean)、[相遇后各自解决新题](../experiments/shared-encounter/README.md) | 查同一读数下各处境是否有共同可行动作；需要区分时，查两个观察合起来能否分开。 |
| 选择怎样锁定、耗尽储备，又怎样及时转向？ | [锁定与探测竞速](../theories/becoming/results/records/endogenous-detection-before-capture-lock.md)、[有限部分观察策略构造](../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesis.lean) | 能在指定模型上把信息、行动余裕和期限放在一起，判断有无安全且总有下一步的策略。 |
| 换尺度或换接手者，哪些义务和能力能保住？ | [Track A 开放本体](../theories/becoming/results/records/open-ontology-and-scale-condensation.md)、[交接后继续派送的 SQLite 实验](../experiments/continuation-after-handoff/RESULTS.md) | 有条件的安全交接已证明；实际更换进程也检验过核验权限和截止时间。该实验的接班策略是预先给定的。 |
| 新的关切怎样形成？谁仍可能被落下？ | [Track B 关切涌现](../theories/becoming/results/records/concern-emergence-and-open-ontology-phases.md)、[关切实验与反例](../experiments/concern-emergence-lab/RESULTS.md)、[生生](../THEWAY.md) | 在模型中可分别改变信息、利益回流和对下游的显式权重。把单向损失算入决定，是我们公开承担的选择。 |
| 别的系统或传统能否共用这些区分？ | [跨传统对读及分歧](../theories/becoming/results/atlas/CROSSWALK.md)、[跨场景检验](../TESTS.md)、[独立读者材料](../theories/becoming/review/README.md) | 形式等价、现实中的前提辨识、读者能否独立使用，各有证据入口。一项成立时，另外两项仍须各自检验。 |

## 当前顺序

基线为本地 `main` 的 `857fc1d55`。下表按依赖排队。**“候选”表示尚未认领；实际开工人和范围随工作板走。** 分支合入或实验条件改变时，按末节更新此表。

| 工作 | 此刻的位置 | 下一步、完成标志与转向条件 |
|---|---|---|
| **先完成在途 Lean 工作** | A、B 及系统修复已入主线。Track C 的线性读出、稳定解码和校准探针等数学构件也已在主线。开放未来压缩 `9d59571d2` 是协调交接与连续量工作 `1376a6dca` 的祖先。核对时两者尚在各自分支。 | 由原负责人和集成人继续 Lean 收束及既定后续阶段。按共同祖先接入一次，核对合入主线的声明与对应回执，再更新状态。遇到重叠改动交给现有负责人。查看分支原计划可运行 `git show 1376a6dca:_process/LEAN-ELEGANT-L2-RECON.md`。 |
| **接下来可认领：决策如何留下下一代的校准机会** | 候选。已有[行动与证据](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ReadingLoop.lean)、[写回后的不可恢复性](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SharedCodes.lean)、[跨代授课与修复](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ResponseLearning.lean)。 | 先按下节完成两港纸面反例及正例，对照 `sensed_alike_iff`、`no_reading_recovers`、`lessons_change_program` 和共同应答条件。可直接实例化就登记应用；有缺失的输出→输入关系，才开 Lean 连接。 |
| **再推进：在同一段运行中发现新区别并完成交接** | 候选。Track A 提供阶段交接，Track B 已有“把旧传感器改名也能通过抽象交接”的反例。第一项候选若产出及时校准条件，可在这里复用。 | 做一对旧读数相同的运行，一边的新测量能改变正确行动，另一边只是旧读数的副本。从系统当时可取得的观察触发探测，支付探测与切换成本，构造新表示并保住旧底线。若须预先告诉控制器该添哪一维，记录为**给定新维度后的交接**；若副本也被认作独立发现，保留为反例。[已有接地反例](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/ConcernEmergence/Core.lean) |
| **真实学习者能否事先认出来** | 神经 Track C 依 Ren 的安排留待另一台机器。当前可复用[线性读出的可辨识范围](../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTracking.lean)和[已校准探针](../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetection.lean)；实测归入经验层。 | 恢复时先冻结预测，再比较相同预算的固定表示、总是扩展、由独立证据触发扩展。用未见案例同时测有用新区别和无关新信号，记录误报、首次有效干预时间及样本外行动后果。若赶不上期限或不能胜过简单对照，收窄工程主张。 |
| **共用地图的人能否独立纠错** | 对读已记录，独立使用效果待检验。后续沿用现有读者材料；分歧和不可译之处也有记录位置。 | 让读者用自己的语言处理陌生案例，指出适用前提或反例。记录他能独立辨出的差别，以及提示后才辨出的差别。待项目进入相应读者检验阶段再做；真实分歧回到对读记录，取舍回到开放的伦理讨论。 |

## 下一项研究怎样判定有进展

**两港交接。** 两港有两种相反而稳定的“水纹→安全内道”对应关系，共用一条安全外道。本代一直走外道，可以让全部水纹、调度和抵达记录在两港逐项相同。外道关闭、熟悉内道的船工离开后，同一读数要求相反的内道动作。对照组在交接前用相同总预算安排一次安全的独立实测，并把结果交给新人。在只有这两种规则的模型里，一次实测就能分开。若外道始终可用，或不同规则仍有共同的安全动作，则完整辨认规则没有必要。

形式任务是把**本代根据自己的观察选择做什么 → 哪些校准证据实际产生并传给接手者 → 撤去老师和公共答案后的能力**连在同一条运行上。对每个可达交接记录及新人的当下读数，列出仍相容的处境，检查它们在剩余预算和期限内是否有共同可行的应答。只需一步时可直接查所有可行动作集合的交集；需要再探测时应检查共同的观察策略及其代价。三组行动集合可以两两相交而总体交集为空，故只测成对一致会漏掉失败。对当前策略的安全与对继任者的保证分别给出结论。

经验任务允许学习者保留本地用词，也允许它只用公共词。固定外界情形、总课时和预算，让调度策略实际影响哪次演示会发生。对比**仅有公共报告、开放原始通道、实际做有判别力的校准、同成本的无关练习**；同时保留一项公共工具确实有益的日常任务。最后撤下辅助，让接手者凭同样的原始线索在新案例上独立行动，记行为后果。若统一用词后行动仍然正确，就撤回“能力退化”；若无关练习同样有效，就撤回“独立校准导致改善”。预设策略的模拟可给出见证；对真实学习者的判断留给真实学习者的结果。

## 怎样持续更新

1. **接手时。** 从方向页进入本表，先查 `git log -1 --oneline main`、`git worktree list` 和[开放认领](BECOMING-WORKBOARD.md#open-claims)。用 `git merge-base --is-ancestor <提交> main` 核实分支是否已入主线；返回 0 表示已包含。用 `make research-find QUERY=关键词` 找结果及声明。若已有同一输出及相同前提，把证据带回原条目。
2. **开工时。** 在工作板认领准确范围与工作树。在原研究笔记用[结果工作流](RESULT-WORKFLOW.md#before-starting-or-continuing-a-study)写下复用声明、本次新增推论、能让它失败的情形，以及下一份证据会落在哪里。相邻工作先检查是否能交给原负责人。
3. **发生变化时。** 论文式推导、分支证明、已合入有回执的定理、在冻结实验上观察到的现象，各按实际情况记录。认领人随落地、反例、暂停或退回，更新本表对应的一行：核对日期及提交、结果或失败记录、尚缺的输入、下一动作。科学状态更新原结果记录；实验败绩保留在原实验及检验记录。
4. **选下一步时。** 优先选择能消去一个已命名前提、在同一运行上接通两个机制、或让两个竞争解释预测不同结果的工作。当候选只重复旧证明，关为“已覆盖”并链接原处；当反例成立，记录失效条件并缩小目标。每次把下一位可以实际接手的那一项留在表里。
