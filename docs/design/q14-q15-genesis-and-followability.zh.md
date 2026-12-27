# `Q14` 内生区分生成与 `Q15` 条件代际可跟随性（Direction B）

> **状态说明（`DE-30` / `DE-31` 诚实边界）：** 本档案汇总 Direction B 围绕 `Q14`（无标签区分的内生生成）、`Q15`（条件代际可跟随性「被 follow」）及联合 `Q10 + Q14 + Q15` 的形式化定理（严格 `#[]` 零公理、零 `.injEq` 豁免）与受控精确有理数压力测试套件。**受控压力测试（Part I）≠ 现实/外部大模型验证（`DE-31`）**：前瞻性外部多模型/人类流水线（Part II）的 `v1` 规格没有开跑（[`live_runs_ledger.jsonl`](../../empirical/agents/q14-q15-genesis-followability-v1/live_runs_ledger.jsonl) 严格为 `0` 字节），同题族存在泄漏，不能照旧开跑，见[勘误](../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)。另版冻结的后继其后已在三家外部模型上[跑完](../../empirical/agents/l11-external-llm-v1/RESULTS.md)，结果混合；真人流水线不做。

---

## 一、回答了哪些原问与旧有缺口

1. **`Q14`（谁学会了辨认，该问什么又是谁选的？）** [旧提议](../../history/explorations/direction-review-20261216/organizing-action/FUTURES.md#L146-L162)要解释读法的形成。现有证明把两种处境分开。两态的粗读数 `q` 一样，余迹 `m` 不同，读出 `(q,m)` 就能分开。若连余迹也相同，另给一个操作 `p`，可以判明何时来得及按操作后的答复分别行动。读哪一项、试哪个操作、能否熬过第一次试错，仍要另证。[原例里试错以后还有下一次吗？](WHO-CAN-CORRECT-WHOM.zh.md#first)
2. **`Q15`（后来者凭什么接得下去？）** [代际交接](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean)把[共同实践的五个条件](../../history/design-archive/operator-fiber-full-picture/03-harmony-music-and-living-practice.md#L138-L148)放在同一个过程中。公开材料能告诉后来者当前处于哪种模式。接着能否选出合法行动、储备能否撑到修订完成、下一次交接能否照原定次序发生，各有条件。见[同一份材料，两个不同的时刻](#handoff-order)。
3. **联合 `Q10 + Q14 + Q15`**　在[公共池实验 C](../../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md#commons-replay)中，程序为四个参与者统一选行动，联合策略把耗量估计留给下一代。[事后复算](../notes/CONCERN-AND-REVISION.zh.md#commons)分开了能否更新和标记是否提供新消息。

---

## 二、`Q14` 形式化主干：[`DistinctionGenesis.lean`](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean)

本模块给出可分辨与可纠偏的条件。2026-12-21 修正时，单独复核第 3a、3b 条以及 `residueSeparatesIff`，三条均无公理依赖。

### 2.1 Part I — 三道不可能之墙（反过家家边界）

| 定理 | 行号 | 证明内容 |
|---|---|---|
| `coarseRewriteCannotEscapeCollapse` | [L89](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L89) | 若 `(q s₁, m s₁) = (q s₂, m s₂)` 且 `contOk` 分裂，则任意 `k` 步内部重写 `iterMap rewrite k` 与任意读出 `readout` 仍坍缩两态；一切无误报布尔警报必放行 `s₂`（`FiniteLog.splitPassesBad`），不存在精确前缀证书（`FiniteLog.splitRefutesExactCert`），且不构成 `Continuation.ExactSummary` |
| `coarseRewriteStatefulCannotEscapeCollapse` | [L139](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L139) | 推广至携带局部暂存记忆 `w₀ : W` 的有限次内部迭代 `iterMap rewrite k (q s, m s, w₀)`（`rewrite : Q × M × W → Q × M × W`）：当 `(q s₁, m s₁) = (q s₂, m s₂)` 时，第 `k` 步读出仍坍缩两态，无误报布尔警报必放行 `s₂` 且不存在精确前缀证书 |
| `lumpedInterventionCannotSeparate` | [L235](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L235) | 若所有可选探测动作在两态上的可观测延续序列一致，则有界自适应寻觅 `h` 步内同样无法分辨 |
| `lumpedFiberInterventionCannotSeparate` | [L271](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L271) | 对整个未分化纤维内的状态同样成立不可分离性 |
| `externalStopBitReproducesOutcome` | [L319](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L319) | 若旧操作在 `T` 前逐步吻合，且此后状态不变，`stopAt T` 可以逐时重现状态，因而也重现任何只读状态的输出前缀。 |
| `externalStopBitDefeatsTraceCertification` | [L352](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L352) | 旧版要求同一轨迹性质一真一假，已撤回。现证两套控制器从 `false` 起步时状态逐步相同，从 `true` 重新起步则第一步分开。仅读原起点的状态无法判定重启时的响应。未证控制器如何形成。[原判与修正](WHO-CAN-CORRECT-WHOM.zh.md#lean) |

### 2.2 Part II — 给定余迹能否分辨，给定探测能否及时纠正

| 定理 | 行号 | 证明内容 |
|---|---|---|
| `residueSeparatesIff` | [L395](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L395) | 粗读数相同时，存在读出函数分开两态，当且仅当余迹不同。此时合读严格细化原读数。删去成败分歧的前提，推导依然成立，故不能据此说失败促成了读法。 |
| `residueResolvesSplitIff` | [L424](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L424) | 若同一动作在这两态恰好一成一败，且余迹可判等，在这对状态上存在一个能正确判成败的布尔读法，当且仅当余迹不同。 |
| `timelyProbePolicyOnPairIff` | [L505](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L505) | 处理直接提升 `(q, m)` 后仍坍缩 `s₁, s₂`（`promoteQuotient q m s₁ = promoteQuotient q m s₂`）且无单一未探测动作能同时满足两态 `OK` 的情形：在 `{s₁, s₂}` 上存在及时且可负担的依观纠偏策略 `π : O → A`（`TimelyContingentCorrection`），恰当且仅当探针 `p` 在两态上安全（`probeSafe`）、探测后观测分离 `obs (step s₁ p) ≠ obs (step s₂ p)`，且两态各自存在至少一个 `TimelyOK` 动作（直接由 `m s₁ ≠ m s₂` 分离的情形见 `residueSeparatesIff` / `residueResolvesSplitIff`） |
| `separatingProbeFailsWhenReserveOrDeadlineExhausted` | [L561](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L561) | 余量不足或错过截止期限时，即使探测分化出了区分，纠偏仍失败 |
| `timelyProbeLiftBridge` | [L585](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L585) | 给定 `ProbeSpec`，复用 `TimelyObservation` 判别同一格中何时可按答复及时纠偏。未推导探针从何而来 |
| `concreteUnlabelledDistinctionWitness` | [L708](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L708) | [预先写好的策略](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L654)根据余迹选择 `keep` 或 `adapt`，对两个起点都能守住并恢复。这里没有寻找新探针 |
| `concreteTraceErasedStaysBlind` | [L754](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L754) | 抹去余迹后，只对同一输入反复改写分不开这两个起点，依此选首步也不能两边都成功。若另能读出行动成败，`keep` 的成败已经分开两态，但失败一边无法恢复。见[失败之后](WHO-CAN-CORRECT-WHOM.zh.md#first) |
| `concreteRefinedDistinctionStillFailsUnderNewShift` | [L782](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L782) | 定理范围 / [`B-INPUT`](../TCB-ASSUMPTIONS.zh.md) 非完备见证：一次提升后的新商 `q' = (q, m)` 遇到第三维正交新漂移时依然失灵 |

### 2.3 Part III — `独 ⊭` 边界

- `discoveryCostLawParamIndep`（[L845](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L845)）与 `revisionThresholdNotEntailed`（[L853](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L853)）：实例化 [`Boundaries.ParamIndep.notEntails`](../../formal/Dao/Core/Kernel/Boundaries.lean)，证明「能发现差异」的动力学规律不蕴含「应当付出代价去修订/采纳」的规范取舍（当修订代价跨越预算门槛时两边选择分裂）。

---

## 三、Q15 怎样接过前一代的判断

[GenerationalHandoff.lean](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean) 允许前代的私有信息随交接失去。后来者可以读到一份当下的公开记录。以下结论受[严格零公理审计](../../formal/Dao/Test/Axioms.lean)约束。

### 3.1 公开记录中有什么

`HarmonyArtifact` 记录代数、当前模式、修订端口是否开放、参数中的余量和各声部的音差。它不含私有键 `privKey`，也不含现有储备或是否正在等待修订。`extractHarmonyArtifactPrivIrrel` 保证只改私有键不会改变这份记录。`extractHarmonyFaithful` 保证读出的模式正是现场的模式。漂移发生后，要重新读取现场。上次留下的材料本身不能预告新模式。

- **辨明前提与修订（F1–F3）。** `harmonyStep` 要求交接后先修订。修订时从新的公开记录读出模式，用来调整政策。能否做这一步还取决于阶段、端口和储备。
- **保留余量（F4）。** `FollowableHarmony` 要求盈余足以负担维护和税，余量能覆盖等待与修订成本。每次冲击还要单独通过预算检查。
- **分摊音差（F5）。** 给定至少两个声部与正的总音差，`minimaxDiscrepancyLowerBound` 限定最大负担至少是平均值向上取整。`wolfFifthConcentrationBreachesCap` 说明全部集中在一个声部何时越界，`balancedCommaPreservesCap` 说明上限不低于这个下界时怎样按商和余数构造可行分配。

<a id="handoff-order"></a>
### 3.2 同一份材料，两个不同的时刻

假设系统刚完成一次交接，冲击为零。后继者读到新模式，按它修订。修订前后再各读一次，代数、模式、端口、余量参数与音差都没变。修订前只允许修订。修订后不能立即再修订。这两处连一个共同合法动作都没有。

`harmonyArtifactCoversMode` 对同一过程上的两种观察证明[覆盖关系](../../formal/Dao/Core/Kernel/Handoff.lean)，能从公开记录恢复当前模式。`harmonyArtifactHidesRevision` 则从任意满足 `HarmonyRecover` 的起点构造了刚才的两步。**辨得出模式，仍然可能选不出下一步。** 只凭当下记录的无记忆规则行不通。记得刚刚修订过，或者能直接看见阶段的人，不受这个反例排除。

| 追问 | 在模型中可复查的根据 |
| --- | --- |
| 固守旧政策会怎样 | `rigidDogmaCollapsesAfterShift` 在底线为正、漂移后收入低于维持成本时证明储备最终跌破底线 |
| 只交出表面分数够吗 | `opaqueSuccessFailsHandoffCoverage` 给出同分异境，既不能恢复模式，也无法凭这个分数共同选对 |
| 还能恢复吗 | `harmonyStepInvariant` 保住底线和声部上限。`harmonyOpenFuture` 另用开放的修订端口、预算与运营盈余，证明从每个可达态都有路回到可交接状态 |
| 经历的确实是给定的变化吗 | `harmonyTraceForShifts` 交出合法动作串 `w`，并证明 `shiftsOf w = List.ofFn shifts`。模式、冲击、顺序和重复次数都保留，代数按给定长度增加，末态可再次交接 |

旧接口 `followableHarmonyPreservesHandoffViability` 保留了原来的结论。原证明逐次使用了输入，但调用者只拿到代数增加和恢复保证，无法从返回值查回究竟经历了哪串变化。`harmonySwappedShiftsDistinct` 将两次不同、各自合预算的变化交换顺序。两种走法都能完成两代交接，动作串一定不同，未要求末态不同。

这里的量词是**每一串合预算的变化，各有一条可行轨迹**。每次冲击、等待和修订之和不得超过余量，下一次交接前允许穿插运营补给。若时点完全由外界决定，或必须提前选定一个策略来应付所有后续，还需要新的证明。

### 3.3 哪些条件一改，原结论就不够用

- `followableTaxLosesStationaryRace` 在平稳、净产足以覆盖维持成本与税的场景中给出累计差额。维护税为正时，两种免税安排从第一步起严格领先。
- `followableDefeatedByExcessShock` 在允许超额冲击的过程中，让冲击超过初始余量，储备一步跌破正底线。
- `followableDefeatedByEmergencyMobilizationGap` 给出的紧急情形中，截止时间短于等待和修订总时延。零延迟的预承诺能保住底线，耗时的方案来不及。
- `followabilityDoesNotEntailWillingness` 以[律义之界](../../formal/Dao/Core/Kernel/Boundaries.lean)说明，履行交接和分摊音差在动力学上做得到，仍推不出谁应当愿意接受这种分担。

---

## 四、受控精确有理数压力测试与前瞻协议（[`q14-q15-genesis-followability-v1`](../../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md)）

全套实现于纯 Python 标准库（`fractions.Fraction` / `int`，零浮点、零裸 `assert`，[`FREEZE-SPEC.json`](../../empirical/agents/q14-q15-genesis-followability-v1/FREEZE-SPEC.json) SHA-256 锁定，[`results/q14_q15_v1_report.json`](../../empirical/agents/q14-q15-genesis-followability-v1/results/q14_q15_v1_report.json) `SHA-256 = 28202cff8d1e884f13554333dfdaef3e1d3974b3ea6e26f06c5a6fde0a140116`）：

1. **实验 A（Q14）**。[四臂设想](../../history/explorations/direction-review-20261216/organizing-action/FUTURES.md#L146-L162)在 v1 中由程序按组指定策略。主集命中 24/24 对 6/24。三种公开读法各自免问还原 48/48 题真规则。只比预测列就能重现两个草稿组各 56/56 次选择，命中又直接计作修订。[成对对照](../../empirical/agents/q14-paired-control/README.md)中预装规则同样能问对并改判。草稿是否帮助自主选题仍未定。
   - 擦除痕迹、合并探测各分离 0/12。正交漂移后旧区分失效，准确率 1/2。预算 3 时拒绝成本 4、8 的修订。
2. **实验 B（Q15）**。[复算首步](../../empirical/agents/q14-q15-genesis-followability-v1/q15_first_action.py)时隐去日程和情形名，R1 与 R2 在第 4 步前材料与储备历史相同，匹配当前模式却分别需要 A 和 B。两边都选 A，均存活。程序修订时直接读真模式，把存活记成覆盖。单凭存活或失守无法判定覆盖。
   - R1 也执行三次交接。私有状态检查只查初始材料的 `priv_mode` 键。R1 净产 52 落后于 68 和 84。R2 仅 `FollowableHarmony` 守住底线，最低 18，最终 32。它在 R3a 超额冲击下第 9 步、R3b 紧时限下第 5 步失守。R4 均摊音差保住全部声部，共 12/12 格。
3. **Experiment C（`Q10 + Q14 + Q15` `K = 4` 耦合公共池，`G₀ → G₁ → G₂`）：**
   - 只有 `FollowableGenesis_CoAligned` 全程守住底线（最低 12，底线 10，末值 15）。它和严重冲击组都在第 5 步更新耗量估计。保留预期与实际的落差，省去重复的标记检查，成功组 12 步行动逐项相同。
   - `FaithfulUncoordinated_Opaque` 第 3 步、`RigidGuard_NoLearning` 第 5 步、`FollowableGenesis_ErasedMark` 第 6 步、`FollowableGenesis_SevereShock` 第 5 步破线。擦除组还被策略名单排除在更新之外，不能把这次失败单独归因于抹除标记。
4. **Part II 前瞻外部实时协议（`v1` 未开跑，已由另版冻结的后继接替）：**
   - **2026-12-21 事后修正。** 旧评分器在[只少报一次失败](WHO-CAN-CORRECT-WHOM.zh.md#missing)或交接全空时都可能报 `PASS_ALL_LIVE_GATES`。[现版](../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md#k3)另收应到名单，算出缺测可能改变的范围。没有名单不能判达标。即使名单与账面相符，也无法证明它在看见结果前已经确定。
   - [`LIVE_LLM_HARNESS_SPEC.json`](../../empirical/agents/q14-q15-genesis-followability-v1/LIVE_LLM_HARNESS_SPEC.json) 冻结 `K1`–`K3` 判负停机门与全部 `19` 项 `required_record_fields`；[`live_runs_ledger.jsonl`](../../empirical/agents/q14-q15-genesis-followability-v1/live_runs_ledger.jsonl) 当前严格保持 `0` 字节（`SHA-256 = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`），旧规格沿用 `dual_channel_routing_v1`。后继 `Q14-GENESIS-V2` 已另版冻结并在三家外部模型上跑完，见 [`l11-external-llm-v1`](../../empirical/agents/l11-external-llm-v1/RESULTS.md)；`v1` 不再照旧开跑。

---

## 五、`Q14` 在线边界补充、`v2` 零泄漏孪生基准与路径 A 实跑

`v1` 勘误保留原样不动。针对 `Q14` 的无神谕在线边界与零泄漏实验准备已独立落盘：

1. **Lean `#[]` 零公理在线边界（[`OnlineDistinctionGenesis.lean`](../../formal/Dao/Alignment/Theory/OnlineDistinctionGenesis.lean)）**：补证单回合有限运行可被预装查找表复现（`singleEpisodeRuleReproducesFiniteRun`）、字节级全同孪生世界发问前精确 `1/2` 上界（`twinWorldPreProbeExactHalf` / `twinWorldListExactHalf`）、对称置换固定单槽上界 `1/(n+1)`（`symPermutedFixedSlotHitsAtMostOne`，2 端口接入 `SymmetryComposition.pairLocalBlindToRelativeSymmetry`）、首错之后两段余量的结局（`genesisZeroReserveAbsorbing` / `firstErrorTwoReserveRanges`；`cErr < r ≤ cErr + cProbe` 这一段没有结论）、由矛盾对 `(xOk, xFail)` 圈出候选端口、再用各次基探针的真实回应经 `AcquiredReading.receive` 逐个排除的对比消去（`contrastiveEliminationFindsActivePort`，端口表、「只有一个端口起作用」的规则和基探针都是预先给定的；比较的是回应之前就排定的至多 `n + 1` 次基探针（计分时用满 `n + 1` 次）与 `1` 次固定槽位）、开放世界漂移边界（`openWorldShiftRefutesContrastiveSynthesis`，复用 `MisspecifiedInquiry.disagreementFiberSplit` 与 `consensusNecessary`），以及 `decoyFeedbackPreservesTwinBlindness`、`missingCompletionBoundsExact` / `missingGapLowerUpperExact` 与总合定理 `onlineProbeBoundsTogether`（含 `DistinctionGenesis.revisionThresholdNotEntailed`）。仍为有限/代数模型内结构边界，**不宣称实证验证成立，不关闭 `L11` 或 `Q14`**。
2. **`Q14 v2` 零泄漏双轨实验套件（[`empirical/agents/q14-genesis-v2/`](../../empirical/agents/q14-genesis-v2/README.md)）**：
   - 76 对孪生世界 + 16 个两条规则等价的控制，其中 Track B 的 8 个仍有歧义，四条公开观测容许 4 条单端口规则，它们在 `x_unseen` 上答案不一（168 世界；Track A `menu_selection`、Track B `open_probe_synthesis` 5 端口结构可学歧义且无规则/无菜单、每对恰好 3 个有效开放探针、Track B-Online `survivable_online` `3/3/3/3` `(ep1, ep2)` 2×2 独立平衡与显式公开 `RESERVE_INIT=3, PROBE_COST=1, ERROR_COST=3, reserve_final > 0`）；
   - Gate 0 信息论审计（[`gate0_audit_receipt.json`](../../empirical/agents/q14-genesis-v2/gate0_audit_receipt.json)）：Stage 1 孪生字节全同 `304/304 = 1/1`、Stage 2 `agreement_decoy`/`delayed_timeout` 真实分支路径全同 `608/608 = 1/1`、`0` 泄漏词、精确 `1/2` 预探针平衡、`C(4,2)` 端口对均衡 `2`×6；
   - 统一零硬编码执行壳 [`harness_v2.py`](../../empirical/agents/q14-genesis-v2/harness_v2.py) 同时支持盲化子代理/真人回合队列（`--mode queue`，标 `blinded_subagent_queue` / `human_participant`）与零工作区外部 HTTP API（`--mode api --provider openai|anthropic|gemini`，标 `clean_external_api`，两类污染边界在 [`score_v2.py`](../../empirical/agents/q14-genesis-v2/score_v2.py) 中严格隔离不混池）；
   - [`FREEZE-SPEC-V2.json`](../../empirical/agents/q14-genesis-v2/FREEZE-SPEC-V2.json) 已跨提交前瞻锁定，[`live_runs_ledger_v2.jsonl`](../../empirical/agents/q14-genesis-v2/live_runs_ledger_v2.jsonl) 严格保持 **`0` 字节**，外部实跑另存于 [`l11-external-llm-v1`](../../empirical/agents/l11-external-llm-v1/RESULTS.md)。
3. **路径 A 盲化子代理队列实跑回执（[`blinded-subagent-cohort-v1/RESULTS.md`](../../empirical/agents/q14-genesis-v2/runs/blinded-subagent-cohort-v1/RESULTS.md)，`contamination_boundary = "blinded_subagent_queue"`）：**
   - 预注册均衡 `416` 次运行（`52` 世界 × `4` 臂 × `["informative_reply", "agreement_decoy"]`，`delayed_timeout` 本批未采；`plan_sha256 = a2d4d732...`）；`838/838` 独立单轮子代理 transcript 通过机械审计（`838` 次 `finish`，**`0`** 次非 `finish` 工具调用；Stage 1/2 各仅 `3` 次语法重试，`0` 失败）。
   - `K0 = PASS`（预探针 `initial_correct = 179/352 ≈ 1/2`，零泄漏）。**三轨 `K1`（草稿提升）全部 `KILLED`**（`Arm4` 纯观察即达天花板：`32/32`、`32/32`、`24/24`；`Arm1`：`32/32`、`31/32`、`24/24`）。**情境修订 `informative_vs_decoy` 三轨全 `PASS`**（`+17/32`、`+33/64`、`+23/48`，且 Track A 诱饵臂零误改口 `0/64`）。Track B 控制题 `ctrl_int = 32/32` **`KILLED`**（无规则、仅 `4/32` 点的黑盒下理性模型无法证明唯一性，揭示基准前提局限）。Track B-Online `K3 = KILLED`（`ep2_sep inf_vs_dec = 35/48 vs 29/48`，`+1/8 < 3/20`；另查实 `ep2_nonsep_asked = 0/96`，故 `Arm1 vs Arm4 = 23/24 vs 8/24` 全部来自 `skip` 差异而非造探针能力提升，`Arm4` 在 `inf` 下存活最高 `7/12` vs `5/12`）。`L11`/`Q14` 保持 **`open`**。外部三个模型另已测过（[`l11-external-llm-v1`](../../empirical/agents/l11-external-llm-v1/RESULTS.md) Pack A）：`K1` 在 `deepseek` 与 `gpt-4o-mini` 三轨均判 `KILLED`，`gemini` 的自写草稿对照因缺测为 `INCONCLUSIVE_MISSING`。[`q14-open-probe-v1`](../../empirical/agents/q14-open-probe-v1/RESULTS.md) 求解器的 `32/32` 用的是人给的 `240` 条候选电路。没有预设菜单、电路或探针的区分生成仍未定，真人腿不做。
