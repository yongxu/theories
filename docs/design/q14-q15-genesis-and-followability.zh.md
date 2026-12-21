# `Q14` 内生区分生成与 `Q15` 条件代际可跟随性（Direction B）

> **状态说明（`DE-30` / `DE-31` 诚实边界）：** 本档案汇总 Direction B 围绕 `Q14`（无标签区分的内生生成）、`Q15`（条件代际可跟随性「被 follow」）及联合 `Q10 + Q14 + Q15` 的形式化定理（严格 `#[]` 零公理、零 `.injEq` 豁免）与受控精确有理数压力测试套件。**受控压力测试（Part I）≠ 现实/外部大模型验证（`DE-31`）**：前瞻性外部多模型/人类流水线（Part II）当前保持 **`PENDING_LIVE_RUNS`**（[`live_runs_ledger.jsonl`](../../empirical/agents/q14-q15-genesis-followability-v1/live_runs_ledger.jsonl) 严格为 `0` 字节），同题族存在泄漏，采集前须另版冻结，见[勘误](../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)。

---

## 一、回答了哪些原问与旧有缺口

1. **`Q14`（谁学会了辨认，该问什么又是谁选的？）** [旧提议](../../history/explorations/direction-review-20261216/organizing-action/FUTURES.md#L146-L162)要解释读法的形成。现有证明把两种处境分开。两态的粗读数 `q` 一样，余迹 `m` 不同，读出 `(q,m)` 就能分开。若连余迹也相同，另给一个操作 `p`，可以判明何时来得及按操作后的答复分别行动。读哪一项、试哪个操作、能否熬过第一次试错，仍要另证。[原例里试错以后还有下一次吗？](WHO-CAN-CORRECT-WHOM.zh.md#first)
2. **`Q15`（后来者凭什么接得下去？）** [代际交接](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean)把[共同实践的五个条件](operator-fiber-full-picture/03-harmony-music-and-living-practice.md#L138-L148)放在同一个过程中。公开材料能告诉后来者当前处于哪种模式。接着能否选出合法行动、储备能否撑到修订完成、下一次交接能否照原定次序发生，各有条件。见[同一份材料，两个不同的时刻](#handoff-order)。
3. **联合 `Q10 + Q14 + Q15`**　在[公共池实验 C](../../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md#commons-replay)中，程序为四个参与者统一选行动，联合策略把耗量估计留给下一代。[事后复算](CONCERN-AND-REVISION.zh.md#commons)分开了能否更新和标记是否提供新消息。

---

## 二、`Q14` 形式化主干：[`DistinctionGenesis.lean`](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean)

模块头声明 `set_option genInjectivity false`，仅导入 `Dao.Core.*` 与 [`Dao.Alignment.TimelyObservation`](../../formal/Dao/Alignment/Theory/TimelyObservation.lean)，全模块 `173` 项声明通过 `#[]` 零公理且零 `.injEq` `propext` 扫查。

### 2.1 Part I — 三道不可能之墙（反过家家边界）

| 定理 | 行号 | 证明内容 |
|---|---|---|
| `coarseRewriteCannotEscapeCollapse` | [L87](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L87) | 若 `(q s₁, m s₁) = (q s₂, m s₂)` 且 `contOk` 分裂，则任意 `k` 步内部重写 `iterMap rewrite k` 与任意读出 `readout` 仍坍缩两态；一切无误报布尔警报必放行 `s₂`（`FiniteLog.splitPassesBad`），不存在精确前缀证书（`FiniteLog.splitRefutesExactCert`），且不构成 `Continuation.ExactSummary` |
| `coarseRewriteStatefulCannotEscapeCollapse` | [L137](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L137) | 推广至携带局部暂存记忆 `w₀ : W` 的有限次内部迭代 `iterMap rewrite k (q s, m s, w₀)`（`rewrite : Q × M × W → Q × M × W`）：当 `(q s₁, m s₁) = (q s₂, m s₂)` 时，第 `k` 步读出仍坍缩两态，无误报布尔警报必放行 `s₂` 且不存在精确前缀证书 |
| `lumpedInterventionCannotSeparate` | [L233](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L233) | 若所有可选探测动作在两态上的可观测延续序列一致，则有界自适应寻觅 `h` 步内同样无法分辨 |
| `lumpedFiberInterventionCannotSeparate` | [L269](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L269) | 对整个未分化纤维内的状态同样成立不可分离性 |
| `externalStopBitReproducesOutcome` | [L317](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L317) | 纯外部停止位 `stopAt T t`（事先给定阈值 `T`）即可一模一样复现「何时停止/通过」的外部表象，**不能**把结果推给内在思想生成 |
| `externalStopBitDefeatsTraceCertification` | [L352](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L352) | **2026-12-21 撤回作为存在例的解读。** 前一条已经给出所有时刻的状态相等。本条还要求同一条轨迹性质一真一假。若该性质尊重逐时相等，前提相矛盾。保留条件推导，不能据此称有这样一对轨迹。[复核](WHO-CAN-CORRECT-WHOM.zh.md#lean) |

### 2.2 Part II — 无标签矛盾驱动的区分涌现与边界

| 定理 | 行号 | 证明内容 |
|---|---|---|
| `distinctionEmergenceIff` | [L389](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L389) | 对给定 `q s₁ = q s₂` 与 `contOk s₁ a ≠ contOk s₂ a` 的两态：（1）存在读出 `f : Q × M → R` 分离 `s₁, s₂`，当且仅当 `m s₁ ≠ m s₂`；（2）若 `m s₁ ≠ m s₂`，则 `StrictlyFiner (promoteQuotient q m) q ∧ promoteQuotient q m s₁ ≠ promoteQuotient q m s₂`（单向蕴含 `StrictlyFiner`） |
| `distinctionEmergenceResolvesContradictionIff` | [L418](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L418) | 把同 `q` 纤维上的 `contOk` 反例对提升为分离商，恰当且仅当 `m` 在该反例对上取值不同 |
| `failurePromotesSeparatingProbeIff` | [L499](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L499) | 处理直接提升 `(q, m)` 后仍坍缩 `s₁, s₂`（`promoteQuotient q m s₁ = promoteQuotient q m s₂`）且无单一未探测动作能同时满足两态 `OK` 的情形：在 `{s₁, s₂}` 上存在及时且可负担的依观纠偏策略 `π : O → A`（`TimelyContingentCorrection`），恰当且仅当探针 `p` 在两态上安全（`probeSafe`）、探测后观测分离 `obs (step s₁ p) ≠ obs (step s₂ p)`，且两态各自存在至少一个 `TimelyOK` 动作（直接由 `m s₁ ≠ m s₂` 分离的情形见 `distinctionEmergenceIff` / `distinctionEmergenceResolvesContradictionIff`） |
| `separatingProbeFailsWhenReserveOrDeadlineExhausted` | [L555](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L555) | 余量不足或错过截止期限时，即使探测分化出了区分，纠偏仍失败 |
| `timelyProbeLiftBridge` | [L579](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L579) | 给定 `ProbeSpec`，复用 `TimelyObservation` 判别同一格中何时可按答复及时纠偏。未推导探针从何而来 |
| `concreteUnlabelledDistinctionWitness` | [L702](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L702) | [预先写好的策略](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L650)根据余迹选择 `keep` 或 `adapt`，对两个起点都能守住并恢复。这里没有寻找新探针 |
| `concreteTraceErasedStaysBlind` | [L748](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L748) | 抹去余迹后，只对同一输入反复改写分不开这两个起点，依此选首步也不能两边都成功。若另能读出行动成败，`keep` 的成败已经分开两态，但失败一边无法恢复。见[失败之后](WHO-CAN-CORRECT-WHOM.zh.md#first) |
| `concreteRefinedDistinctionStillFailsUnderNewShift` | [L776](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L776) | `DE-30` 非完备见证：一次提升后的新商 `q' = (q, m)` 遇到第三维正交新漂移时依然失灵 |

### 2.3 Part III — `独 ⊭` 边界

- `discoveryCostLawParamIndep`（[L839](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L839)）与 `revisionThresholdNotEntailed`（[L847](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L847)）：实例化 [`Boundaries.ParamIndep.notEntails`](../../formal/Dao/Core/Kernel/Boundaries.lean)，证明「能发现差异」的动力学规律不蕴含「应当付出代价去修订/采纳」的规范取舍（当修订代价跨越预算门槛时两边选择分裂）。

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
4. **Part II 前瞻外部实时协议（`PENDING_LIVE_RUNS`）：**
   - **2026-12-21 复查。** 旧[评分器](../../empirical/agents/q14-q15-genesis-followability-v1/score_live_runs.py#L797)即使没有交接存活观测也可能报 `PASS_ALL_LIVE_GATES`。这不能充当交接有效或真人参与的凭据。另版采集前，要能从评分输入以外认出原应观察的交接，保留缺测与退出。[少报一次失败就足以翻转判断](WHO-CAN-CORRECT-WHOM.zh.md#missing)。
   - [`LIVE_LLM_HARNESS_SPEC.json`](../../empirical/agents/q14-q15-genesis-followability-v1/LIVE_LLM_HARNESS_SPEC.json) 冻结 `K1`–`K3` 判负停机门与全部 `19` 项 `required_record_fields`；[`live_runs_ledger.jsonl`](../../empirical/agents/q14-q15-genesis-followability-v1/live_runs_ledger.jsonl) 当前严格保持 `0` 字节（`SHA-256 = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`），旧规格沿用 `dual_channel_routing_v1`。须先另版冻结经核对无答案泄漏的题面和独立评分办法，再经授权采集。
