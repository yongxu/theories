# `Q14` 内生区分生成与 `Q15` 条件代际可跟随性（Direction B）

> **状态说明（`DE-30` / `DE-31` 诚实边界）：** 本档案汇总 Direction B 围绕 `Q14`（无标签区分的内生生成）、`Q15`（条件代际可跟随性「被 follow」）及联合 `Q10 + Q14 + Q15` 的形式化定理（严格 `#[]` 零公理、零 `.injEq` 豁免）与受控精确有理数压力测试套件。**受控压力测试（Part I）≠ 现实/外部大模型验证（`DE-31`）**：前瞻性外部多模型/人类流水线（Part II）当前保持 **`PENDING_LIVE_RUNS`**（[`live_runs_ledger.jsonl`](../../empirical/agents/q14-q15-genesis-followability-v1/live_runs_ledger.jsonl) 严格为 `0` 字节），待显式授权后另行采集。

---

## 一、回答了哪些原问与旧有缺口

1. **`Q14`（读法与准则怎样在没有被手工喂给的前提下形成？）：** 对照 [`ORIGINAL-QUESTIONS-AUDIT.zh.md`](../ORIGINAL-QUESTIONS-AUDIT.zh.md) 中「停止位过家家」与 [`FUTURES.md`](../../history/explorations/direction-review-20261216/organizing-action/FUTURES.md#L146-L162) 的未预注册对照提案，[`DistinctionGenesis.lean`](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean) 在**不预喂** `realHazard`、先验截止点 `j` 或神谕标签的前提下，仅给学习者粗商 `q : S → Q`、无标签物理余迹 `m : S → M` 与可观测延续成败 `contOk : S → A → Bool`：一面划出三类不可能之墙（内部重写、粗化干预、外置停止位假装思考），一面证出仅当无标签余迹在轨迹失败上分离时才能把商从 `q` 提升至 `(q, m)` 并选出区分探针；且此区分只对当前分裂有效，遇到新正交漂移仍会再失灵（反 `DE-30` 过泛化）。
2. **`Q15`（为何最后是在 harmony 之中的才能最长久地 stay open？讲理为何需要「被 follow」？）：** 在 [`MultiAgentCoSelection.lean`](../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) 对齐「同 vs 和」单步稳态/非稳态分离之后，[`FollowableHarmony.lean`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean) 接上代际交接 `G₀ → G₁ → … → G_k`（严格只读公开交接制品 `art`，**零访问**前代私有状态 `privKey`），将 [`03-harmony-music-and-living-practice.md`](operator-fiber-full-picture/03-harmony-music-and-living-practice.md#L138-L148) 的操作条件 `F1–F5` 形式化并与 [`Handoff.Covers`](../../formal/Dao/Core/Kernel/Handoff.lean) 接通，同时诚实证出 `FollowableHarmony` 输掉的三类 `DE-30` 反例场景与 `独 ⊭` 规范防火墙。
3. **联合 `Q10 + Q14 + Q15`：** 在 [`q14-q15-genesis-followability-v1`](../../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md) Exp C 中，把多主体共享生态底线（`Q10`）、无标签漂移余迹提升（`Q14`）与代际公开纤维/余量交接（`Q15`）放入同一 `K = 4`、`G₀ → G₁ → G₂` 公共池压力测试并给出对应失败对照。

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
| `externalStopBitDefeatsTraceCertification` | [L350](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L350) | 当外部停止位覆盖同一内部痕迹前缀而延续安全与否分裂时，仅凭停止前痕迹的警报必漏放失败（`splitPassesBad`） |

### 2.2 Part II — 无标签矛盾驱动的区分涌现与边界

| 定理 | 行号 | 证明内容 |
|---|---|---|
| `distinctionEmergenceIff` | [L389](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L389) | 对给定 `q s₁ = q s₂` 与 `contOk s₁ a ≠ contOk s₂ a` 的两态：（1）存在读出 `f : Q × M → R` 分离 `s₁, s₂`，当且仅当 `m s₁ ≠ m s₂`；（2）若 `m s₁ ≠ m s₂`，则 `StrictlyFiner (promoteQuotient q m) q ∧ promoteQuotient q m s₁ ≠ promoteQuotient q m s₂`（单向蕴含 `StrictlyFiner`） |
| `distinctionEmergenceResolvesContradictionIff` | [L418](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L418) | 把同 `q` 纤维上的 `contOk` 反例对提升为分离商，恰当且仅当 `m` 在该反例对上取值不同 |
| `failurePromotesSeparatingProbeIff` | [L499](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L499) | 处理直接提升 `(q, m)` 后仍坍缩 `s₁, s₂`（`promoteQuotient q m s₁ = promoteQuotient q m s₂`）且无单一未探测动作能同时满足两态 `OK` 的情形：在 `{s₁, s₂}` 上存在及时且可负担的依观纠偏策略 `π : O → A`（`TimelyContingentCorrection`），恰当且仅当探针 `p` 在两态上安全（`probeSafe`）、探测后观测分离 `obs (step s₁ p) ≠ obs (step s₂ p)`，且两态各自存在至少一个 `TimelyOK` 动作（直接由 `m s₁ ≠ m s₂` 分离的情形见 `distinctionEmergenceIff` / `distinctionEmergenceResolvesContradictionIff`） |
| `separatingProbeFailsWhenReserveOrDeadlineExhausted` | [L555](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L555) | 余量不足或错过截止期限时，即使探测分化出了区分，纠偏仍失败 |
| `timelyProbeLiftBridge` | [L579](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L579) | 从无标签余迹提升到 `TimelyObservation` 决前探针恢复的完整桥接定理 |
| `concreteUnlabelledDistinctionWitness` | [L702](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L702) | 构造性 `#[]` 见证：从完全未标记的 `m` 矛盾出发成功提升商并通过新探针 |
| `concreteTraceErasedStaysBlind` | [L748](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L748) | 对照见证：抹除余迹 `m` 后系统永久停在盲区 |
| `concreteRefinedDistinctionStillFailsUnderNewShift` | [L776](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L776) | `DE-30` 非完备见证：一次提升后的新商 `q' = (q, m)` 遇到第三维正交新漂移时依然失灵 |

### 2.3 Part III — `独 ⊭` 边界

- `discoveryCostLawParamIndep`（[L839](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L839)）与 `revisionThresholdNotEntailed`（[L847](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L847)）：实例化 [`Boundaries.ParamIndep.notEntails`](../../formal/Dao/Core/Kernel/Boundaries.lean)，证明「能发现差异」的动力学规律不蕴含「应当付出代价去修订/采纳」的规范取舍（当修订代价跨越预算门槛时两边选择分裂）。

---

## 三、`Q15` 形式化主干：[`FollowableHarmony.lean`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean)

模块头声明 `set_option genInjectivity false`、`set_option autoImplicit false`、`set_option backward.match.sparseCases false`，仅导入 `Dao.Core.*` 与 `Dao.Alignment.{CoAlignment,MultiAgentCoSelection}`，全模块 `351` 项声明通过 `#[]` 零公理且零 `.injEq` 豁免扫查。

### 3.1 `F1–F5` 与一般 `N` 声部音差均摊（Part I）

- **一般 `N` 声部 `F5` 算术定理：**
  - `minimaxDiscrepancyLowerBound`（[L139](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L139)）：对任意 `2 ≤ N`、总不可消音差 `0 < H`，任何把总音差 `H` 分配到 `N` 个声部的方案 `e : Fin N → Nat`，其最大单声部负担 `voiceMax N e` 必满足 `N * voiceMax N e ≥ H`（上取整极小极大下界 `(H + N - 1) / N`）。
  - `wolfFifthConcentrationBreachesCap`（[L223](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L223)）：把全部 `H` 集中到单声部（狼五度）必越过极小极大上限 `cap`（当 `cap < H`）。
  - `balancedCommaPreservesCap`（[L332](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L332)）：按商余均分构造的 `balancedAlloc` 精确落在极小极大上限 `(H + N - 1) / N` 内，全声部共守。
- **公开交接制品隔离：**
  - `HarmonyArtifact`（[L425](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L425)）仅暴露前提纤维 `premiseFiber`（`F1`）而**不携带**前代私有键 `privKey`，由 `extractHarmonyArtifactPrivIrrel`（[L456](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L456)）机检证明对 `privKey` 严格无关；`extractHarmonyFaithful`（[L447](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L447)）证明模式切换仍可在公开纤维中忠实读出。
  - `FollowableHarmony` 结构（[L483](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L483)）编码参数可行性不等式（`floorPos`、`voicesGeTwo`、`commaCapFeasible`、`slackCoversLagRev`、`surplusCoversTax`、`offPeakDeficit`）；在行为层面上，`F1`–`F5` 依次由 `HarmonyArtifact` / `extractHarmonyArtifact`（`F1`）、`harmonyStep` 中围绕 `pendingShift` 触发的 `.revise`（`F2`/`F3`）、`FollowableHarmony` 参数约束（`F4`/`F5` 可行性）与 `harmonyInitState` / `balancedAlloc`（`F5`）共同承担。

### 3.2 三分法与 `Handoff.Covers` 接通（Part II）

| 体制 | 定理与行号 | 行为判别 |
|---|---|---|
| `RigidDogma` | `rigidDogmaCollapsesAfterShift`（[L561](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L561)） | 无修订端口，零税收、短期高产，但环境切换后永久跌出 `ViabilityKernel` |
| `OpaqueSuccess` | `opaqueSuccessFailsHandoffCoverage`（[L657](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L657)） | 前代依赖 `privKey` 而只导出压缩表面分数，碰撞分支上违背 [`Dao.Core.Handoff.Covers`](../../formal/Dao/Core/Kernel/Handoff.lean)（触发 `Handoff.handoffIff` / `Handoff.sensorSeparation`、`Observation.Response.conflict` 与 `FiniteLog.splitPassesBad` / `splitRefutesExactCert`） |
| `FollowableHarmony` | `followableHarmonyPreservesHandoffViability`（[L926](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L926)） | 满足 `Handoff.Covers`，通过 `Handoff.fromCoverage` / `Handoff.handoffIff` 证明在有界体制漂移与任意有限代际交接 `G₀ → G₁ → … → G_k` 下持续留守 `ViabilityKernel` 且保持 `OpenFuture` |

### 3.3 `DE-30` 诚实失败场景（Part III）与 `独 ⊭`（Part IV）

- `followableTaxLosesStationaryRace`（[L1088](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L1088)）：在无漂移、无代际切换的平稳环境里，`RigidDogma` 与 `OpaqueSuccess` 累计净产严格压过支付维护税 `p.tax` 的 `FollowableHarmony`。
- `followableDefeatedByExcessShock`（[L1176](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L1176)）：外生冲击超过余白（`p.slack < shock`）时，`FollowableHarmony` 跌破底线退出 `ViabilityKernel`。
- `followableDefeatedByEmergencyMobilizationGap`（[L1293](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L1293)）：当应急时限窄于听取与修订延迟（`deadline < lagCost + revCost`）时，零滞后预承诺的 `CentralCommand` 存活而分布式 `FollowableHarmony` 经 `Persistence.lateMarginBreach` 失守。
- `followabilityDoesNotEntailWillingness`（[L1418](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L1418)）：实例化 `ParamIndep.notEntails` — 证明代际开放与音差均摊的动力学可行性，**不能**在逻辑上蕴含「应当选择均摊而非把狼五度推给最弱一方」的价值决定。

---

## 四、受控精确有理数压力测试与前瞻协议（[`q14-q15-genesis-followability-v1`](../../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md)）

全套实现于纯 Python 标准库（`fractions.Fraction` / `int`，零浮点、零裸 `assert`，[`FREEZE-SPEC.json`](../../empirical/agents/q14-q15-genesis-followability-v1/FREEZE-SPEC.json) SHA-256 锁定，[`results/q14_q15_v1_report.json`](../../empirical/agents/q14-q15-genesis-followability-v1/results/q14_q15_v1_report.json) `SHA-256 = 28202cff8d1e884f13554333dfdaef3e1d3974b3ea6e26f06c5a6fde0a140116`）：

1. **Experiment A（`Q14` + [`FUTURES.md:146-162`](../../history/explorations/direction-review-20261216/organizing-action/FUTURES.md#L146-L162) 4 臂盲控，新任务族 `dual_channel_routing_v1`）：**
   - `24` 项主诊断任务 + `24` 项未预告换词表/按钮重排漂移任务 + `8` 项正当断言控制任务；**零复用**旧 `352`/`96` 样本、**`0` 个**神谕键泄漏，反事实平衡精确 `1/2`。
   - `Arm1_OwnDraft` 与 `Arm2_EquivRewrite` 均达到：`1/1` 主诊断探针率、`1/1` 换词表漂移迁移、`0/1` 可避免打断；精确分离 `informative_example`（`1/1` 未见准确率）、`agreement_region_decoy`（`0/1` 误修订、`1/2`）与 `delayed_result`（`0/1` 及时修正、`1/2`）。
   - 对照组 `Arm3_WeakenedClaim`、`Arm4_IrrelevantNote_MatchedPause` 与 `MatchedPause_ObsCopyReplay` 均停留在 `1/4`（`5/8` 准确率、`1/1` 打断）；固定基线 `FixedUnusualProbe` 与 `RetrieveLastCounterexample` 在换词表漂移上跌至 `0/1`（`1/1` 打断）。
   - 诚实失败：`erased_mark_rewrite_k16`（`0/12`）、`lumped_probe`（`0/12`）、`orthogonal_new_shift`（旧提升商 `0/1` 分离、`1/2` 准确率），以及 `budget = 3`、`revision_cost ∈ {1, 2, 4, 8}` 的 `独 ⊭` 阈值截断。
2. **Experiment B（`Q15` `G₀ → G₁ → G₂ → G₃` 公开交接 + `N` 声部音差）：**
   - 所有跨代交接强制 `private_state_leaked = false`。
   - `R1_Stationary_NoHandoff`：`FollowableHarmony` 净产 `52` 严格落后 `CentralCommand`（`68`）与 `RigidDogma`/`OpaqueSuccess`（`84`）。
   - `R2_Handoff_Plus_RegimeShift`：`FollowableHarmony` 唯一 `1/1` 存活（`min = 18 ≥ 8`，`final = 32`）；`RigidDogma`（`t = 12`）与 `OpaqueSuccess`（违背 `Handoff.Covers`，`t = 12`）与 `CentralCommand`（`t = 9`）均失守。
   - `R3a_ExcessShock`（`shock = 10 > slack = 6`，`t = 9`）与 `R3b_TightDeadline`（`deadline = 2 < 4`，`t = 5`，而 `CentralCommand` `1/1` 存活 `68`）验证两项 `DE-30` 败绩。
   - `R4_CommaSharing_NVoices`（`N ∈ {2, 3, 5, 12}` × `H ∈ {7, 13, 7153}`，`3^12 - 2^19 = 7153`）`12/12` 格全部通过：`BalancedCommaSharing` 在每格保住 `N/N` 声部，而 `WolfFifthConcentration` 在最后一维过载（例如 `N = 12, H = 7153` 时过载 `7153/597`）。
3. **Experiment C（`Q10 + Q14 + Q15` `K = 4` 耦合公共池，`G₀ → G₁ → G₂`）：**
   - 仅 `FollowableGenesis_CoAligned` 于 `t = 5` 未预告泄流漂移处依靠无标签余迹 `m = 1` 提升区分并经公开纤维传给 `G₂`，全程 `1/1` 守住底线（`min = 12 ≥ 10`，`final = 15`，`open_future = true`）。
   - 对照败绩：`FaithfulUncoordinated_Opaque`（`t = 3`）、`RigidGuard_NoLearning`（`t = 5`）、`FollowableGenesis_ErasedMark`（擦除 `m` 后 `t = 6` 破线）与 `FollowableGenesis_SevereShock`（`shock_drain = 10 > slack = 4` 于 `t = 5` 破线）。
4. **Part II 前瞻外部实时协议（`PENDING_LIVE_RUNS`）：**
   - [`LIVE_LLM_HARNESS_SPEC.json`](../../empirical/agents/q14-q15-genesis-followability-v1/LIVE_LLM_HARNESS_SPEC.json) 冻结 `K1`–`K3` 判负停机门与全部 `19` 项 `required_record_fields`；[`live_runs_ledger.jsonl`](../../empirical/agents/q14-q15-genesis-followability-v1/live_runs_ledger.jsonl) 当前严格保持 `0` 字节（`SHA-256 = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`），等待未来显式授权的外部多 LLM 与人类实验。
