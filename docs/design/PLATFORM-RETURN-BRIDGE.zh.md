# T1-16 平台返回路径：零公理形式边界与回顾性实证桥接

本文件说明 Route 3 条目 **T1-16**（平台规则收紧、局部监控盲区与返回路径）的形式侧补完，对应零公理 Lean 模块 [PlatformReturn.lean](../../formal/Dao/Alignment/Theory/PlatformReturn.lean)（`Dao.Alignment.Theory.PlatformReturn`）。

> **衔接说明：** 外部回顾性实证线 [`T16-PLATFORM-RETURN-V1`](../../empirical/external/t16-platform-return-v1/RESULTS.md)（整合设计见 [`T16-PLATFORM-RETURN-INTEGRATION.zh.md`](T16-PLATFORM-RETURN-INTEGRATION.zh.md)）已按协议止于 Gate 0 **`SUPPLY_LIMITED`**（未过硬闸门：`G0_DIFF`、`G0_OBS_i_A_Pre`、`G0_IRR`；Stage 2 结局数据未抓取、未评分）。先读[勘误](../../empirical/external/t16-platform-return-v1/ERRATUM.md)：五起事件缺有效公告，去掉后五道硬闸门全不过，Stage 1 文件里有 `t0` 之后的信息，编码与裁定都由 AI 运行完成。本模块 `PlatformReturn.lean` 与整合线的 `PlatformReturnDynamics.lean` 等 4 个扩展模块没有同名定理，但内容有重叠，例如 `独 ⊭` 部分套用的是同一条内核定理。本模块先写成，早于编码结果；那 4 个写于编码员 A 的预检已有一道硬闸门未过之后。

## 1. 问题来源与已撤回的弱靶子

归档文献 `archive/v1-final:_process/research/2026-10-05-generative-foundation-review/foundation-assessment/MARKET-INTERNET-DEGENERATION.md`（简称 `MID-2026-10`）§§3、9 根据 Ren 的外部性纠正，正式撤回了过弱的检验靶子——仅凭「平台营收增长与第三方路径关闭并存」，传统静态外部性即可解释，不足以区分内生递归退化机制。该文 §§50–52（L723–L744）标出两项未闭合缺口：(i) 真实的过渡安排与旧承担，缺的是公开契约、费用与实施记录，(ii) 下游适应/退出如何反馈至平台规则维持与再修改的**返回方向**。两项缺的都是证据，本模块没有闭合任何一项。

## 2. 四项零公理形式边界（`Init` + 内核 `FiniteLog` / `Boundaries`，`#[]` 公理）

| 命题组 | `PROTOCOL.md` 锚点 | `PlatformReturn.lean` 主要定理 | 形式结论（零浮点、零评价词） |
|---|---|---|---|
| **弱靶子不可辨认** | `MID-2026-10` §§3, 9 | `weakTargetCompatibleWithStaticExternality`、`weakTargetRefutesExactMechanismCert`、`weakTargetSoundAlarmPassesStatic` | 在给定相同可观记录（`revBefore = 667 < revAfter = 804 ∧ pathClosed = true`）却赋予不同机制标签的一对**预设记录**上，仅读弱靶子摘要的任何分类器不可能区分两个标签（直接调用 `Boundaries.agreeRefutesExactClassifier`）。这是条件观测歧义边界，不从独立动力学推导因果生成。 |
| **`A5` 商空间局部健康盲区（`验 ⊭`）** | `H_PB` / `T4` / `A5_local_health_pass` | `a5QuotientSplitRefutesExactCert`、`a5ExactRange`、`witnessPairWithinOneTenth`、`a5ConcretePrefixSplit`、`a5SoundAlarmPassesTighten`、`a5RefutesExactReturnCert`、`rawPrefixCertifiesWitnessPair` | 固定无参布尔商规则（`A1 ≥ 0 ∧ A4 ≥ -1/20`）把分岔前原始值相异（但满足 `1/10` 邻近容差）的两条轨迹合并为 `[true, true]`，终点却分岔至 `rollbackOrOpen`（`-1`）与 `tightenFurther`（`+1`）；直接实例化 `FiniteLog.splitPassesBad` 与 `splitRefutesExactCert`。对比：`rawHealthPrefix` 在同一二元见证类上无分裂，借 `exactRangeOfDecidable` 存在精确证书。 |
| **制衡阈值与差异流失（`H_SC`）** | Block B `S_recourse`、`C3`、`Y = X * D` | `scoreNumLeSix`、`regimesDisjoint`、`classifyRegimeLowIff`、`classifyRegimeHighIff`、`removingOpenExportDropsScore`、`reversibleVsLockedSeparation`、`thresholdCrossingWitness`、`selectiveExitMasksLatent`、`selectiveExitWitness`、`retainedMinusIttIsAlgebraicIdentity` | 精确整数分子编码（`0..6`）证三体制互斥完备；去除开放导出（`B1a`）严格降低 `scoreNum` 1 单位；`reversibleVsLockedSeparation` 说的只是 `exitCost ≤ recourseCap` 与 `recourseCap < exitCost` 不能同时成立，「可逆」与「锁定」是给两种情形起的名字。退出（`D = 0`）抹平潜变量 `X`；并证 `retPos * nRet < retPos * (nRet + nExit)` 为代数恒等式，说明为何 `PROTOCOL.md` §2.3 撤回 `r_ret - r_ITT > 0` 作为假说检验。 |
| **混杂不可辨认与规范开放（`独 ⊭`）** | `H_RP_PRED` 因果边界、`C4`、`THEWAY.md` | `confounderProducesIdenticalPrediction`、`predictiveAssociationRefutesEndogenousCert`、`upstreamTagSeparatesWitness`、`tighteningLawParamIndep`、`tighteningDynamicsCannotEntailIllegitimacy`、`tighteningDynamicsRefutesClosedNormCert`、`dynamicsCannotCloseNormativeGap` | 两个构造子显式赋予相同的 `(regime, outcome)` 映射而赋予不同 `hasEndogenousReturn` / `exogenousRegulator` 标签：形式化证明的是**给定同观测摘要时的条件不可辨认边界**（`M_RP` 误差为零亦不能分离标签），而非由独立机制推导混杂生成；`upstreamTagSeparatesWitness` 仅证两个抽象枚举构造子相异（不核验上游证据本身）。规范开放部分经 `Boundaries.paramIndepOfDynamics`、`ParamIndep.cannotEntail`、`paramIndepRefutesClosedCert` 与 `notStrictlyWeaker` 证：收紧动力学本身推不出规范不正当。 |

## 3. 预测关联 vs 因果识别 vs 规范判断的严格边界

1. **实证预测 ≠ 因果闭环：** 本研究已停，不降槛重开 `v2`。即使将来另立的前瞻研究里 `S_recourse → R_e` 显著胜过 `R1`/`R2`/`B0`，也**仅支持事前底座结构的样本外预测关联**，绝不能排除外生监管/公共标准压力同时驱动高事前制衡与事后回调的混杂路径（对应 `confounderProducesIdenticalPrediction` 与 `predictiveAssociationRefutesEndogenousCert`）。
2. **上游因果证据须单列：** 任何向内生递归返回推进的主张，必须由 `C4_return_channel_evidence` 账本中的一手决策信道记录单独承担；缺乏直接上游记录的环节维持 `unmapped_yet`。
3. **回顾性局限：** `T16-PLATFORM-RETURN-V1` 属于回顾性冻结预注册对照（`2018–2024` 结局已公开），**不是**前瞻性双盲实验；目前已在 Gate 0 诚实止于 **`SUPPLY_LIMITED`**（见 [`RESULTS.md`](../../empirical/external/t16-platform-return-v1/RESULTS.md)），本形式模块不预支任何实证结论。
4. **规范评价独立（`独 ⊭`）：** 观测到收紧触发器（`TRIG-1..5`）、价格上涨或持续收紧，逻辑上均推不出「收费/改规必然不正当」或「平台必须永久免费维护」。价值取舍须在显式规范承诺下独立论证。

## 4. 核验范围与未覆盖项

- **本机最小核验：**
  - `(cd formal && ./lakew build Dao.Alignment.Theory.PlatformReturn)`
  - 通过 `./lakew env lean --stdin` 对模块全部 30 条顶层定理核验 `#print axioms`，均报告 `does not depend on any axioms`（`#[]`）。
  - `python3 -B -O formal/scripts/check_architecture.py` 在合入 `formal/Dao/Alignment.lean` 与 `formal/layers.toml` 后通过（exit `0`）。
- **明确未运行 / 不属本模块：** 未运行全量 `./lakew build`、`./lakew test`、`run_wen4_all.mjs` 或 `T16-PLATFORM-RETURN-V1` 的 Stage 2 实证评分；写本模块时未改 `docs/LOOP.md` 与 `empirical/TESTS.{zh.,}md`，后者此后已登记 T1-16 实证条目。
