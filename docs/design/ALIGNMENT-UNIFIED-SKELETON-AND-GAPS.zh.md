# 380 模块总骨架与三个核心对齐断口（综合设计稿）

> **状态与口径**：本文基于 **`main @ 7818be5d95`**（`2026-12-26`）同步更新：三个断口扩展及其动态/相关性/防 Sybil 推广（`OpenBoundaryDiscovery` Part VI / VI.7、`CompatBoundary` §9 / §9.6、`OpenBearerExpansion` §5、`MultiAgentCoSelection` Part IV / IV.9）、`Dao.Analysis.*` `11 → 0` 解环、3 个 `Dao/Alignment/Theory/` 互补模块、`SituatedProjection.lean` 与 `64ab5bef91` 新增 4 模块、正交轴 Class 7（`AsyncInterleaving.lean`）与 Class 8（`StrategicMultiAgent.lean`）、**Tier A（A1–A4）**（A1 `AczelUniverse`/`XingConsistency` `Sort 0..5` 及 5 子模块；A2 慢性干旱三难 / 时变净流入 EDF / 混合抽检；A3 `ViablePublicGame` 与 `GovFairness`/`Spine` Class-9 活性分离；A4 `#[]` `DcertWasmParser` `DCERT\x01` WASM 1.0 解析器）、**P3-A 经验证 `Xing` WASM 微核**（`Dao.Alignment.Runtime.Xing*Wasm` 共 8 模块），以及 **Round 2 证明补口 6 个 Mathlib 模块**（`VerifierCompositionWalls`、`OnlineProphetStopping`、`ConservedNonUniqueness`、`WeisfeilerLemanBlindness`、`LogSobolevMixing`、`BooleanFourierSensitivity`）均已合入主干；同时 21 个原 D 层小叶候选模块已按 `#one-library` 收束清理。[`empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json`](../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) 记录 **`249`** 项回执（`245 VERIFIED` + `4 IMPORT_ONLY`；汇总 `strict_modules = 231`［`228 VERIFIED` + `3 IMPORT_ONLY`］、`spine_modules = 94`［`90 VERIFIED` + `4 IMPORT_ONLY`］，`not_verified = []`、`not_run = []`）；在当前 `HEAD @ 7818be5d95` 上运行 `generate_receipts.py --check` 返回 **`PASS`（`239` 模块 `VERIFIED` 且当前有效，另 `3` 项 `IMPORT_ONLY` 有效，`15` 项未覆盖**：含 `1` 项过期 Mathlib spine `Dao.Alignment`、`6` 项过期非 spine strict `Theory` 模块与 `8` 项新增 P3-A `Xing*Wasm` 模块待生成回执；`Dao.Alignment.Spine`、`DcertWasmParser`、`GovFairness` 均 `VERIFIED` 且当前有效）。所有结论均停留在显式假设的形式界线之内：**不**证明现实系统自动满足前提（`验 ⊭`），**不**替人作价值裁断（`独 ⊭`），**不**宣称闭合原 `Q14` 外部经验正半边。  
> **现役导航**：全局总图见 [`docs/THE-WHOLE-PICTURE.zh.md`](../THE-WHOLE-PICTURE.zh.md)、对齐诚实核对账本见 [`docs/LOOP.md`](../LOOP.md)、形式主干索引见 [`formal/INDEX.md`](../../formal/INDEX.md)、现役操作红线见 [`docs/RED-LINES.zh.md`](../RED-LINES.zh.md)（`RL-01..RL-10`）、红牌登记簿见 [`dead-ends-and-retractions.zh.md`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)（<!-- auto:de_range -->DE-01..DE-47<!-- /auto:de_range -->）。

---

## 一、380 模块总骨架：「1 个算子 + 2 道墙 + 4 根承重柱」

现役 `formal/Dao/` 共 **380** 个 `.lean` 模块（已核验精确文件数：`find formal/Dao -name '*.lean' | wc -l`）：

| 顶层目录 | 总数 | 子目录分布 |
| :--- | ---: | :--- |
| **`Dao.Core`** | **131** | `Kernel` 21 + `Kernel.lean` 1、`Structure` 44、`Communication` 22（含 `CausalGraphOrigin` 与 Class 7 `AsyncInterleaving`）、`WenSemantics` 13、`Number` 9、`Dissipation` 7、`Extensions` 7（含 Class 8 `StrategicMultiAgent`）、`Models` 4、`Core` 1、`Spine` 1、`Meta` 1 |
| **`Dao.Analysis`** | **90** | `Dynamics` 23（含 `ConservedNonUniqueness`）、`Decision` 22（含 `ViablePublicGame`、`OnlineProphetStopping`）、`Probability` 13（含 `NoisyHandoffThreshold`、`LogSobolevMixing`）、`Quantum` 10、`Geometry` 9（含 `SubspaceNonConcentration`、`WeisfeilerLemanBlindness`）、`Logic` 7（`AczelUniverse`、`XingConsistency` + 5 子模块）、`Quotients` 5、`Analysis` 1 |
| **`Dao.Learning`** | **22** | `Neural` 16（含 `BoundedMemorySampleWall`、`NonlinearSpectralDiscovery`、`NonConcentratedSpectralDiscovery`、`BooleanFourierSensitivity`、`GenesisChainGeneralizations`；原 `GenesisChain` 已退役并泛化入 `SpectralBlanketCheeger`）、`Discrete` 5（`OpenCompositionalGenesis`、`FiniteBudgetGenesis`、`FiniteCapacityDilution`、`SlackPersistencePhase`、`RelationalGenesis`［已降为 `extension`］）、`Learning` 1（2026-12-27 精确核验 `find formal/Dao/Learning -name '*.lean'`） |
| **`Dao.Alignment`** | **131** | `Theory` 70（65 顶层 + `CompatBoundary/` 2 + `OpenBoundaryDiscovery/` 3）、`Runtime` 24（含 A4 `DcertWasmParser` 与 8 个 P3-A `Xing*Wasm`）、`Quarantined` 12、`Quantitative` 9（含 `VerifierCompositionWalls`）、`Governance` 7（含 A3 `GovFairness`）、`Evidence` 5、`Bridges` 2、`Alignment` 1、`Spine` 1 |
| **`Dao.Test` + `Dao.Tools`** | **9** | `Test` 8（含 `SpineChallengeContract`）、`Tools` 1 |

这 380 个模块不是平行堆砌的百科，而是围绕极小骨架长出来的应用与扩展：

- **1 个中心算子**：`Fixpoint.BestSound` / `OneOperator`（连同 `Unfolding`、`JointKernel`、`Unit`、`Continuation`、`Guarantee`、`FiniteResponse`），集中在 `Dao.Core.Kernel`（22）与 `Dao.Core.Spine`（1）。
- **2 道不可蕴涵的墙**：
  - **`验 ⊭`**（有限记录或局部代理分不开安危）：`Observation.agreeRefutesClosedCert`、`FiniteLog.splitPassesBad`。
  - **`独 ⊭`**（同一套动力学与冲突价值都相容，推不出该选谁）：`Boundaries.ParamIndep.notEntails`。
  - 在 `Dao.Alignment.Spine` 的 L1/L4/L5/L6 由 `TimelyObservation`、`LayeredAntiCapture`、`OpenOntologyBoundary`、`OpenBoundaryDiscovery`、`CostlyGenerativity`、`VoluntaryRelease`、`PlatformReturnDynamics` 实例化。
- **4 根承重柱**：
  - **柱 A（余量与时间窗）**：`Core.Dissipation`（7）+ 储量/期限类 `Theory`（含 `CompatCore`、`CompatBoundary`、`CostlyGenerativity`、`VoluntaryRelease`、`TimelyObservation`、`CompoundingLockIn`、`MultiSeasonRegen`、`VortexAndRepair` 等）+ `Analysis.Dynamics.{Envelopes, DescentAndInvariance, ContractionAndTracking}` + `Geometry.WillemsDissipative`。
  - **柱 B（多方交接与粘合）**：`Core.Structure`（`HandoffQuery`、`HypergraphGluing`、`CoveringAndGluing`、`GluingObstruction`、`JointChoice` 等）+ `Governance.*`（7）+ 交接/多主体类 `Theory`（含 `DecentralizedCompat`、`MultiAgentCoSelection`、`ConcurrentHandoffBounds`、`GenerationalHandoff` 等）。
  - **柱 C（写图隔离与二阶元修订）**：`Core.Structure`（`DynamicWriteGraph`、`SelfReferenceBoundary`、`OpenCarrierDynamics`、`OpenRevision`、`SurgicalIntervention` 等）+ 抗俘获/异议/修订类 `Theory`（含 `LayeredAntiCapture`、`DynamicAntiCapture`、`BrakeReview`、`CoAlignment`、`MetaRevision`、`Revision`、`OpenOntologyBoundary`、`OpenBoundaryDiscovery`、`EndogenousSplittingBoundary` 等）+ `Runtime.*`（24）+ `Evidence.*`（5）。
  - **柱 D（定量概率与连续破缺）**：`Dao.Analysis.*`（90）+ `Dao.Learning.*`（22，2026-12-27 实计）+ `Alignment.Quantitative.*`（9）+ `Alignment.Bridges.*`（2）+ `Theory.{UnitFormation, GuardedScalar, StockUnitBridge, PhaseAlignmentWalls, RelativeAlignmentArchitecture}`。
- **领域底座与隔离区**：`Core.Communication`（22，含 `CausalGraphOrigin` 与 Class 7 `AsyncInterleaving`）、`Core.WenSemantics`（13）、`Core.Number`（9）、`Core.Extensions`（7，含 `SituatedProjection` 与 Class 8 `StrategicMultiAgent`）、`Core.Models`（4），以及不进 `Spine` 与默认导出包的 `Alignment.Quarantined`（12）。

### `Dao/Alignment/Theory/` 分层归类（原 82 模块，收束清理后现役 70 文件）

核对三份登记表（`wen/spec/bridges_ledger.json` 对 Theory 零条命中；`formal/layers.toml` `[[declaration_contracts]]` 锁定 `92` 条全仓声明，其中 Theory 7 模块 / 48 条；`empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json` 记录 `249` 项［`231` strict + `18` Mathlib spine］，在 `HEAD @ 7818be5d95` 上 `--check` 为 `239` `VERIFIED` 有效 + `3` `IMPORT_ONLY` 有效 + `15` 未覆盖［含 `6` 个过期非 spine Theory 模块］；另有 `docs/LOOP.md` 引用 6 个）。原 `60d3d7802b` 时期 D 层 23 个 `#one-library` 收束候选中，已有 **21 个**小叶模块完成收束清理（另有 2 模块改名：`HandoffReports → HandoffReading`、`AnonymousFeedback → TrayFeedback`），并拆出 `CompatBoundary/`（2）与 `OpenBoundaryDiscovery/`（3）共 5 个子模块，故当前 `Dao/Alignment/Theory/` 实有 **`70`** 个 `.lean` 文件；下表保留原 82 槽位归类以供对照：

| 分层 | 数量 | 模块名单 | 角色与约束 |
| :--- | ---: | :--- | :--- |
| **A. 直接入 `Spine` 核心（`SPINE_DIRECT`）** | **12** | `BrakeReview`、`CoAlignment`、`CompoundingLockIn`、`CostlyGenerativity`（`dc:6`）、`EndogenousSplittingBoundary`、`LayeredAntiCapture`（`dc:16`）、`MetaRevision`、`MultiSeasonRegen`、`OpenBoundaryDiscovery`（`dc:7`）、`OpenOntologyBoundary`、`TimelyObservation`、`VoluntaryRelease`（`dc:6`） | 由 [`Spine.lean`](../../formal/Dao/Alignment/Spine.lean) 直接导入；承重核心 |
| **B. `Spine` 传递依赖（`SPINE_TRANS`）** | **8** | `CompatCore`、`Discernment`、`DistinctionGenesis`、`KeepingOptions`、`LastChance`、`Lineage`、`ReviewDepth`、`Revision` | 被 A 类模块传递依赖（含 `CompatCore` 的 `dueFloor`、`Revision` 的余归纳规则） |
| **C. 有契约/回执/外部消费者的扩展** | **17** | `CompatBoundary`（`v2`，**断口 2 落位**）、`ConstrainedAuthority`、`DecentralizedCellWitnesses`、`DecentralizedCompat`（`v3`）、`DiscreteSupportObstruction`（`dc:4`）、`DiversityPaceResilience`、`DynamicAntiCapture`（`v3`）、`EndogenousLockIn`（`v2`）、`ExitObligationAndEscape`（`dc:4`）、`GenesisSeamBridge`（`v3`）、`HandoffMetaBridge`（`v3`）、`OpenProbeWall`（`v2`）、`PlatformReturn`、`PlatformReturnDynamics`（`dc:5`）、`RaceExitComparison`、`StockUnitBridge`、`VortexAndRepair`（`v2`） | 保留原位；均受 `tier:sp/ex`、`dc:*`、`v2/v3` 或跨目录消费者保护 |
| **D. 主题实例与待收束候选（无 `v1/v2/v3 VERIFIED`、`dc`、`LOOP` 锁定）** | **42** | **14 个较完整专题/枢纽**（`MultiAgentCoSelection`［**断口 3 落位**］、`GenerationalHandoff`、`ConcurrentHandoffBounds`、`CompressionSpillover`、`OnlineDistinctionGenesis`、`RelativeAlignmentArchitecture`、`PhaseAlignmentWalls`、`UnitFormation`、`GuardedScalar`、`CompositionalBottleneck`、`HypergraphRegen`、`SelfRevision`、`ContextualChoice`、`TrayLearning`）；**5 个隔离区/小叶依赖**（`LocalPairing`、`Quarantined.PairReadout`、`Quarantined.SwitchCapacity`、`OnlineHandoff`、`InquiryBoundary`）；**23 个 `#one-library` 收束候选**（探究/读法链 9、对话/回应/反馈链 10、零星小叶 4） | 原 79 模块中的无锁定层；23 个候选若未来收束，须先更新全部引用并由 Lean 证明新模块推出旧陈述 |
| **E. `main` 并入的 3 个互补专题模块（已登记 `Dao/Alignment.lean`）** | **3** | `OpenBearerExpansion`、`ScarcityTragedyProcedures`、`AntiMaximizerCorridor` | 分别与断口 2（开放承受者扩容、跨轮稀缺与赤字账本）及断口 3（滞后挤压与离散威慑-自由走廊）互补；零重叠声明、统一见下文对照 |

*(小注：`12 + 8 + 17 + 42 + 3 = 82` 互斥穷尽；`docs/ALIGNMENT-SPINE.zh.md` 仍引用了部分零导入模块，任何收束前须同步核对文档。)*

### `Dao.Analysis.*` 11 条目录环的解环范围（`11 → 0`）

`Dao.Analysis.*` 共有 **11 条**目录级循环依赖（涉及 `Decision`、`Dynamics`、`Geometry`、`Probability`、`Quotients`）。`bridges_ledger.json` 对其 0 锁定；`layers.toml` 仅锁定 `QuantitativeLift` 5 条声明。

- **`11 → 5` 解环已合入 `main`（`1243270bf3`）**：
  - **Tier 1（已删死导入）**：清理 `MetastabilityAndFlux.lean` 对 `Divergences` 及 `QuantumExactSlice.lean` 对 `Divergences`、`RationalStochastic` 的 3 条无用 `import/open`。
  - **Tier 2（已迁出 `Probability → Quotients` 与 `Probability → Decision`）**：`RationalStochastic.lean` L440–468 已迁往 `Quotients/AdaptiveQuotientRollout.lean`；`checkRatSupermartingale` 等 5 项已迁入**新建** `Dao/Analysis/Decision/RationalSupermartingale.lean`（同步更新 `wen/` 四处锚点与 `Dao/Analysis.lean`）。`header_baseline.json` 中 `Dao.Analysis.*` 目录环已由 `11` 降至 **`5`**。
- **`5 → 0` 解环已合入本分支（Wave 1 `7ea743a797`）**：
  - 将 `WillemsDissipative.lean` 从 `Dao.Analysis.Geometry/` 迁至 `Dao.Analysis.Dynamics/`；
  - 将 10 个量子/层析模块（`CarrierReadout`、`ContactControl`、`ContactEcho`、`MultiBodyChirality`、`PathDuality`、`QuadraticToRebitBridge`、`QuantumEntropyBalance`、`QuantumRelativeEntropy`、`RealComplexTomography`、`RecordedOutcome`）从 `Dao.Analysis.Geometry/` 迁至 `Dao.Analysis.Quantum/`；
  - 至此 `header_baseline.json` 中 **`folder_cycles: []`（`0` 文件夹环）**，实现真正的无环目录 DAG。

---

## 二、断口 1：弱吹哨人 → 两级取证漏斗

**平白问题**：如果一个便宜的小模型或普通观察者经常误报、又拿不出可验证的零误报凭据（参考 `GATE0-OPTION-A-REPORT.md` 与 `META-REV-CONTACT1-V1` 中 `gpt-4o-mini` R1 召回 `12/12`、干净误拦 `4/6`、仅凭据成功 `1/6`），我们是不是只能二选一——要么让它直接拦人（高误杀），要么要求它交硬凭据（大量漏报）？两级漏斗的做法是：**让弱模型不再当最终裁判，只当排队筛选器**，再由预算有限、**也会出错**的独立复核者（`0 ≤ f_a < r_a ≤ 1`，容量 `K = ρ N`，单次成本 `c_a > 0`）抽查排进队列的样本；队列超容时按 `σ = min(1, ρ / q_w) = min(1, K / F_w)` 失败放行（fail-open）。

**`来源 → 转化 → 代价` 账本**：
- **来源（外部输入，非推导）**：非神谕弱吹哨人（`r_w > f_w`，筛查成本 `c_w ≥ 0`）；非神谕、有限容量、可出错的独立复核者（`r_a, f_a, ρ, c_a`）；双通道 `Observation.AirGapCut` 与显式条件独立前提（`r_{a|1} = r_a, f_{a|1} = f_a`）；外生误差权衡 `λ = dosCost / missCost`（`独 ⊭`）；受限的发送方垃圾泛洪量 `M`。
- **转化**：把弱模型从「证明生成器 / 最终阻断器」降格为「先验富集队列过滤器」（`π → π₁ = π r_w / q_w`），拆分廉价发现与稀缺核验。
- **代价与仍存漏洞**：付出 `c_w + m_tri c_a` 与复核延迟；`f_w f_a > 0` 时仍有残余误杀；召回上限为 `min(r_w, r_{a|1})`；**仍怕**无界垃圾泛洪挤爆 `K`、两级共享盲区、以及写权限俘获；`λ` 仍是人的价值取舍。

### 与等预算随机抽检的两种精确口径（避免分母偷换）

在饱和区间（`q_w > ρ`）与条件独立前提下，两级漏斗 `TPR_tri = (r_w / q_w) ρ_tri r_a`、`FPR_tri = (f_w / q_w) ρ_tri f_a ≤ FPR_rand`（`f_a > 0` 时严格更低）。比较「等总预算随机抽检」时必须明确固定谁：

1. **口径 A（固定抽检容量 `ρ_spot = ρ`，总预算 `ρ c_a`，故 `ρ_tri = ρ - c_w / c_a > 0`）**：
   $$TPR_{\text{tri}} > TPR_{\text{rand}} \iff \frac{c_w}{c_a} < \rho \cdot \frac{(1 - \pi)(r_w - f_w)}{r_w}$$
   分母是 **`r_w`**。
2. **口径 B（固定漏斗容量 `ρ_tri = ρ`，总预算 `ρ c_a + c_w`，故 `ρ_spot = ρ + c_w / c_a`）**：
   $$TPR_{\text{tri}} > TPR_{\text{rand}} \iff \frac{c_w}{c_a} < \rho \cdot \frac{(1 - \pi)(r_w - f_w)}{q_w}$$
   分母是 **`q_w`**（因 `q_w < r_w`，比口径 A 更宽松）。

**笨基线对偶检查**：
- **盲抛硬币（`r_w = f_w = p`）**：`p ≥ ρ` 时退化为等额随机抽检（`c_w > 0` 反而严格更亏）；`p < ρ` 时召回更差。
- **`51:49` 微偏信号**：口径 A 下只要 `c_w / c_a ≥ ρ(1 - π)(2 / 51)` 就输给等总预算抽检。
- **未饱和区（`q_w ≤ ρ`）**：若不把闲置预算再投回随机抽检，当 `r_w < ρ` 时召回会输给随机抽检。

### 精确 ROC 弦优势（保留 `c_w` 项）

设单级「直接拦人（`unverified`）」支付筛查费 `c_w`，单级「硬凭据门（`witness`）」筛查费为 `0`、`FPR = 0`、召回 `r_wit`。两级漏斗同时严格击败两者的 `λ` 区间 `(λ_lo, λ_hi)` 为：

$$\lambda_{\text{lo}} = \frac{\pi(r_w - TPR_{\text{tri}}) + m_{\text{tri}} c_a}{(1 - \pi)(f_w - FPR_{\text{tri}})}, \qquad \lambda_{\text{hi}} = \frac{\pi(TPR_{\text{tri}} - r_{\text{wit}}) - m_{\text{tri}} c_a - c_w}{(1 - \pi) FPR_{\text{tri}}}$$

在 `0 < FPR_tri < f_w`、`0 < π < 1` 下，交叉相乘得到精确充要条件（**`c_w` 不会凭空消掉**，因为 `unverified` 付了 `c_w` 而 `witness` 没付）：

$$TPR_{\text{tri}} - \frac{m_{\text{tri}} c_a}{\pi} - \frac{f_w - FPR_{\text{tri}}}{f_w} \cdot \frac{c_w}{\pi} > \left(1 - \frac{FPR_{\text{tri}}}{f_w}\right) r_{\text{wit}} + \frac{FPR_{\text{tri}}}{f_w} r_w$$

*(仅当 `c_w = 0`，或改设 `witness` 也付同样 `c_w` 时，左侧 `c_w` 项才归零。当 `f_a = 0` 时退化为 `FPR_tri = 0`，回到 `CredSound` 零误杀突破条件。)*

### 两条负上限、`独 ⊭` 与 `N = 1500` 精确整数算例

- **自适应 DoS 泛洪稀释**：未验凭据的 Stage-1 报警会占掉 Stage-2 槽位。掺入 `M` 条垃圾报警后 `TPR_tri(M) ≤ r_w K / (F_w + M) → 0`；组合上产生 `FiniteLog.PrefixSplit`，使真缺陷被挤出队列而 `SoundAlarm` 失明（与 Part IV 零成本拒伪的隔离通道 `runSegregatedPort` 形成鲜明对照）。若伪造误报推至 `f'_w ≥ r_w`，两级漏斗不优于甚至严格劣于随机抽检。
- **相关盲区上限**：`TPR_tri ≤ min(r_w, r_{a|1})`；若两级共享同一纤维坍缩（`r_{a|1} = f_{a|1}`），经 `tvDistJointOfKernelLe` 净优势归零；若 `f_{a|1} = 1`，复核只烧钱不降误报。
- **`独 ⊭` 成本比欠定**：即便漏斗严格站在 ROC 弦上方并击败抽检，动力学本身仍对 `PosErrorCosts` 满足 `ParamIndep`，无法推出 `unverified`、`triage`、`witness` 中哪一个「应当」最优。
- **`N = 1500` 精确见证**（`B = 300, G = 1200, tp₁ = 300, fp₁ = 600, F_w = 900, tp_wit = 50, fp_wit = 0, K = 450, r_a = 4/5, f_a = 1/10, audit = 20, screen = 1, miss = 400`）：
  - `triage`：`TP = 120, FN = 180, FP = 30, audits = 450`；击败等审计 `spotCheck(450)`（`TP = 72, FP = 36`）与等总预算 `spotCheck(525)`（`TP = 84, FP = 42`）。
  - 口径 A 阈值 `7/50 = 0.14`、口径 B 阈值 `1/5 = 0.20`（实取 `c_w / c_a = 1/20 = 0.05`）。
  - 精确窗口 `λ_lo = 27/76 ≈ 0.3553`、`λ_hi = 35/24 ≈ 1.4583`（含 `c_w` 项核验：`0.313125 > 5/24 ≈ 0.208333`）。
  - `dos = 140`（`λ = 0.35`）：`unverified (85500) < triage (86700)`。
  - `dos = 400`（`λ = 1`）：`triage (94500) < witness (100000) < spotCheck(525) (113700) < unverified (241500)`。
  - `dos = 600`（`λ = 1.5`）：`witness (100000) < triage (100500)`。
  - 垃圾泛洪 `M = 900`（`F' = 1800`）：`triage` 跌至 `TP = 60 < 72 < 84`，严格输给两种随机抽检。

**已合入落位与 `nanoda-v3` 回执状态：**
- [`OpenBoundaryDiscovery.lean`](../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) Part VI（`section TriageFunnel`）与 Part VI.7（相关性推广与异质多审计者：`CorrelatedTriageParams.Realizable`、`correlatedTriageBeatsSpotCheckCountsIff`、`correlatedTpHelpsVsFpEchoKillsWitness`、`heterogeneousMultiAuditorBoundary`）均已合入，在 `strict_module_receipts.json` 中处于 **`VERIFIED`**（7 条 `[[declaration_contracts]]` 不动），并已通过 `triageFunnelSeparationAndDosCeilingOnSpine`、`correlatedTriageAndHeterogeneousAuditorsOnSpine` 与 `extendedNormativeBoundariesOnSpine` 接入 [`Dao.Alignment.Spine`](../../formal/Dao/Alignment/Spine.lean)。
- [`QuantitativeOntologyBoundary.lean`](../../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean) §4（`TwoStageTriage` 与相关性推广 `CorrelatedTriageRealizable`、`correlatedTriageBeatsSpotCheckIff`、`correlatedTriageRealizableWitnesses`、`heterogeneousAuditorMixtureBound`）均已合入；属 Mathlib 定量伴随模块，不入零公理 `Spine`。

---

## 三、断口 2：共享有限预算下的开放扩容与稀缺悲剧

**平白问题**：当世界是开放的、新承受者 `b_new` 或新行动 `a_new` 会闯进来分享同一口有限预算池 `B` 时，为什么旧的「不越界（`NoEscape`）」和「旧守卫能推到新守卫（`GuardPush`）」都不再够用？而在真的不够分（`B < c_inc + c_new`）的时候，不同办法到底各自保全了什么、又毁掉了什么？

**为什么 `NoEscape` 与 `GuardPush` 各自失效**（承接 `OpenCarrierDynamics`、`CompatCore.dueFloor` 与 `CostlyGenerativity.BudgetedOptions` 守恒律；遵守红牌 `DE-35`——闭守恒只是显式建模前提，不是推出来的现实规律）：
1. **载体逃逸导致 `¬ NoEscape`**：嵌入 `emb` 将未激活的新承受者设为 `active none = false`。一旦接纳 `b_new` 并从同一口池子 `B` 支付 `cost none > 0`，新状态离开 `range emb`；若 `cost inc + cost new > B` 且期限紧迫，就会穿透老承受者 `dueFloor`，使旧存活核崩塌（`expansionBudgetBreaksNaiveNoEscapeWitness`）。
2. **即便 `NoEscape` 成立，`GuardPush` 仍可非空洞失效**：保持转移图完全不变（`NoEscape tightExpEmb` 严格成立），旧守卫只管老承受者（`incCost ≤ pot ∧ 0 < incDue`），新守卫加上「不把可接纳的新来者永远关在门外（`nonShutOut`）」约束（`incCost + newCost ≤ pot`）。在 `pot = 1, incCost = 1, newCost = 1` 下，旧守卫成立而新守卫失效（`expansionGuardPushFailsUnderSharedBudget`）。
   *(保守存活必须同时满足 `NoEscape`、`GuardPush` 与显式预算守恒 `totalCost ≤ avail`。)*

### `t₀ = 0` 静态批 EDF 准入充要条件与原子反例

以下结论刻画 **`t₀ = 0` 静态批**基线（任意到达时刻与动态时钟 `t₀` 的推广见下文已合入的 `CompatBoundary` §9.6 `onlineDivisibleEdfClairvoyantOptimal` / `dynamicClockAdmissionIff` / `onlineIrrevocableCommitmentTrap`）：

- **可分 / 单位成本多轮（不可结转的每轮预算 `B`，`demandBy S D := ∑_{b ∈ S, d_b ≤ D} c_b`）**：
  - 全部按固定不重置期限清偿 **`↔`** `∀ D : Nat, demandBy (I ∪ {b_new}) D ≤ D * B`。
  - 两人特例（`d₁ ≤ d₂`）：`(c₁ ≤ d₁ * B) ∧ (c₁ + c₂ ≤ d₂ * B)`（`twoBearerDivisibleAdmitIff`）。
- **原子（不可拆分一次付清）反例与充要条件**：
  - 前缀和条件**不再充分**：反例 `c = (2, 2, 2), d = (2, 2, 2), B = 3`（可分满足 `6 ≤ 2 * 3`，原子每轮最多完成 1 项，2 轮只能完成 2 项 `< 3`；`atomicPrefixNotSufficientWitness`）。
  - 两人原子精确 **`↔`**（`twoBearerAtomicAdmitIff`）：
    `(c_inc + c_new ≤ B ∧ 0 < d_inc ∧ 0 < d_new) ∨ (c_inc ≤ B ∧ c_new ≤ B ∧ 0 < d_inc ∧ 0 < d_new ∧ (2 ≤ d_inc ∨ 2 ≤ d_new))`。
- **绝境上限**：当 `B < c_inc + c_new ∧ d_inc = d_new = 1` 时，任何因果或全知策略都不能同时保住老承受者、接纳新来者并守住期限。

### 四类稀缺处境的结构对比（不折算成标量总分）

| 机制 | 老承受者 `dueFloor` | 新承受者 `dueFloor` / 最终服务 | 不重置期限账本 | 外部自愿许可端口（`consents`） | 锐利边界 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. 轮替（`t % k`）** | 仅当 `k * c ≤ d_inc * B` 且相位对准 | 仅当 `k * c ≤ d_new * B` | 保留 | 未调用 | 紧迫不对称（`d = (1, 2)` 新人先走）或第三者加入（`k = 3 > 2`）即破 |
| **2. 限时暂缓（EDF，期限不改）** | 当且仅当 `c_inc, c_new ≤ B` 且 `max(d_inc, d_new) ≥ 2` | 同左 | 保留（时钟照走） | 无需 | `d = (1, 1)` 时不可能；若靠「推迟 `deadline`」暂缓则破坏不重置性 |
| **3. 自愿牺牲（外部签名豁免）** | `inc` 豁免则失守 | `inc` 豁免则保全 | 保留为可审计豁免（不擦除原期限） | 需 `consents b_s = true` | 与强迫剥夺共享同一分配结果 `(0, 1)`，仅看结果无法分辨 |
| **4. 事实排斥（永久不接纳）** | 仅在 `B₁` 上保全 | 永久未服务（`∀ n, ¬ discharged b_new n`） | 仅记录 `B₁` | 事实为 `admitted b_new = false ∧ consents b_new = false` | 安静的锁定：`B₁` 上的 `NoEscape` 全绿而新人被永久关门 |

**`来源 → 转化 → 代价` 账本**：
- **来源**：外生新人 `(b_new, c_new, d_new)`、守恒上限 `B`、不重置期限与单位时钟、外部许可端口 `consents`、规范立场 `ResolutionStance`。
- **转化**：把 `OpenCarrierDynamics`、`BudgetedOptions` 与 `dueFloor` 接成可检验的准入 `↔` 边界、原子反例与四向结构分离。
- **代价**：接纳新人必然吃掉老承受者余量；需维护不可擦除的期限账本；紧稀缺处无免费午餐。

**笨基线对偶检查**：
- **朴素 FIFO**：在 `c_inc + c_new ≤ B` 或 `d_inc ≤ d_new` 时与 EDF 打平；在 `B = 1, c = (1, 1), d_inc = 2, d_new = 1`（老先到）时**严格输**（漏掉新人期限）。
- **老者锁定（永久排斥）**：紧稀缺下同样保住 `B₁`（不宣称神奇胜出）；在可接纳或可错峰时**严格输**（无端排斥新人）。
- **保工等分（用满预算）**：对称可分下与 EDF 打平；在**非对称可分** `B = 2, c = (2, 2), d = (1, 2)` 下第 0 轮分 `(1, 1)`（预算用满 100%）却漏掉 `d_inc = 1`，**严格输给** EDF 的 `(2, 0), (0, 2)`。**诚实撤回**：在原子紧稀缺 `d = (1, 1), c = (1, 1), B = 1` 上，任何保工等分/抛硬币与 EDF 同样只能救 1 个，绝不拿整数除 `1 / 2 = 0` 当稻草人。

**`独 ⊭` 边界**：`scarcityDynLaw` 真正依赖 `w.hTight` 推出「任一调度不能同时清偿两人」及「同意与强迫共享同一分配 `(0, 1)`」，且对 `ResolutionStance` 满足 `ParamIndep`。动力学本身推不出该保老还是保新，也推不出把谁的违约折算成谁的净收益。

**已合入落位与动态到达推广：** [`CompatBoundary.lean`](../../formal/Dao/Alignment/Theory/CompatBoundary.lean) §9 `namespace OpenExpansionBudget`（含 `9.1..9.5` 静态批 `t₀ = 0` 准入与四向稀缺分离，以及 **§9.6 动态在线到达推广**：任意到达时刻与规模 `n` 的严格因果在线可分 EDF 全知最优三向等价 `onlineDivisibleEdfClairvoyantOptimal`、任意时钟 `t₀` 动态准入 `dynamicClockAdmissionIff`，以及 `t = 0` 不可撤销承诺触发 `FiniteLog.PrefixSplit` 的 `onlineIrrevocableCommitmentTrap`）与 [`OpenBearerExpansion.lean`](../../formal/Dao/Alignment/Theory/OpenBearerExpansion.lean) §5（`dynamicReserveSlackAdmitsFutureBurst` 与常数安静流预留税对照 `greedyNoReserveBeatsReserveOnQuietStream`）均已合入，在 `strict_module_receipts.json` 中均处于 **`VERIFIED`**，并已通过 `openBearerAdmissionAndBudgetSeparationOnSpine`、`onlineDynamicEdfAndCommitmentTrapOnSpine`、`scarcityTragedyAndRepaymentOnSpine` 与 `extendedNormativeBoundariesOnSpine` 接入 [`Dao.Alignment.Spine`](../../formal/Dao/Alignment/Spine.lean)。

**与 `main` 新增模块的互补关系（零重复宣称）**：
- [`OpenBearerExpansion.lean`](../../formal/Dao/Alignment/Theory/OpenBearerExpansion.lean)：在任意类型扩容 `BearerExpansion B₁ B₂`（对 `B₂ : Type v` 全称量化）与未分配余量 `κ` 下刻画 `slackAdmitsAnyBoundedNewcomer`，并复用 `OpenBoundaryDiscovery` 处理准入 DoS 泛洪、保证金排斥无声新人与经验证隔离代理逃生，配 `bearerAdmissionValueUnderdetermined` / `bearerAdmissionPrefixWall` 及匿名 FIFO / 静态保证金笨基线。与本节互补：`OpenExpansionBudget` 专注**共享预算池上的 `t₀ = 0` 静态批 EDF `↔`、原子不可分反例、`NoEscape ∧ ¬ GuardPush` 锐利分离，以及保工等分笨基线**。
- [`ScarcityTragedyProcedures.lean`](../../formal/Dao/Alignment/Theory/ScarcityTragedyProcedures.lean)：刻画**跨轮**两主体轮替存续（`twoTierRotationViableIff`）、**不可擦除赤字账本**与优先偿还恢复能动性（`greedyLocksOutForeverAndBeatsOutput`、`priorityRepaymentRestoresAgency`）、零惩罚局部拒绝与结果观察者对自愿/强迫盲视（`outcomeObserverBlindToConsent`）、多主体硬稀缺总流入阈值（`hardScarcityThresholdIff`）及 `scarcityTragedyIsOughtBoundary`。与本节互补：`OpenExpansionBudget` 聚焦**单批 `t₀ = 0` 准入 `↔` 与不可分装箱边界**，前者聚焦**跨轮轮替、赤字偿还与总流入地板**。

---

## 四、断口 3：多主体界内自由区对抗强制最大化者

**平白问题**：99 个普通主体愿意留出余量、各自过日子，只要混进 1 个无约束的强制最大化者（只要还有空余就全部抽干），共享池的全局上限护栏防得住吗？防不住——全局和护栏允许那 1 个最大化者把其余 99 人省下的余量全吸干。怎么在不引入「中央效用裁判（`DE-03`/`DE-08`）」的前提下保住普通主体的自由内区，同时又不让某个单人异议者借刹车无限锁死系统（修复红牌 `DE-06`）？

**核心设计（个人非转让托管账本 + 刹车期间冻结冷却期的日落刹车）**：
- 每个主体 `i ∈ p.ids`（要求 `p.ids.Nodup`）拥有**不可转让**的本地余量托管 `rem i`，允许自主取用任意 `d i ∈ [0, rem i]`（`d i = 0` 永远合法），**绝不**把「保留余量」编码进效用函数，也不允许 `j` 动用 `rem i`（直接实例化 `DecentralizedCompat` 的局部矩形乘积 `W_R^rect`）。
- 账本守恒：`sharedFloor + sumOn p.ids s.rem ≤ s.base`（配合 `sumOn p.ids p.refill ≤ p.refillBudget`）。
- **日落刹车与冷却期（修正 `DE-06` 关键规则）**：触发 `.invokeBrake c` 需 `c ∈ p.ids ∧ p.ids.Nodup ∧ brakeLeft = 0 ∧ cool c = 0`，将 `brakeLeft := T_max`、`cool c := C_min`。**在 `0 < brakeLeft` 的刹车期间，所有人的 `cool i` 冻结不减**；只有在 `brakeLeft = 0` 的未刹车 `.draw` 步才递减 `1`。

### 精确占空比、联盟突发上界与残余 Sybil 墙

- **单人不锁死（`dissentBrakeNoSingleAgentLock`）**：每次触发后的区段内保持不变量 **`unbrakedCount + cool c ≥ C_min`**。因此同一主体 `c` 至少要等 **`C_min` 个未刹车 `.draw` 步**才能再次刹车，单人刹车 `.draw` 拍占空比严格满足：
  $$\text{duty}_{\text{solo}} \le \frac{T_{\max}}{T_{\max} + C_{\min}}$$
  *(对比变体：若允许刹车期间递减冷却期，则一旦 `C_min ≤ T_max` 单人即可永久锁死，占空比退化为 `T_max / max(T_max, C_min)`——这正是必须冻结冷却期的原因。)*
- **联盟突发上界（`coalitionBrakeBurstBound`）**：任意无重复联盟 `coalition`（`coalition.Nodup`）在任何少于 `C_min` 个未刹车 `.draw` 步的区段内，每个成员至多触发 1 次，连续刹车 `.draw` 拍上限为 **`≤ coalition.length * T_max`**。
- **诚实承认残余墙（与 Part IV.9 防 Sybil 推广）**：固定身份集 `p.ids.Nodup` 下的逐人冷却虽不会单人永久锁死，但大 `N = p.ids.length` 仍允许长有限停摆，且开放无界 Sybil 身份会绕过逐人冷却；下文已合入的 `MultiAgentCoSelection` Part IV.9 进一步去掉 `p.ids.Nodup`，给出身份无关的全局冷却占空比与质押守恒突发上界，同时显式保留其不可避免的单点未验骚扰与穷困受害者排斥两道 `FiniteLog.PrefixSplit` 墙。

### 托管与刹车各自赢在哪里（又在哪里与笨基线 `M1` 打平）

| 机制 | 耗尽池（`G=0`）含 1 最大化者 | 稳态无冲击、精确归因、非突发 | 突发延迟修复（`q < c ≤ rem_i`） | 有限干旱（时长 `≤ T_max`） | 单人可锁死？ | 需中央效用裁判？ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **M0：无约束共享（笨）** | **败**（1 步抽干） | 余量归零 | **败** | **败** | 无 | 否 |
| **M1：固定均匀上限 `d_i ≤ q`（无存余、无刹车，笨）** | 无差异（同总托管） | **胜（与 M3 打平！）** | **败**（未用额度过期） | **败**（击穿底线 `F`） | 否 | 否 |
| **M2：中央主权效用仲裁** | `u_max > u_ord` 时**败** | **败**（Engine C `s*=0`） | 依赖神谕 | 依赖神谕 | 主权垄断 | **是** |
| **M3：托管账本 + 冻结冷却日落刹车** | **胜** | **胜**（付闲置税） | **胜**（可存余） | **胜**（仅限有界干旱） | **否** | 否（冻结宪法 `独 ⊭`） |

- **反过家家撤回声明**：在稳态、无冲击、精确归因、无突发修复的处境下，**笨固定上限 `M1` 与完整机制 `M3` 完全打平**（`fixedCapTiesEscrowStationary`），此时不宣称需要托管或刹车。
- **职责拆分（反神谕）**：**托管账本**只赢在突发延迟修复（`fixedCapFailsBurstRepairWhileEscrowSucceeds`）；**日落刹车**只赢在**有界干旱**（时长 `≤ T_max`）且配备非神谕公开库存触发器 `s.base ≤ F + θ`（`θ ≥ L_obs * sumOn p.ids (fun _ => q)`，`fixedCapFailsDroughtWhileBrakeHolds`）。它只争取至多 `T_max` 拍的协商/恢复窗口，**不**解决无限期干旱（需外部重定 `refill`，`独 ⊭`）。

### 匿名与滞后归约回 `FiniteLog.PrefixSplit`

- **缺归因即盲（`anonymousDrawSplitsMaximizer`）**：只看匿名总流出量时，合法双人先后取用与隐藏最大化者连续双取共享同一前缀，归约到 `FiniteLog.PrefixSplit`（`splitPassesBad`）。换成逐人归因即可在第 0 步拆开（`attributedDrawEliminatesSplit`）。
- **滞后即盲（`laggedObsSplitsBurstMaximizer`）**：即便归因精确，只要观测滞后 `L` 拍且突发速率满足 `L * r > headRoom`，好坏轨迹在 `0..L-1` 前缀完全一致，同样归约到 `FiniteLog.PrefixSplit`——除非满足及时性 `L * r ≤ headRoom` 或在离线端硬性执行本地托管限额。

**`来源 → 转化 → 代价` 账本**：
- **来源**：`(F, B_0, G)`、外部分配向量 `(rem_i(0), refill_i)`（`独 ⊭`）、防 Sybil 身份绑定与归因通道、经 `AirGapCut` 隔离的异议端口、`(T_max, C_min)` 与公开触发缓冲 `θ`。
- **转化**：将耦合全局池约束转化为局部不可转让矩形乘积 `W_R^rect` + 冻结冷却日落刹车。
- **代价**：稳态闲置税；归因与防 Sybil 开销；及时性或离线托管执行成本；异议端口维护与至多 `T_max` 拍暂停；未决的宪法分配问题。

**`独 ⊭` 边界**：可行性定律 `ledgerValid` 对 `CommonsNorm`（`growthOverMargin | reserveOverGrowth`）及等总量下的任意分配向量满足 `ParamIndep`。动力学本身推不出「增长优先还是余量优先」，也推不出该怎样在普通主体与最大化者之间切分额度。

**已合入落位与防 Sybil 推广：** [`MultiAgentCoSelection.lean`](../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) Part IV `MixedCommons`（`unconstrainedMaximizerDrainsOrdinarySlackWitness`、`nonSovereignEscrowPreservesFreedom`、`nonSovereignPermRectWitness`、`dissentBrakeNoSingleAgentLock`、`coalitionBrakeBurstBound`、`fixedCapTiesEscrowStationary`、`fixedCapFailsDroughtWhileBrakeHolds`、`fixedCapFailsBurstRepairWhileEscrowSucceeds`、`anonymousDrawSplitsMaximizer`、`attributedDrawEliminatesSplit`、`laggedObsSplitsBurstMaximizer`、`commonsAllocationParamIndep`）及 **Part IV.9 防 Sybil 推广**（去掉 `p.ids.Nodup` 后的全局冷却占空比与单点未验骚扰 `PrefixSplit` 墙 `globalBrakeCooldownSybilImmuneAndGriefingWall`，以及质押守恒防 Sybil 突发上界、穷困受害者排斥 `PrefixSplit` 墙与算术层面的固定燃烧 vs. 全额退还余额界 `stakeConservedBrakeSybilInvariant`）均已合入，在 `strict_module_receipts.json` 中处于 **`VERIFIED`**，并已通过 `antiMaximizerFreedomInteriorOnSpine`、`antiMaximizerBrakeBoundsOnSpine`、`sybilImmuneBrakeAndGriefingWallOnSpine` 与 `extendedNormativeBoundariesOnSpine` 接入 [`Dao.Alignment.Spine`](../../formal/Dao/Alignment/Spine.lean)。

**与 `main` 新增模块的互补关系（零重复宣称）**：
- [`AntiMaximizerCorridor.lean`](../../formal/Dao/Alignment/Theory/AntiMaximizerCorridor.lean)：刻画混合群体单步/线性耗尽（`unguardedMaximizerBreachesFloorIff`、`mixedPopulationCollapseExact`）、非主权配额 + 熔断器 + 隔离道（`nonSovereignContainmentPreservesFloor`）、**滞后窗口自主余量挤压二分法与均分池不变性**（`squeezeRegimeDichotomy`、`splittingWithoutLagReductionInvariance`），以及**离散威慑-自由走廊**（`discreteCoexistenceCorridorIff`、`deterrenceVsObsFreedomIff`、`scaleOrLatencyCollapsesDeterrenceCorridor`）。与本节互补：`MultiAgentCoSelection.lean` Part IV `MixedCommons` 额外提供**个人非转让托管账本相对固定上限 `M1` 在突发延迟修复上的优势、刹车期间冻结冷却期的日落刹车占空比 `≤ T_max / (T_max + C_min)` 与联盟突发上界，以及匿名/滞后到 `FiniteLog.PrefixSplit` 的显式归约**。

---

## 五、诚实边界与未解前沿

把本文和接下来的 Phase 2 形式化放在正确的位置上，必须守住五条线：

1. **都是条件定理，不是现实担保（`验 ⊭`）**：两级漏斗需要显式相关性/可实现条件、非神谕通道和受限泛洪；开放预算扩容需要显式预算守恒（`DE-35`），在线到达面临 `t = 0` 不可撤销承诺陷阱；多主体托管与防 Sybil 刹车需要精确归因、公开触发或质押守恒并受限于骚扰/穷困受害者墙。**形式证明不保证现实系统自动满足这些前提。**
2. **绝不替人裁断价值（`独 ⊭`）**：三个断口各自都留出了显式 `ParamIndep` 边界——误差成本比 `λ`、紧稀缺下的保老/保新取舍、以及共享池的分配比例与增长/余量排序，都属于人的宪法选择，不属于数学推导。
3. **不闭合原 `Q14` 外部经验正半边**：这三个断口补的是机制结构、准入界线与抗最大化者护栏，不是「开放新区分内生起源」的外部经验证据；原 `Q14` 正半边仍维持 `open`（见 [`docs/LOOP.md`](../LOOP.md)）。
4. **已合入与未在本机运行的验证范围**：三个断口扩展、S3 动态/相关性/防 Sybil 推广、S4 正交轴 Class 7/8（`AsyncInterleaving` / `StrategicMultiAgent`）、S1/S2 运行时闭环、**Tier A（A1–A4）**（A1 `AczelUniverse`/`XingConsistency` `Sort 0..5` 混墙零污染与 15/15 `wenCoreDescEnv`；A2 `MultiAgentCoSelection.chronicDroughtTrilemma`、`CompatBoundary.OnlineArrival.openTimeVaryingNetFlowEdfAndExogenousOutflowWall`、`OpenBoundaryDiscovery.TriageFunnel.hybridSpotCheckFloodParetoAndDepositTrilemma`；A3 `ViablePublicGame` 与 `GovFairness`/`Spine` Class-9 活性分离；A4 `#[]` `DcertWasmParser` 经验证 `DCERT\x01` WASM 1.0 解析器与 3 引擎差分套件）、**P3-A 经验证 `Xing` WASM 微核**（8 个 `Dao.Alignment.Runtime.Xing*Wasm` 模块），以及 **Round 2 证明补口 6 个 Mathlib 模块**（`VerifierCompositionWalls`、`OnlineProphetStopping`、`ConservedNonUniqueness`、`WeisfeilerLemanBlindness`、`LogSobolevMixing`、`BooleanFourierSensitivity`）均已合入 `main @ 7818be5d95`。本机**未**运行全量 `./lakew build`、`./lakew test`、`Dao.Test.Axioms` 全树公理清扫与上述新增/修改模块的 `nanoda-v3` 回执刷新（按共享 Mac 规范留待服务器 / CI 执行）。
5. **留待 Ren 拍板或后续汇合的事项**：
   - 服务器 / CI 侧执行整树 `./lakew build && ./lakew test`、`Dao.Test.Axioms` 全树公理核验（`92` 条声明契约），以及 `nanoda-v3` 刷新 `15` 项未覆盖模块（`1` 过期 `Dao.Alignment`、`6` 过期非 spine `Theory`、`8` 项新增 P3-A `Xing*Wasm`；`Dao.Analysis.*` 文件夹环已清零为 `0`）。
