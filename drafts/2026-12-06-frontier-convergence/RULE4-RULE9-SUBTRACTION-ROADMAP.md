# Rule 4 / Rule 9 Net-Subtraction & Mother-Law Consolidation Roadmap (`理 ⊢`, `EXACT_LEAN=0`)

# 规则四／规则九减法与母律归并路线图（`理 ⊢`，零 Lean 静态审计）

> **Epistemic Seat (`理 ⊢` · Static Audit Receipt):** Generated strictly under `EXACT_LEAN=0` by [`audit_subtraction_candidates.py`](../../experiments/rule9-subtraction-audit/audit_subtraction_candidates.py) from [`periphery-manifest.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json), [`lakefile.toml`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml), [`lean-architecture.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json), and live `.lean` sources into [`subtraction_report.json`](../../experiments/rule9-subtraction-audit/results/subtraction_report.json). Zero `lean`/`lake` processes invoked; zero absolute host-home path literals.
>
> **Rule 2 Non-Deadwood Guarantee (12-05 规则二「依然未知，绝不妄判死字」):** Zero-inbound active modules (`49` modules) are classified strictly as `standalone_unfolded` (`unmapped_yet`), never as "deadwood". Only verified `0`-declaration forwarding shells (`19`) and concrete duplicate definitions (`78` unique non-`abbrev` declaration names across Tier-2 pairs) enter subtraction queues.

---

## 1. Executive Telemetry Summary / 全景静态统计

| Metric / 指标 | Value / 数值 | Notes / 说明 |
|---|---:|---|
| Manifest entries (`periphery-manifest.json`) | **121** | `102` active non-shell + `19` `0`-decl forwarding shells (`103` `[[lean_lib]]` in `lakefile.toml`) |
| Audited `.lean` files | **541** | Plus `2` multi-entry directory umbrella files (`LayerJoins.lean`, `ProbabilisticLearning.lean`) |
| Total lines of code (LOC) | **281,919** | Across all `121` manifest entries |
| Authored declarations | **18,589** | **`11,220`** `theorem`/`lemma` + **`7,369`** `def`/`structure`/`inductive`/`class`/`abbrev` (`742` `abbrev`) |
| Layer distribution (`6` periphery layers) | — | `L0-universal`: `1` · `L1-L3-constructive`: `48` · `L2-continuous`: `18` · `L3-operator`: `20` · `bridges-domain`: `32` · `bridges-legacy`: `2` |
| `Becoming.Kernel.*` periphery imports | **177** file imports | `Modal` (`99`), `FiniteCounting` (`29`), `DissipativeOpen` (`19`), `Diagonal` (`16`), `Enriched` (`13`), `PredicateIteration` (`1`) |
| `Becoming.DeadlineCore` periphery imports | **0** file imports | Currently imported only inside `Becoming/` (`5` modules: `FormedKinds`, `ReadOffInTime`, `Reversal`, `Soundness`, `UnifiedDrawdown`) |
| Grandfathered anti-drift ratchets | **5** ratchets | `TUPLE_CONJUNCTIONS`: `200`, `FIREWALL_THEOREMS`: `112`, `UNDERSCORE_PREMISES`: `39`, `ADMISSION_CARD_MODULES`: `38` (`22` post-`SWARM-CUT0`), `EMPTY_FIREWALL2`: `4` |

### Classification Breakdown (`classification_counts`, 121 Modules)

| Classification / 分类 | Count | Rule 2 Policy / 规则二口径 | Representative Modules / 代表模块 |
|---|---:|---|---|
| `hub_mother_module` (`≥ 5` inbound) | **13** | Active mother-law hubs | `OperationalSpace` (`50`), `QuantumOperatorLayer` (`28`), `ConstructiveSynthesis` (`27`), `ProbabilityCore` (`24`), `ObservationalChannels` (`14`), `GenerativeViability` (`13`), `ProjectionAudit` (`11`), `RealDynamics` (`9`), `OpenConcern` (`8`), `OpenOntology` (`8`), `OverlappingBoundaries` (`7`), `FreeEnergyReals` (`7`), `CausalFlowPhysics` (`6`) |
| `intermediate_bridge` (`1–4` inbound) | **40** | Active downstream bridges | `FrontierB` (`4`), `QuantumMultiBody` (`4`), `AlignmentReals` (`4`), `CausalSpaceProjection` (`3`), `InevitableLaws` (`3`), `UmegakiDPI` (`3`), `KRWComposition` (`2`), `ScaleRenormalization` (`2`), ... |
| `standalone_unfolded` (`0` inbound, `>0` decls) | **49** | `unmapped_yet` (`依然未知`) | Domain witnesses & recent frontiers (`#106`–`#121`, `AestheticCognitionMirror`, `CrossScaleUnification`, `PolyTimeOversight`, `PnPFrontierBridge`, `QuantumAC0Advantage`, ...) |
| `compat_alias_shell_referenced` (`0` decls, `≥1` inbound) | **2** | **Tier-1 immediate caller rewire** | `ObservationalFidelity` (`4` callers), `FiniteProbKrylov` (`3` callers) |
| `compat_alias_shell_unreferenced` (`0` decls, `0` inbound) | **17** | **Tier-1 M5 atomic retirement** | `16` `LayerJoins.*` + `PassThrough` (`20` files, `62` LOC total) |

---

## 2. Ranked Rule 4/9 Subtraction & Consolidation Table / 规则四／九减法与归并优先级清单

> **Ground Rule (`规则四/九`):** *Prefer the proof that makes an old result a case of another, and generalize below rather than beside.* Below are the **`17`** ranked concrete targets from `subtraction_report.json` across 3 execution tiers.

### Tier 1 — Forwarding Shell Caller Rewires & Atomic M5 Retirement (`Zero-Risk / Low-Blast`)

| Rank | Target Module(s) | Canonical Mother Target | Evidence & Blast Radius | Concrete Action / 执行动作 |
|---:|---|---|---|---|
| **1** | `ObservationalFidelity` (`8` LOC, `0` decls) | `ObservationalChannels.ObservationalFidelity` | Still has **`4`** manifest callers: `CryptoClosure`, `PolyTimeOversight`, `ProbabilityClosure`, `QuantitativeTransfer`. *(Note: `AF1` already imports `ObservationalChannels.ObservationalFidelity` directly.)* | Rewire the `4` caller imports to `ObservationalChannels.ObservationalFidelity`, leaving `0` inbound callers for M5 shell removal. |
| **2** | `FiniteProbKrylov` (`8` LOC, `0` decls) | `ProbabilityCore.FiniteProbKrylov` | Still has **`3`** manifest callers: `DaoliGrammarHostBridge`, `EndogenousDiscovery`, `SurvivalDistinguishability`. | Rewire the `3` caller imports to `ProbabilityCore.FiniteProbKrylov`, leaving `0` inbound callers for M5 shell removal. |
| **3** | `16` `LayerJoins.*` + `PassThrough` (`17` entries, `20` files, `62` LOC) | `OperationalSpace` / `QuantumOperatorLayer` / `ConstructiveSynthesis` / `RealDynamics` | `0` authored declarations, `0` manifest inbound callers; queued in `SWARM-CUT0` (`HC-TRAIN-55`) as `role: compat-alias`, immediately cutting `GRANDFATHERED_ADMISSION_CARD_MODULES` from `38` → `22`. | Land `SWARM-CUT0` tag now; retire all `19` forwarding shells atomically in M5 once records & papers re-point. |

### Tier 2 — Concrete Duplicate Re-Definitions (`78` Unique Non-`abbrev` Shared Declaration Names)

| Rank | Module Pair / Cluster | Canonical Mother | Shared Non-`abbrev` Decls | Verified Duplicated Symbols / 实证重复符号 |
|---:|---|---|---:|---|
| **4** | `DualGluing` ↔ `ProbabilityCore` | `ProbabilityCore.{FinDist,FiniteProbKrylov}` | **17** | `FinDist`, `FinDist.ext`, `diracDist`, `pushforward`, `pushforward_comp`, `massOutside`, `massOutside_nonneg`, `optimal_query_tv_floor`, `empty_source_infeasible`, `krylovSub`, `krylovSub_mono`, `krylovSub_stabilizes_*`, `pushKernel` |
| **5** | `ObservationalChannels` ↔ `ProbabilityCore` | `ProbabilityCore` | **10** | `FinDist`, `FinDist.ext`, `diracDist`, `pushforward`, `pushforward_comp`, `tvDist`, `tvDist_nonneg`, `tvDist_self`, `tvDist_symm`, `tvDist_triangle`, `tvDist_pushforward_le`, `massOutside`, `empty_source_infeasible` *(despite importing `ProbabilityCore.FiniteProbKrylov`)* |
| **6** | `DualGluing` ↔ `ObservationalChannels` | `ProbabilityCore` / `ObservationalChannels` | **17** | Shared parallel `FinDist` / `tvDist` / `diagLift` / `diagSupport` / `fairBool` / `fourFifthsBool` / `oneFifthBool` definitions |
| **7** | `ComplexityBarriers` ↔ `CompositionalDepth` | `CompositionalDepth` / `Becoming.CoreHelpers` | **6** *(+3 type/abbrev)* | `Lit`, `Clause`, `evalLit`, `eval_flip`, `literal`, `parity`, `holeClause`, `phpCNF`, `pigeonClause` |
| **8** | `ComplexityBarriers` ↔ `ComputationalArrow` | `ComputationalArrow` / `Becoming.CoreHelpers` | **9** | `QueryTree`, `emptyOracle`, `PolyBound`, `polyBound_{const,id,add,mul,comp}`, `distinct_of_nodup` |
| **9** | `ConstructiveSynthesis` ↔ `ProbabilityCore` | `ProbabilityCore` | **7** | `bernWeight`, `bernWeight_nonneg`, `sum_bernWeight`, `binaryKL`, `binaryKL_eq_sub`, `binaryKL_eq_log_div`, `binaryKL_nonneg` |
| **10** | `OverlapGapGluing` ↔ `QuantumShallowAdvantage` | `Becoming.CoreHelpers` / shared grid helper | **5** *(+1)* | `GridSite`, `finList`, `mem_finList`, `finList_length`, `distinct_finList`, `prefixTrace` |
| **11** | `CharacterPolymorphism` ↔ `InfoTheoryClosure` | `InfoTheoryClosure.ContextSideInfo` | **5** | `shannonEntropy`, `condEntropy`, `mutualInfo`, `condEntropy_nonneg`, `mutualInfo_nonneg` |
| **12** | `CognitiveAttractors` ↔ `InterconnectedBecoming` *(+ `EvolutionaryWay`)* | `Becoming.CoreHelpers` / shared orbit helper | **6** *(5 w/ `EW`)* | `detOrbit`, `detProcess`, `det_orbit_shift`, `det_orbit_add`, `reach_det_iff_orbit`, `betaCrit` |
| **13** | `ProbabilityCore` ↔ `QuantumOperatorLayer` | `ProbabilityCore` *(classical)* / `UmegakiDPI` *(quantum)* | **3** *(+2)* | `klDiv`, `klDiv_nonneg`, `klDiv_eq_zero_iff`, `binary_pinsker`, `classical_pinsker` |
| **14** | `ProbabilityCore` ↔ `SurvivalDistinguishability` | `ProbabilityCore.FiniteProbKrylov` | **4** *(+1)* | `stepOp`, `survVec`, `krylovSub`, `krylovSub_mono`, `survival_indistinguishable_iff_le_obs_pred` |
| **15** | `DaoliGrammar` ↔ `GenerativeViability` | `Becoming.CoreHelpers` | **10** *(+1)* | `tri`, `tri_mono`, `tri_twice`, `memNat`, `memNat_{true,false}_iff`, `dedupNat`, `distinct_dedupNat`, `pairCode`, `pairCode_inj` |

> **Intentional Facade / Downward Wrapper Note (不误删声明):**
> - `CompilerTarget` ↔ `DaoliL2` (`29` shared decls, `10` non-`abbrev`) is the intentional bilingual EN/ZH compiler target facade (`prc1-compiler-target-facade`).
> - `UniversalKernel` ↔ `OperationalSpace` (`21` shared decls) and `QuantumOperatorLayer` (`14` shared decls) are intentional downward compatibility bridges (`OperationalSpace` already holds `50` inbound manifest dependents).

### Tier 3 — Mother-Law Folding & Anti-Drift Ratchet Burn-Down

| Rank | Consolidation Front | Spread across Manifest | Consolidation Plan / 归并策略 |
|---:|---|---|---|
| **16** | **Mother-Law Convergence** (`WindowOrder`, `DonskerVaradhan`, `Willems/SmallGain`, `DeadlineCore`) | `DonskerVaradhan_KL`: **`25`** mods · `Willems_SmallGain`: **`22`** mods · `OperationalSpace_Core`: **`8`** mods · `WindowOrder_FiberSplit`: **`3`** mods · `DeadlineCore` in periphery: **`0`** mods | Fold Wave `#107`–`#121` coarsening & conditioning corollaries beneath `CrossScaleUnification` (`CS2`), dissipation/small-gain beneath `OperationalSpace.WillemsDissipative`, and turning-in-time beneath `Becoming.DeadlineCore`. |
| **17** | **Grandfathered Anti-Drift Ratchets** (`test_anti_drift_gates.py`) | `200` tuple conjunctions · `112` firewall theorems · `39` underscore premises · `38` admission cards (`→ 22`) · `4` empty FW2 stubs | Monotonically burn down `GRANDFATHERED_*` sets during `@lean-subtractor` `-j 1` slots; zero new exemptions. |

---

## 3. Protected Irreducible Domain Witnesses / 受保护的不可约领域见证（绝不误删）

Rule 4/9 subtraction removes *duplicate plumbing and forwarding boilerplate* (`FinDist`, `detOrbit`, `Lit`, `finList`, `natMin`, `Compat` shells), **never** irreducible domain physics, quantum foundations, complexity obstructions, empirical failure walls, or ethical boundary witnesses. The following `33` domain/witness families remain protected core mathematical content:

- **Physics & Quantum (`bridges-domain` / `L3`):** `CausalFlowPhysics`, `InevitableLaws`, `MultiObserverNoGo`, `QuantumUniqueness`, `QuantumOnticFoundations`, `AlgebraicCancellation`, `Representation.Perron*` (`4` modules).
- **Computability & Complexity Barriers:** `Kolmogorov{Codes,Pairing,Halting}`, `PolyTimeOversight`, `PnPFrontierBridge`, `QuantumAC0Advantage`.
- **Cognition, Aesthetics, Ecology & Ethics:** `HarmonyAesthetics`, `AestheticCognitionMirror`, `SocietalAllostasis`, `AffectiveAttractors`, `NeuralCognitiveDynamics`, `StructuralBasis`, `SeeingTheWay`, `HumanAICoLearning`, `OpenFrontier`, `OpenOntology`, `OpenConcern`, `FrontierB`.
- **Continuous & Regime Analysis (`L2`):** `AlignmentReals`, `RegimeReals`, `FreeEnergyReals`, `SlowingDown`, `FoldBifurcation`.

---

## 4. Recommended Execution Sequence (Solo `-j 1` Discipline) / 建议执行顺序

1. **Zero-Lean Immediate (`HC-TRAIN-55`):** Land `SWARM-CUT0` (`compat-alias` `19` tags + `ad4-runner`) onto local `main`.
2. **`@lean-subtractor` Slot 1 (Caller Rewire + Utility Dedup):** Rewire the `7` callers of `ObservationalFidelity` (`4`) and `FiniteProbKrylov` (`3`); extract `detOrbit`, `finList`, `Lit`/`QueryTree` helpers cleanly; fold `DualGluing` and `ObservationalChannels` onto `ProbabilityCore.FinDist` under `-j 1` + swap `< 24 GiB`.
3. **`CS2` Slot 2 (`CrossScaleUnification` + `EndogenousDiscovery`):** Land Wave U1–U2A (`MeasureLedger`, `TwoLayerObstruction`, `SplitDivergence` `↔`) and Stage 2 oracle-free discovery.
4. **`AF1` Slot 3 (`AlignmentFrontiers`):** Register & verify `AlignmentFrontiers` cleanly (`ObservationalChannels.ObservationalFidelity` already used directly!).
5. **`SS1` Slot 4 (`LivingCoexistence`) & M5 Shell Cleanup:** Register `LivingCoexistence`, then atomically retire the `19` unreferenced `compat-alias` shells once papers/records migrate.
