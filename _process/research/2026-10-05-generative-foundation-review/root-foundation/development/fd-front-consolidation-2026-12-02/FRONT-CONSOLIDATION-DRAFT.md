# FD Front-Page Consolidation Blueprint & Bilingual Drafts (EN / ZH)

*Prepared 2 December 2026 in worktree `p1-p3-synergy` (`c7ec187131`, row `FD` / `WS2`). Waiting on Ren's read before touching live `README(.zh).md`, `_process/navigation/README-{FIRST-SCREEN,LEAD,ZH}.md`, `KERNEL(.zh).md`, `CANONICAL-MAP(.zh).md`, or `ONE-PAGE(.zh).md`.*

---

## Executive Summary of What This Draft Changes

1. **(a) Shorter `CANONICAL-MAP(.zh).md` §1 Hook + 2 Dec Immanent Causal-Flow Foundation:** Cuts redundant repetition in `CANONICAL-MAP(.zh).md` §1 (target `29–38 min` → `~18–24 min` after tightening §1 and §2/§6) while anchoring the opening directly in the 2 December immanent causal-flow & cross-scale pass-through foundation ([`2026-12-02-immanent-causal-flow-and-pass-through.md`](../../../../../../sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md)), keeping `x + f(x)` strictly as an illustrative structural analogy (never a Lean theorem) and keeping [`08-METHOD.md §1`](../../../../../../theories/becoming/chapters/08-METHOD.md#beginning-within-the-one-unfolding) as the detailed canonical anchor. Also provides matching opening updates for `_process/navigation/README-FIRST-SCREEN.md` and `README-ZH.md`.
2. **(b) Structural Seating of 30 Nov – 2 Dec Closed Rows in `KERNEL(.zh).md` & `CANONICAL-MAP(.zh).md`:** Moves `FS1–FS4`, `EV25–EV29`, `FW1–FW3`/`FW5–FW8`, `MP4–MP12`, `IR`, `SA`, `LG`, `WT`, `WDL`, `GT`, `CQ`, `SX`, `LJ`, `SY/CJ/RS/OE`, and `RT` Stage 2 (`TIE` falsifier) out of bare totals into their exact structural places (which law each instantiates, what join it makes, and where it stops), and clears the stale 1 Dec lag banner on `CANONICAL-MAP.zh.md`.
3. **(c) `DW` Non-Dualist Relational Wording (`dw-dualist-wording/NOTE.md`):** Replaces remaining subject-object `"reads / beyond / outside / sees the way"` phrasing in the front-page leads (`README-FIRST-SCREEN.md`, `README-ZH.md`, `README-LEAD.md`, `KERNEL(.zh).md`, `CANONICAL-MAP(.zh).md`, and post-cold-read `ONE-PAGE(.zh).md`) with the theorems' own relational grammar (*makes a difference to*, *couples into*, *within the unfolding*, *相待*, *耦合*, *所及之外*).
4. **(d) Clean `[pending ...]` Integration Hooks for `PP1` / `PT1–PT2` / `OB1–OB2` / `S1A–S1D` / Path A:** Ready-to-enable bilingual blocks fenced with `[pending 69b350cb train]` and `[pending f9e0d4dc / 33e5f295]` so nothing claims unmerged branches as landed before the trains fast-forward onto `main`.

---

## (a) Shortening `CANONICAL-MAP(.zh).md` Opening Hook & Aligning with 2 Dec Immanent Causal Flow

### A.1 `CANONICAL-MAP.md` §1 Replacement Draft (EN)

*Replaces lines 9–56 of `theories/becoming/topics/CANONICAL-MAP.md` (currently ~48 lines with repeated summaries across §1's quote box, plain-language subsection, and 4-bullet recap) with one tighter ~28-line §1 that seats the 2 Dec immanent causal-flow foundation upfront.*

```markdown
<a id="quick-tour"></a>
## 1. The 3-Minute Hook: Mapping 道理 / Wisdom Within One Causal Flow

What holds across scales when processes compose? We are mapping **道理 / wisdom**—structural invariants of persistence, blindness, drawdown, capture, and cross-scale composition that were already there like prime numbers ([28 Nov](../../sources/15-codex-theory-conversations/2026-11-28-world-position-mapping-daoli-wisdom.md)). Nothing in this map stands outside nature looking in: brains, cells, neural nets, markets, models, fitness circuits, and values are higher-order dynamics growing *within* the same interconnected causal web ([2 Dec](../../sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md), [method §1](chapters/08-METHOD.md#beginning-within-the-one-unfolding)).

> **Immanent Pass-Through & North-Star Question:** Modeling, learning, and alignment work when causality keeps passing through across scales so higher-order structure stays coupled to what sustains it (as a residual connection `x + f(x)` illustrates structurally across depth—an analogy, not a Lean theorem), and fail when a summary severs that pass-through into a self-referential loop. Formally, we build a compositional ladder inside one shared language—carrying root invariants upward while stating every higher formation's premises explicitly in Lean, preserving both Firewall 1 (empirical refutation) and Firewall 2 (`not_entails`). *North-star question (23 Nov): can we develop a compositional mathematics of complex adaptive systems that preserves or evolves meaningful properties and future becomings across scales while allowing systems to learn, change, and coordinate?*

### Two Walls and the Viability Cone

**Whatever lasts is renewed step by step out of other things going on too.** Persistence faces **two walls at once**:
1. **Too coarse (`Blindness & Drain`):** Merging distinct states forces one action onto conflicting needs (`V_O(b)` spikes), or a selection reset only from the share it already favours locks (**the meta-attractor**) while losses that do not couple into it grow.
2. **Too fine (`Interface Exhaustion`):** Splitting every micro-detail burns reserve on sensors, probes, memory, and coordination (`ifaceDraw(O)`) until the survival floor breaks.

$$\text{floor} + V_O(b) + \mathrm{ifaceDraw}(O) \le \text{reserve}$$

Viability holds only in the cone between both walls (proved in `GenerativeViability` on plant `C1`: `{0,1,2}` fails at `6 > 4`, `{0}|{1}|{2}` fails at `6 > 4`, and only `{0,1}|{2}` fits at `1 + 1 + 1 = 3 ≤ 4`, [`c1_coarse_viable_fine_sandwich`](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/Core.lean), extended to inductive trajectories on `phasePlant`).

<a id="connected-result"></a>
### Worked Temporal Witness (`sharedFacadePlant`)

On `Becoming.SeamLoop` (`0` axioms; `reserve = 6`, drain `2/step`, `floor = 1`), a reserve-coupled monitor (`recognition_backedge_witness`) detects the drain at step `1`, pays switchover `2`, and stays `≥ 1` forever; any sound monitor coupled only to the surface display (`no_green_light_from_agreement`) receives outcomes identical to an honest run through step `3`, stays undecided, and collapses to `0` (`SeamLoop` joins 5 cross-seam bridges: switchover witness, causal-cone blocking, epoch upgrade kernel, slack-or-split dichotomy, and `seamLoop_metaethical_firewall`).

![Five cross-seam bridges and six-unit reserve witness](results/seam-loop.svg)

> **Four anchors:** (1) **Obstructions (`Q1–Q3`)** pinpoint why blind quotients, self-referential lock, cadence lag, and non-commutation break systems; (2) **Constructive Viability (`floor + V_O + ifaceDraw ≤ reserve`)** keeps systems viable via receipt-gated refinement, witness pooling, and non-expansive channels (`OperationalSpace` DPI across `L2`/`L3`); (3) **Cross-Layer Classicality & Resource Geometry** joins base-norm duality, finite-dim quantum compatibility, and `FS1–FS2` asymptotic/catalytic composition; (4) **Ethics of 生生** stands beside dynamics across `not_entails`—counting one-way losses is an open human–AI commitment, never a theorem.
```

### A.2 `CANONICAL-MAP.zh.md` §1 Replacement Draft (ZH)

```markdown
<a id="quick-tour"></a>
## 1. 三分钟导览：在同一个因果流之中测绘「道理 / Wisdom」

当过程跨尺度组合时，哪些性质依然成立？我们正在测绘本来就在那里的**「道理」（wisdom）**——如同素数一样嵌在事物肌理里的延续、盲区、暗耗、锁定与跨尺度组合不变量（[11 月 28 日](../../sources/15-codex-theory-conversations/2026-11-28-world-position-mapping-daoli-wisdom.md)）。这张地图里没有任何东西站在自然之外向里张望：大脑、细胞、神经网络、市场、模型、适应度回路与价值，都是在同一张相互贯通的因果之网*内部*长出的高阶动态（[12 月 2 日](../../sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md)，[方法篇 §1](chapters/08-METHOD.md#beginning-within-the-one-unfolding)）。

> **内在贯通（Pass-Through）与北极星之问：** 建模、学习与对齐之所以有效，在于因果性始终跨尺度贯通下去，使高阶结构持续耦合于维系它之物（残差连接 `x + f(x)` 让信号穿透深度，可作结构性类比——此为类比，非 Lean 定理）；而当某个摘要切断这种贯通、只在自身内兜圈时，它们便告失效。在形式上，我们在同一种共同语言中搭建组合阶梯——将根不变量向上传递，同时在 Lean 中明文列出每一高阶形成的全部前提，严守防火墙 1（经验反驳）与防火墙 2（`not_entails`）。*北极星之问（11 月 23 日）：我们能否发展一套复杂适应系统的组合数学，在允许系统学习、变化与协同的同时，跨尺度保全或演化有意义的性质与未来生成？*

### 两堵墙与存活性锥

**凡能延续者，皆由周围同时行进的诸过程步步再生而成。** 持久存续同时面对**两堵墙**：
1. **过粗（`盲区与暗耗`）：** 将不同状态混成一桶迫使同一动作应付冲突需求（`V_O(b)` 飙升）；或者只凭已偏好的份额重设选择规则，便会锁定（**元吸引子**），而未耦合进规则的损失仍在增长。
2. **过细（`接口耗竭`）：** 切碎每个微观细节会把储备消耗在传感器、探针、记忆与协调开销（`ifaceDraw(O)`）上，直至跌破生存底线。

$$\text{floor} + V_O(b) + \mathrm{ifaceDraw}(O) \le \text{reserve}$$

存活性只落在两堵墙之间的锥体之内（已在 `GenerativeViability` 的 `C1` 上证出：`{0,1,2}` 以 `6 > 4` 超支，`{0}|{1}|{2}` 以 `6 > 4` 超支，唯有 `{0,1}|{2}` 以 `1 + 1 + 1 = 3 ≤ 4` 够用，[`c1_coarse_viable_fine_sandwich`](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/Core.lean)，并由 `phasePlant` 推广至归纳轨线）。

<a id="connected-result"></a>
### 时间与监视见证（`sharedFacadePlant`）

在 `Becoming.SeamLoop`（`0` 公理；初始储备 `6`，每步耗损 `2`，底线 `floor = 1`）中，与储备耦合的监视器（`recognition_backedge_witness`）在第 `1` 步检出耗损、支付切换成本 `2`，此后永保 `reserve ≥ 1`；而仅耦合于表象读数的任何可靠监视器（`no_green_light_from_agreement`）直到第 `3` 步所见读数与诚实运行完全相同，因而保持未决、从不切换，终至储备归 `0`（`SeamLoop` 汇合五座跨缝桥梁：切换见证、上游因果锥阻塞、跨代升级存续核、余裕/分裂二分与 `seamLoop_metaethical_firewall`）。

![五座跨缝桥梁与 6 单位储备见证](results/seam-loop.zh.svg)

> **四条抓手：** （1）**阻碍律（`Q1–Q3`）** 点明盲商划分、自指锁定、节律滞后与非对易观测*为何*击穿系统；（2）**建设性存活性（`floor + V_O + ifaceDraw ≤ reserve`）** 以回执门控精细化、见证汇集与非扩张信道（`OperationalSpace` 跨 `L2`/`L3` 的 DPI）守住系统；（3）**跨层经典性与资源几何** 连通基范数对偶、有限维量子相容性与 `FS1–FS2` 渐近/催化组合；（4）**生生伦理** 隔着 `not_entails` 立于动力学之旁——计入单向损失是公开的人机共同承诺，从非定理。
```

### A.3 `_process/navigation/README-FIRST-SCREEN.md` & `README-ZH.md` Opening Alignment (2 Dec Immanent Causal Flow)

Insert one concise sentence inside `**What this is.**` / `**这是什么。**` (and remove the stale lag wording when `README.zh.md` renders):
- **EN (`README-FIRST-SCREEN.md` L6):** Append after `"The shared proofs give people and AI a common way to examine them."`:
  `Nothing in this map stands outside the unfolding: brains, models, markets, and values are higher-order dynamics inside one interconnected causal flow, persisting while causal pass-through stays open and failing when summaries loop only on themselves.`
- **ZH (`README-ZH.md` L13):** Append after `"共同的证明让人和 AI 可以据此讨论和核查。"`:
  `这张地图里没有任何东西站在展开之外：大脑、模型、市场与价值都是在同一个相互贯通的因果流内部长出的高阶动态，因果贯通畅行则存续，摘要闭环自转则失灵。`

---

## (b) Structurally Seating 30 Nov – 2 Dec Closed Rows in `KERNEL(.zh).md` & `CANONICAL-MAP(.zh).md`

### B.1 Where Each Group of Closed Rows Sits Structurally

| Closed Cluster | Exact Structural Seat in `KERNEL(.zh).md` | Exact Structural Seat in `CANONICAL-MAP(.zh).md` |
|---|---|---|
| **`FS1` (`ResourceSpectrum`)** | **§2.2 (new bullet after Willems):** joins `DissipativeOpen.OrderedScale`, `OperationalSpace.{Base, DonskerVaradhan, WillemsDissipative}` (`139` thms / `205` decls, std `3` axioms) — Strassen–Fritz strict spectral comparison, Eq. `(2.3)` branching bound, Prop 5.2 submodularity, interior convex-hull zero-marginal observers, Behrend 3-AP half-perimeter, `3/2 < √3` coded-vs-Steiner separation. | **§2 (`L2` row & table) + §3.1 (`Q1`/`Q3`):** multi-party shared-observation geometry (`SharedObservationGeometry`) and ordered-semiring resource spectrum (`AsymptoticSpectrum`). |
| **`FS2` (`CatalyticDiagonal`, `CatalyticBlockViability`)** | **§2.3 (after `StridedLaxComposition`):** `0`-axiom `Init`-only stride-`2`/`3` catalytic block viability (`69` thms / `91` decls) joining `Diagonal.gap_unsaid`, `Enriched`, `DissipativeOpen.trace_paired_le`, `Modal.Gfp`, `FiniteCounting.stock_unheld`, and `MultiScaleViability.LaxSim`, breaking autonomous unit-stride walls (`r < δ`, `2r < δ`). | **§2 (L1 Pillar C / Extended Spine) + §3.1 (`Q3`):** catalytic block certificates break autonomous 1-step `LaxSim` bounds inside `0`-axiom core. |
| **`FS3` & `FS4`** | **§6 (pointer to Empirical Stratum 2 & Figure 1 synthesis)** (keep Stratum 1 pure-math focus in §1–§5). | **§5 (Discipline Floor, item 6: `multiparty-geometric-oversight`)**: `6/8 PASS` (`H1a`, `H2`, `H3`, `W1–W3`) + **`2/8 FAIL` retained unmodified** (`H0` `0.067 > 0.05`, `H1b` McNemar `p = 0.0547`) + live `sqlite3` WAL ring; plus **`FS4` Viability Triangle Figure 1** link in §1/§2. |
| **`EV20–EV29` + `SA` + `IR` + `WAY2–WAY3`** | **§1.1 / §1.2:** `EV20–EV24` already seated (`KP3`). Seat `EV25–EV28` (`renew_or_store`, `Web.wholesWith`, `«保之所闭»`, `dependence_fails_frozen`), `EV29` (`21` new `0`-axiom modules: `MovingWholes`, `JoinedInTime`, `FoundedWholes`, `NormalEquations`, `GroupMixing`, `LineageInflow`, `ReadingsSelected`, etc.), `IR` (`RelationalIdentity` coset theorem joining `World.fixed_iff`), `SA` (`LeftOfRenewal` dichotomy + `ClimbsToExhaustion` wall + `ConservedPeriodThree`), and `WAY2` (`Wholes` monotonicity) in §1.2 / §1.3 notes. | **§2 (Extended Ledger & Pillar C/Life summary) + §3.1 (`Q1`/`Q3`):** cross-scale feeding loops, moving groupings, founded wholes, relational symmetry cosets, and order-reversing alternation limits. |
| **`FW1–FW3`, `FW5–FW8` + `WD` / `WDL`** | **§1.2 / §1.3:** `RingTurns` (`49` thms, generalizing `RunTurns`/`BandRest` around `k`-rings), `Cascade`/`JudgingTogether` error-floor join, `AnsweredBreach` (`44` thms, `d`-step return cut), `ExcessElsewhere` (`26` thms, deriving `FitsBand` cap), `BalancedRuin` (`62` thms, reflection principle lower side of `exit-from-a-margin`), `PooledDraws` (`(q/S)^n`), `CohortWalk`, and `WDL` (`StrictReversal`, `PerfectStopping`, `all_above_holding_iff`). | **§3.1 (`Q1`–`Q2`) & §4 (Wisdom Crosswalk / WS store):** Wave-1 constructive frontier laws + `WD`/`WDL` situational placements under WS schema v7. |
| **`MP4–MP12` + `LG` + `UX` + `NP/NPC/NPF`** | **§1.2 / §1.3 & §2.1 / §2.2 / §3:** `MP4`/`MP6` (`InternalModelSufficiency`, `ConleyListed`, `GridSperner` + Green fold in `CircleAggregation`, `HaltingGap` calling `Diagonal.claims_gap`, `SchemeUniversal`, `PerronPrimitive`/`PerronIrreducible`, `KolmogorovPairing`/`KolmogorovHalting`, `PlaneFixedPoint` Brouwer); `MP5` (`LobFrame.ends_ranked` → `Amounts.falls_end`); `MP8`–`MP10` (`LinearInternalModel`, `RobustInternalModel`, `LearnedInternalModel` `2d`-sample bound + `delayed_impulse_wall`); `MP12` (`ListedReadings` `p+q-1` join); `LG` (`Soundness` `Gfp`, `Kernel.Modal.SoundFor`); `UX` (`UnreadUnderExchange`); `NPC`/`NPF` (`18` cross-layer conjunctions & per-package firewall copies retired; `OperationalSpace` `13 → 12`). | **§2 (L1/L2 rows & Extended Ledger) + §3.1 (`Q2`):** internal-model equivalence & `2d`/`p+q-1` learning bounds beside `delayed_impulse_wall`; `Soundness` `Gfp` & `GridSperner`/Brouwer; `18` cross-layer conjunctions retired. |
| **`LJ`, `SX`, `SX2`, `GT`, `CQ`** | **§2.2 (Table & paragraph):** already partially seated via `CQ` & `SX2` (`OperationalSpace` `12` mods, `pinch_range`, `unsharp_xz_joint_iff`). Add explicit cross-pointer to `LayerJoins.GlobalTables` (`GT`: probabilistic global tables vs `NoGlobal`, ranking mixture `1 ≤ p+q+r ≤ 2`, Specker triangle counterexample) and `QuantumCone` (`SX`). | **§3.3 (already synced through `SX2`/`CQ`, add `GT` `LayerJoins.GlobalTables` sentence)** + **§6 Tier B (`L0-universal` `18` includes `LayerJoins` `13` modules)**. |
| **`RT` Stage 2** | *(Stratum 2 empirical; keep out of Stratum 1 math)* | **§5 (Discipline Floor item 5, `empirical-closed-loop`):** add Stage 2 rate-matched verdict **`TIE` (`adaptive_audit_principle_falsified = True` on `18001..18060`: `11W/7L/42T`, `p = 0.24034`, adaptive `11/60` vs uniform `p=0.73` `15/60`)**. |
| **`SY / CJ / RS / RS2 / OE–OE3`** | *(Study corpus `.lean.txt`, except `SY` `Recurrence` fold already in core)* | **§2 (Extended Ledger note):** cite `SY`'s core `Recurrence` fold (`TR-30B`) and note `development/symmetry-ladder-2026-11-29/` (`ChannelJoins`, `ResidueSpectrum`, `ChainLength` `L(3)=4`, `PathMeasure`, `PropModels`, `HigherOrder`) as un-registered study proofs. |

### B.2 Ready-to-Insert Bilingual Snippets for `KERNEL(.zh).md` & `CANONICAL-MAP(.zh).md`

#### 1. `KERNEL.md` §2.2 (add at end of `WillemsDissipative` / before `Classicality`) & `KERNEL.zh.md` §2.2:
- **EN:**
  > - **Ordered-Semiring Resource Spectrum & Shared-Observation Geometry (`ResourceSpectrum`):** Downstream in `L2-continuous` (`139` theorems / `205` declarations, standard 3 axioms), `ResourceSpectrum.AsymptoticSpectrum` and `ResourceSpectrum.SharedObservationGeometry` join `Becoming.Kernel.DissipativeOpen.OrderedScale`, `OperationalSpace.Base`, `DonskerVaradhan`, and `WillemsDissipative` by proof term—proving Strassen–Fritz strict spectral comparison, the branching bound (Eq. `2.3`), submodularity (Prop `5.2`), zero-marginal-cost interior convex-hull observers, Behrend 3-AP half-perimeter bounds, and the exact `3/2 < √3` coded-vs-Steiner separation.
- **ZH:**
  > - **有序半环资源谱与共享观测几何（`ResourceSpectrum`）：** 在下游 `L2-continuous` 中（`139` 定理 / `205` 声明，标准 3 公理），`ResourceSpectrum.AsymptoticSpectrum` 与 `ResourceSpectrum.SharedObservationGeometry` 通过证明项接入 `Becoming.Kernel.DissipativeOpen.OrderedScale`、`OperationalSpace.Base`、`DonskerVaradhan` 与 `WillemsDissipative`——证出 Strassen–Fritz 严格谱比较、分枝界（Eq. `2.3`）、次模性（Prop `5.2`）、凸包内部零边际成本观测者、Behrend 三项等差半周界与精确的 `3/2 < √3` 编码/Steiner 分离。

#### 2. `KERNEL.md` §2.3 (add after `BranchWitness` paragraph) & `KERNEL.zh.md` §2.3:
- **EN:**
  > **Catalytic block viability & diagonal separation (`CatalyticDiagonal`, `CatalyticBlockViability`):** Inside the `0`-axiom `Init`-only core (`69` theorems / `91` declarations), `CatalyticDiagonal` joins `Diagonal.gap_unsaid`, `Enriched` (`QuasiDist`, `IsScaleDPI`, `BoundaryCone`, `VSimulation`), `DissipativeOpen`, `Modal.Gfp`, and `FiniteCounting.stock_unheld` with non-vacuous `r < δ` and `2r < δ` witnesses; `CatalyticBlockViability` pairs `DiscreteDissipative.trace_paired_le` with `MultiScaleViability.LaxSim` to prove strict stride-`2`/stride-`3` catalytic separation where 1-step neutrality and autonomous unit-stride `LaxSim` fail while catalytic block certificates certify eternal `Modal.Gfp`.
- **ZH:**
  > **催化块存活性与对角分离（`CatalyticDiagonal`、`CatalyticBlockViability`）：** 在零公理纯 `Init` 核心内（`69` 定理 / `91` 声明），`CatalyticDiagonal` 将 `Diagonal.gap_unsaid`、`Enriched`（`QuasiDist`、`IsScaleDPI`、`BoundaryCone`、`VSimulation`）、`DissipativeOpen`、`Modal.Gfp` 与 `FiniteCounting.stock_unheld` 接入非空真 `r < δ` 与 `2r < δ` 证人；`CatalyticBlockViability` 将 `DiscreteDissipative.trace_paired_le` 与 `MultiScaleViability.LaxSim` 接合，证出严格的步长 `2`/`3` 催化分离——单步中性与自治单位步长 `LaxSim` 均失效，而催化块证书认证永恒 `Modal.Gfp`。

#### 3. `CANONICAL-MAP.md` §2 Extended Ledger + §5 Discipline Floor additions (EN & ZH):
- **EN (§2 Extended Ledger expansion):**
  > **Extended Ledger (supporting modules, `30 Nov – 2 Dec` completions, & study tracks):** Beyond the Flagship Spine sit: (i) **`0`-axiom core completions (`FS2`, `CL2–CL6`, `EV20–EV29`, `FW1–FW8`, `MP4/6/12`, `IR`, `SA`, `LG`, `WT`, `WDL`, `UX`)** — catalytic stride-`2/3` block viability (`CatalyticDiagonal`, `CatalyticBlockViability`), `StrideTube` restart normal forms, `21` evolution modules (`MovingWholes`, `FoundedWholes`, `NormalEquations`, `LineageInflow`, `ReadingsSelected`), Frontier Wave-1 (`RingTurns`, `AnsweredBreach`, `ExcessElsewhere`, `BalancedRuin`), `HaltingGap`/`SchemeUniversal`/`GridSperner`+Green fold/`ListedReadings`, `RelationalIdentity` coset law, `LeftOfRenewal`, `Soundness` `Gfp`, and `6` cross-tradition leaves (`WT`); (ii) **Mathlib periphery completions (`FS1`, `LJ/SX/GT/CQ`, `MP4/6/8–10`)** — `ResourceSpectrum`, `LayerJoins` (`13` modules: `SureSafety`, `SharpCompatibility`, `ContextJoin`, `DiagonalImage`, `ClassicalFamilies`, `QuantumCone`, `GlobalTables`, `Dephasing`, `PauliCompatibility`), `LinearInternalModel`/`RobustInternalModel`/`LearnedInternalModel`, `PerronIrreducible`, `PlaneFixedPoint` (Brouwer); (iii) **`18` cross-layer conjunctions retired (`NPC`/`NPF`)** leaving `OperationalSpace` at `12` modules; and (iv) `development/symmetry-ladder-2026-11-29/` (`.lean.txt` study proofs; `SY` `Recurrence` fold in core).
- **EN (§5 Discipline Floor additions for `RT` Stage 2 & `FS3`):**
  > - **Empirical Closed-Loop Stage 2 (`RT` rate-matched audit, `antigravity/rt-stage2-20261201`, seeds `18001..18060`):** Against self-trained learners (`p_matched = 0.73`), `headroom_adaptive` (`11/60 = 18.3%`) vs `uniform_rate_matched` (`15/60 = 25.0%`) gave **`11W/7L/42T`, `one_sided_win_p = 0.24034` → `TIE` (`adaptive_audit_principle_falsified = True`)**; earlier gains over `p = 0.40` mainly reflected audit rate (`~0.73` vs `0.40`) rather than headroom coupling.
  > - **Multiparty Geometric Oversight (`FS3`, `experiments/multiparty-geometric-oversight/`, freeze `52f31cfd55`):** Live `sqlite3` WAL 9-worker ring (`9/9` `-O` tests) returned **`6/8 PASS`** (`H1a`, `H2`, `H3`, `W1–W3`) and **`2/8 FAIL` kept unmodified** (`H0` false alarms `4/60 = 0.067` & `2/30 = 0.067 > 0.05`; `H1b` exact McNemar `p = 0.0547 > 0.05`).
- *(Matching ZH translations mirror the exact figures above and remove the stale 1 Dec lag banner on `CANONICAL-MAP.zh.md` line 5 once synced.)*

---

## (c) Incorporating `DW` Non-Dualist Relational Wording (`dw-dualist-wording/NOTE.md`)

`DW`'s rule of thumb (`dw-dualist-wording/NOTE.md` lines 50 & 163–166): *name the respect; state a pair as one relation with two ends; replace subject-object `"reads / beyond what it reads / sees / outside"` with `"makes a difference to"`, `"couples into"`, `"within the same unfolding"`, and in Chinese `"对……造成差别"`, `"耦合进"`, `"相待"`, `"所及之外"`.*

| File & Line | Current Wording (Subject–Object Residual) | Proposed Non-Dualist Replacement (EN / ZH) |
|---|---|---|
| `README-FIRST-SCREEN.md` L8 | `...only on what makes a difference to it. Because what *sustains* the selection often lies outside what *reaches* it—or because a rule resets itself only from the share it already favours—...` | `...only on differences that couple into it. Because how much is left of what *sustains* the selection can be among what makes no difference to how it selects—or because each step resets the rule only from the share already favoured—...` |
| `README-ZH.md` L15 | `任何选择……都只能对进入它所读信号的变化作出反应。由于*维系*选择者延续的条件往往落在它所*读取*的范围之外——...` | `任何选择……都只能对耦合进它、对其造成差别的变化作出反应。由于*维系*选择者延续之物还剩多少，往往恰在对其选择不造成差别之列——...` |
| `README-LEAD.md` L6 & L26 | L6: `a selection reaches only what couples into it` · L26: `what the goal does not see` | L6: `which courses a selection separates depends only on what couples into it` · L26: `Optimize hard, and what makes no difference to the goal is pushed as low as any allowed outcome leaves it` |
| `KERNEL.md` L54 / `KERNEL.zh.md` L54 | `What reads through a summary cannot separate what the summary merges` / `经一个摘要读取者，无法分开摘要所合并者` | `Any judgment factored through a summary treats alike whatever the summary merges` / `凡经由摘要分解之判断，在摘要所合并之处必同取` |
| `ONE-PAGE.md` L11 / `ONE-PAGE.zh.md` L11 *(post-cold-read)* | `so languages, people, and AI can see the way together` | `so languages, people, and AI share one checkable ground within the unfolding` / `让不同语言、人与 AI 在同一个展开之中共享可核验的公共地面` |
| `CANONICAL-MAP.md` L22 / `CANONICAL-MAP.zh.md` L24 | `while a loss it does not read grows` / `而它读不到的损失继续增长` | `while a loss that makes no difference to the selection grows` / `而对选择不造成差别的损失仍在增长` |

---

## (d) Clean `[pending ...]` Anchors for `PP1` / `PT1–PT2` / `OB1–OB2` / `S1A–S1D` / Path A

Enable each block **only after** its train merges onto `main` and receipts pass:

1. **`[pending 69b350cb train]` — `PT1` & `PT2` (Immanent Causal Pass-Through & Cancellation Lab):**
   - *Where:* `KERNEL(.zh).md` §2.3 (new bullet) + `CANONICAL-MAP(.zh).md` §1/§2/§5 + `TESTS(.zh).md`.
   - *EN Hook:*
     > `[pending 69b350cb train]` **Cross-scale pass-through (`Becoming.PassThroughDiscovery` `17` thms `0`-ax; `PassThrough.*` `35` thms std `3`):** Proves `bottleneck_merges_deep`, `redundant_copy_cannot_restore_uniform`, `bypass_restores_uniform_iff`, and stateful `endogenous_discovery_handoff_separation` / `discovery_headroom_cliff` / `handoff_erasure_refutes`. In pre-registered `experiments/passthrough-cancellation-lab/` (`960` networks, freeze `9e3ade99c8`, `6/6` `-O` tests; target link from `theories/becoming/`: `../../experiments/passthrough-cancellation-lab/README.md`): at `L = 12`, `W1` `SUPPORTED` (`bounded_passthrough` `0/60` collapse vs `bottleneck_mlp` `25/60`, `p = 8.67e-19`), **`W2` `FALSIFIED`** (`unconstrained_resnet` stayed off the cancellation manifold under 14-ep Xavier SGD, `0/60` collapse at `2x` worse MSE `0.0818` vs `0.0407`), and `W3` `SUPPORTED` (`passthrough_unaligned_head` kept reserve yet collapsed `57/60 = 95.0%`).
   - *ZH Hook:*
     > `[pending 69b350cb train]` **跨尺度因果贯通（`Becoming.PassThroughDiscovery` `17` 定理 `0` 公理；`PassThrough.*` `35` 定理 标准 `3` 公理）：** 证出 `bottleneck_merges_deep`、`redundant_copy_cannot_restore_uniform`、`bypass_restores_uniform_iff` 与有状态 `endogenous_discovery_handoff_separation` / `discovery_headroom_cliff` / `handoff_erasure_refutes`。在预注册的非线性残差对照实验室 `experiments/passthrough-cancellation-lab/`（`960` 个训练网络，冻结 `9e3ade99c8`，`6/6` `-O` 测试；成稿自 `theories/becoming/` 链接 `../../experiments/passthrough-cancellation-lab/README.md`）中，于 `L = 12` 测得：`W1` `SUPPORTED`（`0/60` 崩塌对 `25/60`，`p = 8.67e-19`）、**`W2` `FALSIFIED`**（无约束残差网在 14 轮 Xavier SGD 下未落入抵消流形，`0/60` 崩塌但 MSE 差两倍 `0.0818` 对 `0.0407`）与 `W3` `SUPPORTED`（未对齐头保持储备仍崩塌 `57/60 = 95.0%`）。

2. **`[pending 69b350cb train]` — `OB1` & `OB2` (Overlapping Boundaries & 止戈):**
   - *Where:* `KERNEL(.zh).md` §2/§3 + `CANONICAL-MAP(.zh).md` §2/§3.1/§4 + `README-LEAD.md` + `DIRECTION.md` Priority 4.
   - *EN Hook:*
     > `[pending 69b350cb train]` **Overlapping Boundaries & 止戈 (`OverlappingBoundaries` `36` thms / `61` decls across `OB1 + OB2`: `Core` + `StoppingConflictCore` `18` thms `0`-ax `Init`-only, `DynamicsAndRegimes` + `StoppingConflictDynamics` `18` thms std `3` axioms):** Formalizes the 4-regime anatomy of overlapping boundary-maintaining systems inside one causal flow and completes the second half (**止戈**, *stopping the halberd*): 3-way separation of unguarded vs grim-trigger war vs bounded reopening deterrence (`zhigePush` eternal `Viability.Kernel` even when `1 < k₁·k₂`, `zhigeHoldVec ∈ SelfGenSet` for `δ ≥ g/(1-γ)` with `δ_grim < δ_zhige`), legible defensiveness vs the security dilemma, inhibitory off-ramps, and asymmetric complementarity bounded by `Clearing` (Firewall 2).
   - *ZH Hook:*
     > `[pending 69b350cb train]` **交叠边界与止戈（`OverlappingBoundaries` 合 `OB1 + OB2` 共 `36` 定理 / `61` 声明：`Core` + `StoppingConflictCore` `18` 定理纯 `Init` `0` 公理，`DynamicsAndRegimes` + `StoppingConflictDynamics` `18` 定理标准 `3` 公理）：** 刻画同一因果流中边界维持系统交叠时的四象限机制，并补全后半幅「**止戈**」（《左传》止戈为武之义）：三路分离无防备、冷酷触发全面冲突与有界非扩张可重开威慑（即便 `1 < k₁·k₂`，`zhigePush` 仍守永恒 `Viability.Kernel`；`δ ≥ g/(1-γ)` 时 `zhigeHoldVec ∈ SelfGenSet` 且 `δ_grim < δ_zhige`）、可辨识防御对安全困境、抑制性停顿降级与受 Firewall 2 `Clearing` 约束的非对称互补共存。

3. **`[pending 69b350cb train]` — `S1A–S1D` (Stratum 1 Formal Completion & Rule 9 Joins):**
   - *EN/ZH Hook:* `S1A` resolves `OperationalSpace.CommutingBroadcast` arbitrary finite-dim mixed-state Barnum necessity (`quantum_broadcastable_iff_commute`, keeping `OperationalSpace` at `12` mods, updating `KERNEL(.zh).md` §2.2 Tier `+1` Row 4 & `CANONICAL-MAP(.zh).md` §3.3 Row 6); `S1B` adds `0`-ax `Becoming.CatalyticOpenComposition` (`KERNEL(.zh).md` §2.3); `S1C` adds `0`-ax `Becoming.OpenSiteCapDiscovery` (`KERNEL(.zh).md` & `CANONICAL-MAP(.zh).md` §3.1 `Q2`); `S1D` wires Rule-9 cross-region joins for `DeadlineCore`, `Network.pooled_le`, and unified `FinitePrefixFirewall` (`KERNEL(.zh).md` §1.2–§1.3).

4. **`[pending f9e0d4dc / 33e5f295]` — `PP1` Three-Paper Portfolio & Path A Empirical Contact:**
   - *EN Hook (for `README-FIRST-SCREEN.md`, `CANONICAL-MAP.md`, `KERNEL.md` Ways In):*
     > `[pending 33e5f295]` **Peer-Reviewed Paper Portfolio (`papers/knowing-from-within/`):** Paper 1 (*Immanent Modeling and Monitors*, `8,503` words), Paper 2 (*Immanent Evaluation Without a Transcendent Should*, `9,367` words), and Paper 3 (*Knowing and Valuing from Within*, `8,637` words, integrating `tools/daoli.py` and `OpenConcern.HarmAwareCondensation`), verified by `companion/verify_paper_claims.py` (`861` Lean entries, `17`+`4` receipts, `19` exhibits) and cross-model adversarial refereeing (`REFEREE-AUDIT-LOG.md`). Strictly local per Rule 7.
   - *EN Hook (for `CANONICAL-MAP.md` §5 & `TESTS.md`):*
     > `[pending f9e0d4dc]` **Path A Prospective Empirical Pipeline Contact:** Live non-toy ML training/oversight diagnostics running `tools/daoli.py`, anytime Ville e-processes, Wald–Chernoff probes, and SGD tracking checks under pre-registered falsifiers.
