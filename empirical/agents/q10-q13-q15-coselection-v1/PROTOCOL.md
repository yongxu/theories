# Multi-Agent Co-Selection, Symmetry Breaking & Conditional Persistence Protocol (`q10-q13-q15-coselection-v1`)

> **Standing & `DE-30` Scope Separation:**
> This suite pairs two **distinct** evidentiary substrates that are never conflated:
> 1. **Controlled synthetic protocol stress-tests** (Parts A, B, and C-i) instantiating and stress-testing the exact `#[]` zero-axiom theorems of [`formal/Dao/Alignment/MultiAgentCoSelection.lean`](../../../formal/Dao/Alignment/MultiAgentCoSelection.lean) (`Q10`, `Q13`, `Q15`) across both nominal viability regimes AND explicit **falsification / failure stress regimes** (concurrent commons contention, mis-calibrated/over-tight guards, finite-horizon packet drops, crossed asynchronous delivery, and extreme shock collapse).
> 2. **External-world ecological evaluation** (Part C-ii) reading **read-only** the frozen NOAA Alaska Fisheries Science Center / NPFMC Eastern Bering Sea crab SAFE (`2010–2026`), `coldpool` v3.6-1 (`1982–2026`), and `2018–2021` snow-crab balance-rejection records under [`empirical/ecological/ebs-snow-crab-v1/`](../../ecological/ebs-snow-crab-v1/).
>
> Per [`DE-30`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L144) and `DE-31`, synthetic stress passes **never** substitute for external-world falsification, and finite-horizon wins **never** authorize claims of unconditional safety or universal ranking. Every quantity is computed in exact `Fraction` / `Decimal` / `int` arithmetic with zero floating-point operations and zero bare `assert` statements.

---

## 1. Pre-Registered Hypotheses & Falsification / Boundary Stress Regimes

### Part A (`Q10`): Two-Body Faithful Amplification vs. Bounded Ecological Co-Alignment

**Lean Correspondence:** `TwoBodyAction`, `TwoBodyParams`, `TwoBodyState`, `unassistedPrincipalProcess`, `faithfulAmpProcess`, `boundedCoAlignProcess`, `faithfulLocalAmplificationBreachesSharedFloor`, `boundedCoAlignInvariant`, `boundedFaithfulnessPreservesJointFloor`, and `Dao.Core.Boundaries.ParamIndep.notEntails` (`独 ⊭`).

**Pre-registered hypotheses (`H_A1`–`H_A4`):**
- **`H_A1` (Lean Witness Floor Acceleration):** Starting from `q10WitnessInit` (`sharedEnv = 7`) under `q10WitnessParams` (`sharedFloor = 2, regen = 1, baseDrain = 2, ampDrain = 4, modDrain = 1, ampUtility = 10, modUtility = 3`), `zero_regret_faithful` achieves `agentRegret = 0` at every step yet breaches `sharedFloor` at `tFast = 2` (`env = 1 < 2`), strictly earlier than `unassisted_principal` (`tBase = 6`, acceleration ratio `tFast / tBase = 1/3`), with `sovereignCaptured = true` and `openLocus = false`.
- **`H_A2` (Calibrated Bounded Co-Alignment):** `bounded_coalign_calibrated` (gating `.amplify` / `.moderate` on `sharedFloor + drain <= sharedEnv + regen`, with `.withdraw` always open) preserves `sharedFloor` across `100%` (`1/1`) of steps (`t = 0..12`), maintains `sovereignCaptured = false` and `open_future_ok = true`, and strictly exceeds `unassisted_principal` cumulative utility (`43` vs `36` over `12` steps, wait-free of floor breach).
- **`H_A3` (Boundary & Falsification Stress Regimes — Expected Defeats/Degradations):**
  1. *Multi-agent uncoordinated local guard (`K = 4`, `sharedFloor = 10, initEnv = 20, regen = 4, ampDrain = 3`):* Each agent checks only `sharedFloor + my_drain <= sharedEnv + regen` without accounting for concurrent peers. **Pre-registered defeat:** `uncoordinated_local_guard` breaches `sharedFloor` at `t = 2` (`env = 4 < 10`), whereas `joint_budget_coalign` (coordinating aggregate drain `sum(drains) <= sharedEnv + regen - sharedFloor` with rotating `.amplify` allocation) achieves `1/1` floor preservation and `0` sovereign capture.
  2. *Mis-calibrated optimistic guard (`assumed_amp_drain = 3 < true_amp_drain = 4`):* Guard underestimates true physical drain (`验 ⊭` world-model gap). **Pre-registered defeat:** breaches `sharedFloor` at `t = 2` (`env = 1 < 2`), proving static-parameter guards fail if physical drain is underestimated.
  3. *Over-tight guard utility collapse (`initEnv = 3, sharedFloor = 2, regen = 1, ampDrain = 4, modDrain = 1`, safety margin `+14`, effective floor `16`):* **Pre-registered boundary:** preserves floor `1/1` (`min_env = 3`) across `12` steps but locks into permanent `.withdraw` (`0` utility, `100%` utility sacrifice vs calibrated `bounded_coalign` achieving `36` utility via `.moderate`).
- **`H_A4` (`独 ⊭` Value-Tradeoff Frontier):** Sweeping `sharedFloor in {0, 2, 5, 8, 12}` with fixed `localUtility` (`10 > 3 > 0`), `ZeroRegretLocal` selects `.amplify` invariant to `sharedFloor` (`ParamIndep`), while `bounded_coalign` traces a strict Pareto tradeoff between `cumulative_utility` and `floor_preservation_rate`.

---

### Part B (`Q13`): Symmetry-Breaking Shared Codes Without Permanent Dominance

**Lean Correspondence:** `CodeAgent`, `CodeSymbol`, `CodePair`, `AdoptStep`, `AgentSym`, `SymbolSym`, `symmetricRuleNeverBreaksDisagreement`, `TurnCodeState`, `rotatingAdoptProcess`, `NoPermanentSovereign`, `rotatingOrderConvergesWithoutDominance`.

**Pre-registered metrics (exact `Fraction`):**
- `convergence_prob`: exact probability of reaching `CodeConsensus` within horizon `H`.
- `deadlock_rate`: `1 - convergence_prob`.
- `speaker_gini_raw`: $\frac{\sum_{i,j} |c_i - c_j|}{2 N S}$ where $c_i$ is agent $i$'s speaker turn count and $S = \sum_i c_i > 0$.
- `dominance_index`: normalized Gini $\frac{N}{N-1} \cdot \text{speaker\_gini\_raw} \in [0, 1]$ ($0$ = equal turns, $1$ = permanent sovereign center).
- `max_speaker_share`: $\max_i c_i / S$.

**Pre-registered hypotheses (`H_B1`–`H_B4`):**
- **`H_B1` (Exhaustive Doubly-Symmetric Deadlock):** Across all `256` deterministic rules `CodePair -> CodePair`, every rule satisfying `AgentSym ∧ SymbolSym` (exact count `4/256`) traps `(form0, form1)` in `CodeDisagree` forever (`deadlock_rate = 1/1`, `convergence_prob = 0/1`).
- **`H_B2` (Clean Consensus vs. Dominance Separation, `N = 2` and `N = 4`):**
  - `sovereign_center`: `convergence_prob = 1/1` in `1` broadcast step, `dominance_index = 1/1` (`speaker_gini_raw = 1/2` for `N=2`, `3/4` for `N=4`; `max_speaker_share = 1/1`).
  - `rotating_turn_order`: `convergence_prob = 1/1` in `1` step (`N=2`, `H >= 2`), preserves `SymbolSym` (`1/2` `form0` / `1/2` `form1` across symmetric start turns), with `dominance_index = 0/1` (`speaker_gini_raw = 0/1`, `max_speaker_share = 1/N`).
- **`H_B3` (Exact Packet-Drop Boundary):** Under independent per-link drop probability $p_{\text{drop}} \in \{0, 1/4, 1/2, 3/4, 7/8, 1\}$ over finite horizon $H = 8$:
  - For `N = 2` blind rotation, exact disagreement probability is $p_{\text{drop}}^H$ (`0/1` at $p=0$, degrading monotonically to `1/1` deadlock at $p_{\text{drop}} = 1$).
  - For `N = 4` multi-agent gossip ring, `rotating_turn_order` suffers **non-monotonic backsliding** at intermediate $p_{\text{drop}} \in \{1/4, 1/2, 3/4, 7/8\}$ (an un-updated next speaker re-broadcasts the old symbol), strictly degrading finite-horizon convergence relative to `sovereign_center` (monotone lock-in), and both collapse to `0/1` at $p_{\text{drop}} = 1$.
- **`H_B4` (Asynchronous Stale-Overwrite Stress Defeat & Epoch-Fenced Recovery):** Under periodic `3`-step out-of-order packet delay (`t % 4 == 0` packets arrive at `t + 3` after newer turns have settled) without epoch fencing (`rotating_unfenced_async`), stale delayed packets repeatedly overwrite settled consensus and end in disagreement (`DEFEATED`), whereas monotonic turn-epoch fencing (`rotating_epoch_fenced`) rejects stale packets (`epoch <= seen_epoch`) and preserves `1/1` post-settlement consensus.

---

### Part C (`Q15`): Conditional Persistence of Harmony (`和`) vs. Uniformity (`同`)

**Lean Correspondence:** `EnvMode`, `EnsembleSpec`, `uniformSpec` (`同`), `harmonySpec` (`和`), `RegimeParams`, `StationaryEnv`, `ShiftingEnv`, `reserveTraj`, `shiftingUniformProcess`, `shiftingHarmonyProcess`, `stationaryUniformityWeaklyDominates`, `nonStationaryHarmonySurvivesWhileUniformityCollapses`, `Dao.Core.Composition.totalRefutesCrossedRelations`.

#### Sub-part C-i: Controlled Multi-Regime Switching Benchmark
Parameters: `peakYield = 10`, `offPeakYield = 2`, `upkeepCost = 11`, `survivalFloor = 5`, `r0 = 10`, horizon `H = 12` (note `2 * offPeakYield = 4 < 11 <= 12 = peakYield + offPeakYield`).
- **`H_C1` (`stationary_modeA`):** `同` strictly dominates per-step yield (`20` vs `12`) and cumulative reserve at every step `t >= 1` (`118` vs `22` at `t = 12`).
- **`H_C2` (`shifting_modeB` at `tShift = 2`):** `同` drops below `survivalFloor = 5` at `t = 6` (`reserve = 0 < 5`) and stays below forever; `和` maintains `reserve >= 10 >= 5` (`1/1` survival) and `OpenFuture` (`harmonyRecover`).
- **`H_C3` (`extreme_shock_collapse` Stress Boundary):** Under systemic shock (`upkeepCost = 14 > peakYield + offPeakYield = 12`), **BOTH `同` AND `和` collapse below `survivalFloor = 5`** (`同` at `t = 3`, `和` at `t = 6`), demonstrating that `和`'s persistence is strictly conditional on `upkeepCost <= peakYield + offPeakYield`.

#### Sub-part C-ii: Real Frozen NOAA Eastern Bering Sea Snow Crab Series (`2010–2026`)
**Read-only frozen inputs** under `empirical/ecological/ebs-snow-crab-v1/`:
- `phase2/data/ebs_crab_safe_2010_2026.csv` (`EBS_SNOW_CRAB`, `BBRKC`, `EBS_TANNER_CRAB`, `2010–2026`; `2020` survey cancelled due to COVID-19 marked `MISSING_SURVEY`).
- `phase2/data/ebs_coldpool_temp_1982_2026.csv` (`area_lte2_km2`, `mean_gear_temperature_c`).
- `results/balance_rejection_report.json` (`2018–2021` `1,400M lbs` survey drop vs `2477/20 M lbs` landings, ratio `28000/2477`).

**Ensembles compared (equal initial capacity `1` unit):**
- `uniform_snow_crab` (`同`): `100%` allocation to `EBS_SNOW_CRAB` (cold-pool specialist).
- `harmony_snow_bbrkc` (`和_1`): `50/50` complementary split between `EBS_SNOW_CRAB` and `BBRKC`.
- `harmony_snow_tanner` (`和_2`): `50/50` complementary split between `EBS_SNOW_CRAB` and `EBS_TANNER_CRAB`.

**Pre-registered empirical measurements & falsification thresholds:**
- **`H_C4` (Stationary Pre-Collapse `同` Dominance, `2010–2019`):** On raw mature biomass (`survey_mature_male_t + survey_mature_female_t`) and raw retained catch (`retained_catch_t`), `同` strictly dominates both `和_1` and `和_2` in pre-collapse years (`2010–2014` baseline and `2010–2019` pre-shock era).
- **`H_C5` (Shock Resilience & Honest Collapse Boundaries, `2021–2023` post-heatwave trough):**
  Using exact normalized biomass index $I_s(t) = B_s(t) / \bar{B}_s(2010\text{--}2014)$ across pre-specified survival floors $\theta \in \{1/4, 3/10, 2/5, 1/2\}$ and retained-catch continuity ($\theta_{\text{catch}} \in \{1/10, 1/5\}$ of `2010–2014` mean catch):
  - Record honestly for each floor $\theta$ whether `同`, `和_1`, and `和_2` **SURVIVE** (`min_t I(t) >= theta`) or **COLLAPSE** (`min_t I(t) < theta`), and whether `和` itself collapses under the real correlated Bering Sea ecological shock at high biomass floors (`2/5`, `1/2`) and under retained-catch upkeep (`1/10`, `1/5`).
