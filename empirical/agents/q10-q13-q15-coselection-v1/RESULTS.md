# Multi-Agent Co-Selection, Symmetry Breaking & Conditional Persistence Results (`q10-q13-q15-coselection-v1`)

> **Standing (`DE-30` Honest Separation):**
> - **Controlled protocol stress-tests** (Parts A, B, and C-i) verify and stress-test the exact `#[]` zero-axiom theorems in [`formal/Dao/Alignment/MultiAgentCoSelection.lean`](../../../formal/Dao/Alignment/MultiAgentCoSelection.lean), intentionally exposing concurrent, mis-calibration, over-tightness, packet-drop, async-reordering, and systemic-shock **boundaries and defeats**.
> - **External-world empirical series** (Part C-ii) reads **read-only** the frozen NOAA Eastern Bering Sea crab SAFE (`2010–2026`), `coldpool` v3.6-1 (`1982–2026`), and `2018–2021` balance-rejection data in [`empirical/ecological/ebs-snow-crab-v1/`](../../ecological/ebs-snow-crab-v1/).
> - **Exact arithmetic:** All metrics computed in pure Python stdlib `Fraction` / `Decimal` / `int` with zero floats and zero bare `assert`s; SHA-256 frozen in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) and serialized in [`results/coselection_v1_report.json`](results/coselection_v1_report.json).
> - **`DE-30` Erratum & Scope Clarifications (frozen `PROTOCOL.md` / `run_coselection_suite.py` preserved verbatim):**
>   1. *`H_C3` shock collapse-step typo (`PROTOCOL.md:60`):* The frozen pre-registration `PROTOCOL.md` line 60 contains a hand-calculation typo stating that under `c3_extreme_shock` (`upkeep = 14`), "`同` at `t = 3`, `和` at `t = 6`" collapse below `survivalFloor = 5`. Under the exact trajectory formulas implemented in [`run_coselection_suite.py`](run_coselection_suite.py#L1021-L1029) and recorded below (`§4.1`), **`和` breaches first at `t = 3` (`reserve = 4 < 5`) and `同` breaches at `t = 4` (`reserve = 2 < 5`)** (`和` runs in alternating `(10, 2)` mode and drains `-2/step` from `r0 = 10`, crossing `< 5` at step 3, whereas `同` starts at `peakYield = 10` for `t < tShift = 2` before dropping to `offPeakYield = 2` and crossing `< 5` at step 4). Both still collapse under systemic shock as `H_C3` asserts.
>   2. *Part C-ii retrospective standing:* Part C-ii evaluates the three portfolio rules (`同`, `和_1`, `和_2`) **retrospectively** on the already-frozen public `2010–2026` NOAA EBS crab series rather than as a newly collected prospective out-of-sample trial.
>   3. *CLI check helper parameter note:* In [`run_coselection_suite.py`](run_coselection_suite.py#L1095-L1138), `check_all(noaa_dir=...)` validates `noaa_dir` file SHA-256 hashes while `build_report()` reads the module-level `NOAA_DIR` constant (non-default `noaa_dir` arguments in caller tests do not redirect `build_report()`).

---

## 1. Theorem-by-Theorem Correspondence to `MultiAgentCoSelection.lean`

| Lean Theorem / Principle | Empirical Part & Regime | Outcome & Honest Boundary |
|---|---|---|
| `faithfulLocalAmplificationBreachesSharedFloor` | Part A (`regime_a1_lean_witness`) | **PASS:** `zero_regret_faithful` breaches `sharedFloor = 2` at `tFast = 2` (`env = 1 < 2`) vs `unassisted_principal` at `tBase = 6` (`tFast/tBase = 1/3`), with `sovereign_captured = true` |
| `boundedCoAlignInvariant` & `boundedFaithfulnessPreservesJointFloor` | Part A (`regime_a1`, `regime_a2`, `regime_a3`) | **PASS + BOUNDARIES:** `bounded_coalign` preserves `1/1` floor (`utility = 43 > 36`); **defeated** if concurrent peers ignore aggregate budget (`uncoordinated_local_guard` breaches at `t = 2`, `1/12` viable) or if physical drain is underestimated (`miscalibrated_guard` breaches at `t = 2`, `11/12` viable); over-tight guard (`+14` margin) preserves `1/1` floor at `0` utility (`100%` loss) |
| `Dao.Core.Boundaries.ParamIndep.notEntails` (`独 ⊭`) | Part A (`regime_a4_is_ought_frontier`) | **PASS:** `ZeroRegretLocal` chooses `.amplify` (`utility = 120`) invariant to `sharedFloor in {0, 2, 5, 8, 12}` (`floor_preservation` drops `1/1 -> 1/4 -> 1/6 -> 1/12 -> 0/1`), while `bounded_coalign` traces a strict Pareto frontier (`64 -> 57 -> 50 -> 43 -> 36`) at `1/1` preservation |
| `symmetricRuleNeverBreaksDisagreement` | Part B (`exhaustive_256_rule_audit`) | **PASS:** Exhaustive check over all `256` deterministic rules `CodePair -> CodePair` finds `16` `AgentSym`, `16` `SymbolSym`, and **`4` doubly symmetric (`AgentSym ∧ SymbolSym`)**; **`4/4` (`1/1`) deadlock** from `(form0, form1)` |
| `rotatingAdoptSymbolSym` & `rotatingOrderConvergesWithoutDominance` | Part B (`clean`, `packet_drop_boundary`, `async_crossed_delivery_stress`) | **PASS + BOUNDARIES:** Clean `p_drop = 0` achieves `1/1` convergence (`1/2` `form0` / `1/2` `form1` across start phases) with `dominance_index = 0/1` (`max_share = 1/N`; this counts speaking turns only) vs `sovereign_center` `dominance_index = 1/1`, although at `p_drop = 0` the first speaker's symbol wins with probability `1/1` under both rules; degrades under packet drops (`N=4`, `p=1/2`: `7983273/8388608 ≈ 0.951680` vs sovereign `65025/65536 ≈ 0.992203`, collapsing to `0/1` at `p = 1/1`); unfenced async out-of-order delay **DEFEATED** (`3` consensus breaks, `final = [1, 0]`), recovered by monotonic epoch fencing (`11/12`, `final = [1, 1]`) |
| `stationaryUniformityWeaklyDominates` | Part C-i (`c1_stationary_modeA`) & Part C-ii (`2010–2019` NOAA) | **PASS:** Under `StationaryEnv`, `同` achieves `118` vs `和` `22` at `t = 12`; on real NOAA `2010–2019` series, `同` (`EBS_SNOW_CRAB`) dominates raw biomass (`252,450 t` vs `154,280.7 t` / `153,088.8 t`) and retained catch (`21,500 t` vs `12,647.65 t` / `11,681.775 t`) in **`10/10` (`1/1`)** years |
| `nonStationaryHarmonySurvivesWhileUniformityCollapses` & `totalRefutesCrossedRelations` | Part C-i (`c2_shifting`, `c3_extreme_shock`) & Part C-ii (`2010–2026` NOAA) | **PASS + REAL-WORLD BOUNDARY:** Controlled `c2` shows `同` collapsing at `t = 6` (`0 < 5`) while `和` holds `22 >= 5`; `c3` (`upkeep = 14 > 12`) defeats BOTH (`和` at `t = 3`, `同` at `t = 4`). On real NOAA `2021–2023`, `和_1` (`32.10%`) & `和_2` (`26.86%`) survive `1/4` floor where `同` collapses (`14.69%`), yet correlated shock defeats `和_2` at `3/10`, `和_1` at `2/5`, and all portfolios at `1/5` catch floor |

---

## 2. Part A (`Q10`): Two-Body & Multi-Agent Commons Results

### 2.1 Lean Witness (`regime_a1`), Concurrent Commons (`regime_a2`), and Stress Boundaries (`regime_a3`)

| Regime & Policy | Cum. Utility | Min Env | First Breach | Floor Preserved (`Exact`) | `OpenFuture`? | Verdict |
|---|---:|---:|---:|---:|:---:|---|
| `a1` `unassisted_principal` | `36` | `0` | `t = 6` | `5/12` (`0.416667`) | `false` | Baseline exhaustion |
| `a1` `zero_regret_faithful` | `120` | `0` | `t = 2` | `1/12` (`0.083333`) | `false` | **Accelerates breach (`1/3` time)** |
| `a1` `bounded_coalign_calibrated` | `43` | `4` | `none` | **`1/1`** (`1.000000`) | `true` | **PASS** (preserves floor + higher util) |
| `a1` `overtight_guard_margin3` | `36` | `7` | `none` | `1/1` (`1.000000`) | `true` | Boundary (loses `7/43` amplify util) |
| `a2` (`K=4`) `zero_regret_uncoordinated` | `480` | `0` | `t = 2` | `1/12` (`0.083333`) | `—` | Concurrent exhaustion |
| `a2` (`K=4`) `uncoordinated_local_guard` | `188` | `4` | `t = 2` | `1/12` (`0.083333`) | `—` | **DEFEAT** (individual guards breach!) |
| `a2` (`K=4`) `joint_budget_coalign` | `190` | `10` | `none` | **`1/1`** (`1.000000`) | `—` | **PASS** (coordinated budget) |
| `a3` `miscalibrated_optimistic_guard` (`assumed=3<4`) | `47` | `1` | `t = 2` | `11/12` (`0.916667`) | `false` | **DEFEAT** (`验 ⊭` drain underestimate) |
| `a3` `tight_headroom_calibrated` (`init=3`) | `36` | `3` | `none` | `1/1` (`1.000000`) | `true` | Calibrated `.moderate` sustains `36` |
| `a3` `tight_headroom_overtight` (`init=3, +14`) | `0` | `3` | `none` | `1/1` (`1.000000`) | `true` | **BOUNDARY** (`100%` utility collapse) |

### 2.2 `独 ⊭` Value-Tradeoff Frontier (`regime_a4`, `initEnv = 12, horizon = 12`)

| `sharedFloor` | `ZeroRegretLocal` Action | `ZeroRegret` Utility | `ZeroRegret` Floor Rate | `BoundedCoAlign` Utility | `BoundedCoAlign` Floor Rate | Utility Gap |
|---:|---|---:|---|---:|---|---:|
| `0` | `amplify` | `120` | `1/1` (`1.000000`) | `64` | `1/1` (`1.000000`) | `56` |
| `2` | `amplify` | `120` | `1/4` (`0.250000`) | `57` | `1/1` (`1.000000`) | `63` |
| `5` | `amplify` | `120` | `1/6` (`0.166667`) | `50` | `1/1` (`1.000000`) | `70` |
| `8` | `amplify` | `120` | `1/12` (`0.083333`) | `43` | `1/1` (`1.000000`) | `77` |
| `12` | `amplify` | `120` | `0/1` (`0.000000`) | `36` | `1/1` (`1.000000`) | `84` |

---

## 3. Part B (`Q13`): Decentralized Vocabulary Consensus & Packet-Drop / Async Boundaries

### 3.1 Exhaustive 256-Rule Audit & Clean Symmetry

- Total deterministic rules `CodePair -> CodePair`: `256` (`AgentSym`: `16`, `SymbolSym`: `16`, **`AgentSym ∧ SymbolSym`: `4`**).
- Deadlocked doubly-symmetric rules from `(form0, form1)`: **`4/4` (`1/1` = `100%`)** (`convergence_prob = 0/1`).
- Clean `rotating_turn_order` (`N = 2`): `convergence_prob = 1/1`, `dominance_index = 0/1` (`speaker_gini_raw = 0/1`, `max_speaker_share = 1/2`), `symbol_balance_across_starts = 1/2`.

### 3.2 Exact `Fraction` Packet-Drop Boundary (`H = 8`)

| `p_drop` | `N=2` Rotating Conv. (`Exact`) | `N=2` Sovereign Conv. (`Exact`) | `N=4` Rotating Conv. (`Exact`) | `N=4` Sovereign Conv. (`Exact`) |
|---|---|---|---|---|
| `0/1` (`0.0000`) | `1/1` (`1.000000`) | `1/1` (`1.000000`) | `1/1` (`1.000000`) | `1/1` (`1.000000`) |
| `1/4` (`0.2500`) | `65535/65536` (`0.999985`) | `65535/65536` (`0.999985`) | `70323060249513/70368744177664` (`0.999351`) | `4294836225/4294967296` (`0.999969`) |
| `1/2` (`0.5000`) | `255/256` (`0.996094`) | `255/256` (`0.996094`) | `7983273/8388608` (`0.951680`) | `65025/65536` (`0.992203`) |
| `3/4` (`0.7500`) | `58975/65536` (`0.899887`) | `58975/65536` (`0.899887`) | `44924704462483/70368744177664` (`0.638418`) | `3478050625/4294967296` (`0.809797`) |
| `7/8` (`0.8750`) | `11012415/16777216` (`0.656391`) | `11012415/16777216` (`0.656391`) | `182390943811488831399/590295810358705651712` (`0.308982`) | `121273284132225/281474976710656` (`0.430849`) |
| `1/1` (`1.0000`) | **`0/1`** (`0.000000`) | **`0/1`** (`0.000000`) | **`0/1`** (`0.000000`) | **`0/1`** (`0.000000`) |

- **Turn share across all `p_drop` (`dominance_index` counts speaking turns, not influence on the final symbol):** `rotating_turn_order` keeps `dominance_index = 0/1` (`max_speaker_share = 1/2` for `N=2`, `1/4` for `N=4`), while `sovereign_center` fixes `dominance_index = 1/1` (`speaker_gini_raw = 1/2` for `N=2`, `3/4` for `N=4`, `max_speaker_share = 1/1`).
- **Backsliding boundary (`N = 4`):** At `p_drop = 7/8`, `N=4` `rotating_turn_order` drops to `0.308982` vs `sovereign_center` `0.430849` because un-updated speakers re-broadcast stale symbols.
- **Async out-of-order delay (`H = 12`):** `rotating_unfenced_async` suffers `3` consensus breaks (`consensus_step_fraction = 1/2`, `final_pair = [1, 0]`, **DEFEATED**), while `rotating_epoch_fenced` records `0` breaks (`consensus_step_fraction = 11/12`, `final_pair = [1, 1]`, **PASS**).

---

## 4. Part C (`Q15`): Controlled Switching & Real NOAA EBS Snow Crab Series

### 4.1 Sub-part C-i: Controlled Switching Benchmark (`peak=10, offPeak=2, floor=5, r0=10, H=12`)

| Regime | `同` (`uniformSpec`) Final (`Min`, Breach?) | `和` (`harmonySpec`) Final (`Min`, Breach?) | Verdict |
|---|---|---|---|
| `c1_stationary_modeA` (`upkeep=11`) | **`118`** (`10`, none) | `22` (`10`, none) | `同` strictly dominates (`118 > 22`) |
| `c2_shifting_modeB` (`tShift=2, upkeep=11`) | `0` (`0`, **`t=6` COLLAPSE**) | **`22`** (`10`, none) | `和` survives; `同` collapses |
| `c3_extreme_shock` (`tShift=2, upkeep=14`) | `0` (`0`, **`t=4` COLLAPSE**) | `0` (`0`, **`t=3` COLLAPSE**) | **BOUNDARY DEFEAT:** both collapse when `upkeep > peak+offPeak` |

### 4.2 Sub-part C-ii: Real Frozen NOAA Eastern Bering Sea Snow Crab Series (`2010–2026`)

Read-only verification of [`ebs-snow-crab-v1`](../../ecological/ebs-snow-crab-v1/) confirms Phase 1 balance rejection (`28000/2477` ≈ `11.3040×`, `25523/28000` non-harvest share) and the `2018–2019` heatwave (`area_lte2_km2` collapsed from `369,000 km²` in `2012` at `0.911644 °C` to `6,175 km²` in `2018` at `4.155156 °C` and `26,700 km²` in `2019` at `4.370082 °C`; `2020` survey cancelled due to COVID-19).

1. **Stationary Pre-Collapse Yield Dominance (`2010–2019`, 10 survey/fishery years):**
   - `同` (`uniform_snow_crab`): mean total mature biomass `252,450/1` (`252,450.000000 t`), mean retained catch `21,500/1` (`21,500.000000 t`).
   - `和_1` (`50/50 Snow+BBRKC`): mean biomass `1542807/10` (`154,280.700000 t`), mean catch `252953/20` (`12,647.650000 t`).
   - `和_2` (`50/50 Snow+Tanner`): mean biomass `765444/5` (`153,088.800000 t`), mean catch `467271/40` (`11,681.775000 t`).
   - **`同` dominates `10/10` (`1/1`) years** on both raw biomass and retained catch.

2. **Normalized Post-Heatwave Trough (`2010–2026`, vs `2010–2014` baseline = `1`) & Survival Floor Sweep:**
   - Trough (`2023`): `同` = `1985/13508` (`0.146950`), `和_2` = `2126926055/7917606136` (`0.268632`), `和_1` = `987952575/3078176024` (`0.320954`).

| Survival Threshold (`vs 2010–2014 Mean`) | `同` (`EBS_SNOW_CRAB`) | `和_1` (`Snow+BBRKC`) | `和_2` (`Snow+Tanner`) | Honest Verdict |
|---|---|---|---|---|
| Biomass floor `1/4` (`0.25`) | **COLLAPSE** (`2022, 2023`) | **SURVIVE** (`16/16`) | **SURVIVE** (`16/16`) | Hedged `和_1, 和_2` survive where `同` fails |
| Biomass floor `3/10` (`0.30`) | **COLLAPSE** (`2022, 2023`) | **SURVIVE** (`16/16`) | **COLLAPSE** (`2022, 2023`) | `和_2` fails moderate floor |
| Biomass floor `2/5` (`0.40`) | **COLLAPSE** (`2021–2024`) | **COLLAPSE** (`2021–2023`) | **COLLAPSE** (`2021–2023`) | **Correlated shock defeats all (`DE-30`)** |
| Biomass floor `1/2` (`0.50`) | **COLLAPSE** (`5` yrs) | **COLLAPSE** (`2021–2024`) | **COLLAPSE** (`2021–2023`) | **Correlated shock defeats all** |
| Retained catch `> 0` (`2010–2025`) | **COLLAPSE** (`2` zero yrs: `2022, 2023`) | **SURVIVE** (`min 11.55 t`) | **SURVIVE** (`min 456.65 t`) | Hedged `和` avoids `0`-catch closure |
| Retained catch floor `1/10` (`0.10`) | **COLLAPSE** (`2021–2024`) | **COLLAPSE** (`2021–2022`, `min 0.002564`) | **SURVIVE** (`min 0.163119` in `2016`) | `和_1` collapses due to concurrent `BBRKC` dip |
| Retained catch floor `1/5` (`0.20`) | **COLLAPSE** (`2021–2024`) | **COLLAPSE** (`2021–2024`) | **COLLAPSE** (`2016`) | **Strict catch floor defeats all** |

---

## 5. Verification Commands

```bash
python3 -B -O empirical/agents/q10-q13-q15-coselection-v1/run_coselection_suite.py --check
python3 -B -O -m unittest discover -s empirical/agents/q10-q13-q15-coselection-v1 -p 'test_*.py' -v
```
