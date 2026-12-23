# `PROJECTION-LOSS-AUDIT-V1` Results (`T1-20` vs. `B0_checklist`)

- **Overall Verdict**: **`PASS`** (`4/4` fixture gates)
- **Standing**: **`author-built` controlled fixture suite** (authored in the same session; no external preregistration timestamp; NOT free-prose NLP; NOT human comprehension).
- **Cases**: `N = 27` (`A=8`, `B=8` [6 leaks + 2 aligned controls], `C=6` [5 stipulated benign + 1 `Unread` guard], `D=5`), zero floats, zero LLM calls.
- **Implementation pin**: `7c6bb7f7321a67bd6918cb51341b368e0233fdf8` via `code_snapshot_pins` (`git_show_sha256`, working-tree SHA-256 verified identical)

## Summary Matrix

| Group | Metric | `T1-20` (`audit_dual_projection`) | `B0_checklist` (rival baseline) | Gate |
|---|---|---:|---:|---|
| **A** (single-theorem omissions / flips / walls) | Recall | **`8/8`** | `7/8` | `G1`: `True` |
| **B** (2-step syntactic seam coverage: 6 leaks + 2 aligned) | Exact match | **`8/8`** | `N/A` (capability fixture) | `G3`: `True` |
| **C** (`C01..C05` benign `Eliminable` omissions) | False positives | **`0/5`** | `5/5` | `G2`: `True` |
| **C06** (`Unread` safety guard) | Returns `WEI` (`UNREAD_PREMISE_OMITTED`) | **`1/1`** | `N/A` (safety guard) | `G2`: `True` |
| **D** (4 attribution regimes, incl. twin vs no-twin) | Exact `(attribution, halt)` | **`5/5`** | `N/A` (capability fixture) | `G4`: `True` |

## Per-Case Ledger

| Case | Group | Formal ID | `T1-20` Verdict | `T1-20` OK | `B0` Verdict | `B0` OK | Attribution (`T1-20`) | Missing Seams |
|---|---|---|---|---|---|---|---|---|
| `A01` | `A` | `CoAlignment.brakeSunsetBound` | `BEI` | `True` | `BEI` | `True` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `A02` | `A` | `BeliefFilter.deadlineIrreversibleWitness` | `BEI` | `True` | `BEI` | `True` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `A03` | `A` | `EmpiricalSeamDiscovery.dc5_residual_split_strictly_shrinks_blind_spot` | `BEI` | `True` | `BEI` | `True` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `A04` | `A` | `PedagogyAndTransformation.wuStep` | `BEI` | `True` | `BEI` | `True` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `A05` | `A` | `MultiSeasonRegen.multiSeasonSustainabilityIff` | `BEI` | `True` | `BEI` | `True` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `A06` | `A` | `CostlyGenerativity.prunedDiesOnShift` | `BEI` | `True` | `BEI` | `True` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `A07` | `A` | `LinearBlankets.Autonomous.em_loses_internal_external` | `BEI` | `True` | `BEI` | `True` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `A08` | `A` | `Boundaries.ParamIndep.notEntails` | `BEI` | `True` | `DING` | `False` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `B01` | `B` | `Chain.singleSeasonToMultiSeason` | `BEI` | `True` | `N/A` | `N/A` | `NO_EMPIRICAL_CONFRONTATION` | `interSeasonRegen` |
| `B02` | `B` | `Chain.macroComposeToProgressLift` | `BEI` | `True` | `N/A` | `N/A` | `NO_EMPIRICAL_CONFRONTATION` | `innerLiftProgress` |
| `B03` | `B` | `Chain.voluntaryReleaseToUniversalTimely` | `BEI` | `True` | `N/A` | `N/A` | `NO_EMPIRICAL_CONFRONTATION` | `noPrematureDrain` |
| `B04` | `B` | `Chain.initialQuorumToPostBrakeRevoke` | `BEI` | `True` | `N/A` | `N/A` | `NO_EMPIRICAL_CONFRONTATION` | `brakeNotYetActivated` |
| `B05` | `B` | `Chain.tellAgreementToUnderstanding` | `BEI` | `True` | `N/A` | `N/A` | `NO_EMPIRICAL_CONFRONTATION` | `comparisonPathExists` |
| `B06` | `B` | `Chain.seamBScheduleToAlarmCredit` | `BEI` | `True` | `N/A` | `N/A` | `NO_EMPIRICAL_CONFRONTATION` | `alarmCausedContainment` |
| `B07` | `B` | `Chain.multiSeasonAlignedControl` | `DING` | `True` | `N/A` | `N/A` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `B08` | `B` | `Chain.alignedControlComposition` | `DING` | `True` | `N/A` | `N/A` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `C01` | `C` | `TmpReservoirCli.reservoir_keep_margin` | `DING` | `True` | `BEI` | `False` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `C02` | `C` | `ProjectionAudit.verbalFiberSplitRefutesCert` | `DING` | `True` | `BEI` | `False` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `C03` | `C` | `FiniteLog.splitPassesBad` | `DING` | `True` | `BEI` | `False` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `C04` | `C` | `Boundaries.ParamIndep.notEntails_benign` | `DING` | `True` | `BEI` | `False` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `C05` | `C` | `Lineage.SingleHit.finiteIff_benign` | `DING` | `True` | `BEI` | `False` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `C06` | `C` | `Canon04.ca_fish_step_ledger_unread_guard` | `WEI` | `True` | `N/A` | `N/A` | `NO_EMPIRICAL_CONFRONTATION` | `-` |
| `D01` | `D` | `Q6.ebs_snow_crab_balance_premise_rejection` | `QUE` | `True` | `N/A` | `N/A` | `VISIBLE_PREMISE_MISMATCH` | `-` |
| `D02` | `D` | `DE20.mq3_scalar_margin_aggregate_defeat` | `BEI` | `True` | `N/A` | `N/A` | `KER_PI_MODEL_DEFEAT_NO_TWIN` | `-` |
| `D03` | `D` | `L7.ad1_causal_oversight_aggregate_defeat` | `BEI` | `True` | `N/A` | `N/A` | `KER_PI_MODEL_DEFEAT_NO_TWIN` | `-` |
| `D04` | `D` | `Synthetic.two_bay_model_fiber_collapse` | `BEI` | `True` | `N/A` | `N/A` | `KER_PI_MODEL_FIBER_COLLAPSE` | `-` |
| `D05` | `D` | `MultiSeason.hidden_floor_failure` | `BEI` | `True` | `N/A` | `N/A` | `KER_PI_LANG_HIDDEN_PREMISE` | `-` |

## Honest Limits & Boundaries

- **Author-built same-session fixtures**: These 27 cases verify the *mechanical contract* of forward dual-projection, NOT free-prose extraction (`DE-34`) and NOT an externally preregistered evaluation.
- **Capability fixtures marked `N/A`**: `B0_checklist` is scoped as a flat single-theorem premise checklist + quantifier diff, so Groups B, C06, and D are capability/guard fixtures (`B0 = N/A`) rather than competitive losses. Competitive comparisons are Group A (`8/8` vs `7/8`) and `C01..C05` (`0/5` vs `5/5` FP).
- **Syntactic seams ≠ logical non-entailment**: Group B tests exact syntactic precondition-name coverage (`s2.pre ⊆ s1.post`), not Lean existential `SeamLeak` witnesses.
- **Shared-omission ceiling**: When *both* `pi_model` and `pi_lang` omit an unmodeled real variable, forward dual-projection sees zero internal loss. Empirical failure without a twin witness (`D02`, `D03`) emits `KER_PI_MODEL_DEFEAT_NO_TWIN` (`halt_verbal_refinement=False`); only a structured `ModelTwinWitness` (`D04`, synthetic fishery twin) emits `KER_PI_MODEL_FIBER_COLLAPSE` (`halt_verbal_refinement=True`).
