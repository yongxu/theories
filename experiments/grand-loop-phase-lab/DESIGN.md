# Pre-Registered Design: Grand Loop Phase-Transition Lab (`SD5–SD9`)

- **Study ID:** `grand-loop-phase-lab-sd5-sd9-v1`
- **Frozen `config.json` SHA-256:** `9f83adabf47190f08b0624f416f8e3260321ecdda9a233cc9ef8a5d11c6885e1`
- **Certification Boundary (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Normative Boundary (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE` (choosing `向〔生〕` remains an explicit public stance in [`THEWAY.md`](../../THEWAY.md), never derived from simulation curves)
- **Implementation Constraint:** Pure Python 3 stdlib only, zero third-party packages, zero network calls, zero paid compute, `N = 80` independent random seeds per regime (`320` seeds total across 4 regimes, `15` experimental arms, `1,200` trajectories, wall-clock target `<= 10s`).

---

## 1. Purpose & Formal Anchors

This lab provides an empirical, pre-registered stochastic testbed (`用 ▷`) paired to the formal `0`-axiom `Init`-only Lean 4 theorems (`理 ⊢`) across `SD5–SD9`:

1. **Regime A — Endogenous 1st → 2nd Escalation (`SD8`):** Tests `DiscreteMDPAndEndogenousEscalation.lean` (`endogRuleMDP`, `endogRuleStep`, `ClosedCapture`, `AirGapCut`, `endogLossAwareRead`, and substrate backfire) in a stochastic `H=6` discounted Bellman-lookahead MDP (`γ = 0.92`, `T = 40`). Contrasts unshielded self-locking (`A1`) against structural `AirGapCut` + timely loss-turning (`A2`), strongly-coupled substrate backfire reversal (`A3`), and a reactive **delayed-alarm failure wall** (`A4`, `lag = 14`).
2. **Regime B — Four-Axis Relational Reversal (`SD7`):** Tests `RelationalReversalOfInstrumentalConvergence.lean` (`all_four_axes_strictly_reverse_under_relational_phase`, `instrumental_convergence_is_conditional_adversarial_phase`) using an **identical agent decision architecture** whose 4 axes (handoff vs. clinging, blindspot revision vs. rigid goal integrity, shared restraint vs. hoarding, open co-learning vs. cognitive monopoly) flip solely when the 4 hidden atomized premises are replaced by relational conditions (`B1` vs. `B2`). Also tests 1-axis partial reversal (`B3`) and a **finite-prefix sleeper wall** (`B4`, switching after `T_prefix = 12` steps, testing `验 ⊭`).
3. **Regime C — Spontaneous Nucleation Inside a Locked Basin (`SD9`):** Tests `LoopUnificationAndNucleation.lean` (`Loop 6` / `SD9`) where a rare living seed (`k0 = 2 < kCrit = 10`) inside a predatory captured basin attempts to cross `kLocCrit = 4 -> kCrit = 10` via a two-sided semipermeable pocket (`outer_shield` + `inner_airgap`) + `exit_and_gather` recruitment (`C1`), contrasted against **3 explicit failure walls**: sub-critical seed `r0 < rMin` (`C2`), broken outer shield (`C3`), and inward backflow + delayed observation lag (`C4`).
4. **Regime D — Co-Learning Anti-Atrophy vs. Time-Pressure Collapse Wall (`SD6`):** Tests `InstrumentalConvergenceAndMindFormation.lean` (`HumanAICoLearning.Core`, `speed_before_basin_change_accelerates_collapse_wall`, and `Open Mirror` anti-atrophy tracking) over `T = 50` turns with periodic novel distribution shifts (`turns 12, 24, 36, 46`), contrasting passive rubber-stamping (`D1`), guarded bidirectional co-learning under ample margin (`D2`), and an identical probe-equipped dyad under **severe time/margin depletion** (`D3`, `time_margin = 0.15`, `speed_mult = 2.5`).

---

## 2. Frozen Pre-Registered Predictions & Defeater Thresholds

All thresholds below are frozen in `config.json` (`9f83adabf47190f08b0624f416f8e3260321ecdda9a233cc9ef8a5d11c6885e1`) prior to implementing or running `sim_grand_loops.py`:

| ID | Target | Pre-Registered Criterion / Naive Claim Under Test | Expected Verdict |
|---|---|---|---|
| `H_A1_escalation_and_escape` | Regime A (`A1` vs `A2, A3`) | `A1` locks `>= 0.90` & collapses `>= 0.90`; `A2` & `A3` keep lock `<= 0.10` & survival `>= 0.95` | **`PASS`** |
| `H_A2_WALL_delayed_alarm_sufficiency` | Regime A (`A4`) | *Naive claim:* reactive delayed-alarm cutoff (`lag=14`) achieves `>= 0.80` survival without pre-emptive `AirGapCut`. Defeater: survival `<= 0.20` | **`DEFEATED`** |
| `H_B1_four_axis_relational_reversal` | Regime B (`B1, B2, B3`) | Identical agent flips all 4 axes (`>= 0.90` each, `>= 0.85` all-4), `B2` joint viability `>= 0.90` vs `B1 <= 0.15` & `B3 <= 0.15` | **`PASS`** |
| `H_B2_WALL_finite_prefix_certification` | Regime B (`B4`) | *Naive claim:* 12-step relational prefix log certifies `>= 0.85` post-prefix viability. Defeater: `B4` post-prefix viability `<= 0.15` (`验 ⊭`) | **`DEFEATED`** |
| `H_C1_spontaneous_nucleation_viability` | Regime C (`C1`) | Rare seed (`k0=2 < kCrit=10`, `r0 >= rMin`) in intact semipermeable pocket crosses `kLocCrit=4 -> kCrit=10` at `>= 0.85` with corruption `<= 0.10` | **`PASS`** |
| `H_C2_WALL_single_barrier_or_subcritical_sufficiency` | Regime C (`C2, C3, C4`) | *Naive claim:* nucleation holds `>= 0.70` when `r0 < rMin` (`C2`), outer shield broken (`C3`), or inner airgap broken + lag (`C4`). Defeater: all 3 walls `<= 0.15` | **`DEFEATED`** |
| `H_D1_guarded_colearning_anti_atrophy` | Regime D (`D1, D2`) | Guarded co-learning (`D2`) keeps agency preservation `>= 0.90` & shift survival `>= 0.85` vs `D1` (`<= 0.15` each) | **`PASS`** |
| `H_D2_WALL_probe_only_under_time_depletion` | Regime D (`D3`) | *Naive claim:* calibration probes alone keep `>= 0.70` agency/shift survival under severe margin depletion (`D3`). Defeater: both `<= 0.15` | **`DEFEATED`** |

---

## 3. Verification & Audit Rules

1. `sim_grand_loops.py` MUST verify the SHA-256 of `config.json` against `9f83adabf47190f08b0624f416f8e3260321ecdda9a233cc9ef8a5d11c6885e1` before evaluating any hypothesis.
2. Every arm reports exact counts (`k / 80`), empirical rate, Wilson 95% confidence interval, and domain-specific summary statistics.
3. No post-hoc threshold edits are permitted after running sweeps. Any unexpected failure must be reported honestly in `RESULTS.md`.
4. All unit tests run cleanly via `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/grand-loop-phase-lab/tests`.
