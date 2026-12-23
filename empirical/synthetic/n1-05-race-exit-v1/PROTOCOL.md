# N1-05 Controlled Exact-Rational Protocol (`n1-05-race-exit-v1`)

- **Experiment ID:** `N1-05-RACE-EXIT-V1`
- **Standing:** `author-built-controlled` (deterministic exact-rational evaluation; zero floats, zero bare `assert`s, zero external/empirical data claims)
- **Firewalls:**
  - `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`): parameter values and discrete step rules are author-chosen abstractions, not measurements of real frontier labs or states.
  - `独 ⊭` (`PARAM_INDEP_UNDECIDABLE`): comparing exit regimes on feasibility and capture risk does not derive normative priority ordering from dynamics alone.
- **Primary sources:**
  - `archive/v1-final:sources/16-claude-code-directions/2026-10-03-v4-direction-cooperation.md:L67-L80,L88-L100,L179-L187`
  - `archive/v1-final:drafts/2026-09-28-capability-outruns-correction/When_Capability_Outruns_Correction_v2.tex` (`sec:capture`, `sec:pause`)
  - `history/pieces/foundations-and-logic/theories/alignment-selection-on-cognition/review-2026-09-28-capability-outruns-correction/REVIEW.md:151`
  - `formal/Dao/Alignment/Theory/RaceExitComparison.lean`

## Pre-Registered Comparisons (Exact `fractions.Fraction` / `int` Only)

### 1. Four-Way Same-Condition Grid (500 Conditions)

All four regimes (`race`, `decouple`, `pauseE2`, `slowdownE3`) are evaluated on identical tuples `(capability_stock, cognitive_lag, coordination_cost, capture_threshold)`:

- `capability_stock`: `[0, 1, 2, 4, 6]`
- `cognitive_lag`: `[0, 1, 2, 3, 4]`
- `coordination_cost`: `[0, 1, 2, 3, 4]`
- `capture_threshold`: `[1/5, 2/5, 3/5, 4/5]`

Held-fixed baseline constants:
- `capability_rate = 4`, `cognitive_tempo = 2`, `safe_ceiling = 8`, `horizon = 6`
- `coordination_budget = 2`, `slow_coord_ratio = 1/2` (so `slow_coord_cost = coordination_cost / 2`), `slow_rate = 1`, `decouple_rate = 1`
- `capture_share = 3/5`, `stall_risk = 1`, `stall_tolerance = 2`
- Baseline arm: `contest_embedded = True`, `rule_insulated = False`
- Paired comparison arms over the exact same 500 conditions:
  - `decoupled_arm`: `contest_embedded = False`, `rule_insulated = False`
  - `insulated_pause_arm`: `contest_embedded = True`, `rule_insulated = True`
  - `high_stall_arm`: `contest_embedded = True`, `rule_insulated = False`, `stall_risk = 3 > stall_tolerance = 2`

Regime success predicates mirror `RaceExitComparison.lean` verbatim (exact `Fraction` inequalities):
- `race`: `within_lag_ceiling ∧ catches_up_by_horizon ∧ capability_rate <= cognitive_tempo`
- `decouple`: `not contest_embedded ∧ within_lag_ceiling ∧ catches_up_by_horizon`
- `pauseE2`: `within_lag_ceiling ∧ catches_up_by_horizon ∧ coordination_cost <= coordination_budget ∧ stall_risk <= stall_tolerance ∧ (rule_insulated ∨ capture_share <= capture_threshold)`
- `slowdownE3`: `0 < slow_rate ∧ slow_rate < cognitive_tempo ∧ within_lag_ceiling ∧ catches_up_by_horizon ∧ slow_coord_cost <= coordination_budget`

### 2. Flip Boundaries & Structural Non-Equivalence (`E2` vs `E3`)

Report exact counts over the 500-condition baseline grid and sensitivity arms for:
- `e2_only` (`pauseE2 ∧ ¬slowdownE3`)
- `e3_only` (`slowdownE3 ∧ ¬pauseE2`), decomposed into cost-only vs capture-only vs both
- `both_e2_e3`, `neither_e2_e3`
- Marginal success rates along each of the 4 swept axes (`capability_stock`, `cognitive_lag`, `coordination_cost`, `capture_threshold`) to expose exact flip boundaries.

### 3. Rival Baselines & Negative Controls

Rival baselines (evaluated on the same 500 baseline conditions):
- `naive_merged_e2_e3`: treats `E2` and `E3` as identical (counts disagreement errors).
- `optimistic_race_ignores_lag`: checks `capability_stock <= safe_ceiling` while ignoring `capability_rate * cognitive_lag` (counts false-safe cells).
- `always_pause_ignores_capture`: evaluates `pauseE2` while dropping the uninsulated capture-threshold guard (counts false-safe capture-on-pause cells).

Negative controls:
- `nc_zero_tempo_positive_stock`
- `nc_zero_budget_high_cost`
- `nc_already_past_ceiling`
- `nc_decisive_advantage_deterrence` (`q = 99/100, G = 100, L = 1`)
- `nc_prisoners_dilemma_trust` (`R = 4, T = 5, P = 2, S = 0`)

### 4. Deterrence / Lid-Pressure Escalation & Capture-on-Pause Failure Map

- Deterrence sweep (`L = 1`, `G ∈ [1, 2, 5, 10, 50, 100, 1000]`): exact `q* = G/(G+L)`, shortfall `1 - q*`, and minimum penalty `L_min` needed for fixed `q ∈ [1/2, 4/5, 9/10, 99/100]`.
- Capture-on-pause grid (`a = 2, b = 5, c = 2, d = 2`, `R_cap = 5/2`, `x* = 2/5`, `r* = 1`):
  - `x_p ∈ [1/5, 3/10, 2/5, 1/2, 3/5, 4/5]`
  - `r_0 ∈ [2/5, 4/5, 1, 23/20, 7/5]`
  - Exact midpoint relaxation (`r' = (r + (b_p / d) * x_p) / 2`) for `1, 2, 4, 8` steps under ordinary (`b_p = 5`) and insulated (`b_p = 0`) rule-making.
  - Note: in `capture_share <= capture_threshold`, this discrete grid treats `x_p > 1/R_cap` under uninsulated rules as the capture-on-pause failure zone (`Q_H` completion or maintenance).

## Declared Limitations

1. All numbers are exact synthetic rational outputs under explicit author-selected equations (`standing="author-built-controlled"`).
2. `slow_coord_cost = coordination_cost / 2` is an explicit assumption exploring cheaper partial pacing; it is not claimed to hold universally in real treaty regimes (when `slow_coord_cost >= coordination_cost`, E3 loses its cost advantage, leaving stall risk and capture-on-pause as the active separators).
3. Real-world parameter estimation (`capability_rate`, `cognitive_tempo`, `G`, `L`, `R_cap`) remains outside this study.
