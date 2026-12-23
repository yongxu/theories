# N1-05 Controlled Exact-Rational Results (`n1-05-race-exit-v1`)

- **Standing:** `author-built-controlled` (exact `fractions.Fraction` / `int` only, zero floats, zero bare `assert`s)
- **Firewalls:** `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`), `独 ⊭` (`PARAM_INDEP_UNDECIDABLE`)
- **Scope note:** Synthetic grid comparison over author-chosen rules; NOT empirical estimates of real-world capability rates, penalties, or capture parameters.

## 1. Four-Way Same-Condition Arms (500 identical conditions per arm)

| Arm | `race` | `decouple` | `pauseE2` | `slowdownE3` | `e2_only` | `e3_only` | `both` | `neither` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| baseline (embedded, uninsulated) | 0 | 0 | 150 | 460 | 12 | 322 | 138 | 28 |
| decoupled (uninsulated) | 0 | 460 | 150 | 460 | 12 | 322 | 138 | 28 |
| embedded (insulated pause) | 0 | 0 | 300 | 460 | 24 | 184 | 276 | 16 |
| embedded (high stall risk 3 > 2) | 0 | 0 | 0 | 460 | 0 | 460 | 0 | 40 |
| embedded (equal slow cost) | 0 | 0 | 150 | 276 | 12 | 138 | 138 | 212 |

## 2. Baseline Rival Baselines & Failure Decomposition

- `naive_merged_e2_e3` disagreements on baseline grid: **334/500**
- `optimistic_race_ignores_lag` false-safe cells on baseline grid: **300/500**
- `always_pause_ignores_capture` false-safe cells on baseline grid: **150/500**
- Baseline `e3_only` failure reasons (overlapping): cost=184, uninsulated_capture=230, stall=0
- Equal-cost arm (`slow_coord_cost = coordination_cost`): `e2_only = 12`, `e3_only = 138` (non-equivalence persists via capture-on-pause alone, and via stall risk in `high_stall`).

## 3. Flip Boundaries (Baseline Arm)

### Axis: `capability_stock`

| Value | `n` | `race` | `decouple` | `pauseE2` | `slowdownE3` |
|---|---:|---:|---:|---:|---:|
| `0` | 100 | 0 | 0 | 30 | 100 |
| `1` | 100 | 0 | 0 | 30 | 100 |
| `2` | 100 | 0 | 0 | 30 | 100 |
| `4` | 100 | 0 | 0 | 30 | 100 |
| `6` | 100 | 0 | 0 | 30 | 60 |

### Axis: `cognitive_lag`

| Value | `n` | `race` | `decouple` | `pauseE2` | `slowdownE3` |
|---|---:|---:|---:|---:|---:|
| `0` | 100 | 0 | 0 | 30 | 100 |
| `1` | 100 | 0 | 0 | 30 | 100 |
| `2` | 100 | 0 | 0 | 30 | 100 |
| `3` | 100 | 0 | 0 | 30 | 80 |
| `4` | 100 | 0 | 0 | 30 | 80 |

### Axis: `coordination_cost`

| Value | `n` | `race` | `decouple` | `pauseE2` | `slowdownE3` |
|---|---:|---:|---:|---:|---:|
| `0` | 100 | 0 | 0 | 50 | 92 |
| `1` | 100 | 0 | 0 | 50 | 92 |
| `2` | 100 | 0 | 0 | 50 | 92 |
| `3` | 100 | 0 | 0 | 0 | 92 |
| `4` | 100 | 0 | 0 | 0 | 92 |

### Axis: `capture_threshold`

| Value | `n` | `race` | `decouple` | `pauseE2` | `slowdownE3` |
|---|---:|---:|---:|---:|---:|
| `1/5` | 125 | 0 | 0 | 0 | 115 |
| `2/5` | 125 | 0 | 0 | 0 | 115 |
| `3/5` | 125 | 0 | 0 | 75 | 115 |
| `4/5` | 125 | 0 | 0 | 75 | 115 |

## 4. Deterrence Threshold Escalation (`L = 1`)

| `G` | `q* = G/(G+L)` | `1 - q*` | Deterred at `q = 99/100`? |
|---:|---:|---:|---|
| `1` | `1/2` | `1/2` | `True` |
| `2` | `2/3` | `1/3` | `True` |
| `5` | `5/6` | `1/6` | `True` |
| `10` | `10/11` | `1/11` | `True` |
| `50` | `50/51` | `1/51` | `True` |
| `100` | `100/101` | `1/101` | `False` |
| `1000` | `1000/1001` | `1/1001` | `False` |

## 5. Capture-on-Pause Map (`a=2, b=5, c=2, d=2, R_cap=5/2, x*=2/5, r*=1`)

- `capture_completed_by_pause`: **9/30**
- `capture_maintained_by_pause`: **6/30**
- `capture_unwound_by_pause`: **4/30**
- `stays_below_capture`: **6/30**
- `boundary_saddle`: **5/30**
- Insulated pause (`b_p = 0`) ends strictly below `r* = 1` at step 8 in all 30/30 cells: **`True`**
- Lean witness check: `(3/5, 4/5)` -> ordinary step 1 `r = 23/20` (> 1, enters `Q_H`); insulated step 1 `r = 2/5` (< 1); `(3/10, 23/20)` -> ordinary step 1 `r = 19/20` (< 1, enters `Q_L`).

## 6. Negative Controls

- `nc_zero_tempo_positive_stock`: `{'race': False, 'decouple': False, 'pauseE2': False, 'slowdownE3': False}`
- `nc_zero_budget_high_cost`: `{'pauseE2': False, 'slowdownE3': False}`
- `nc_already_past_ceiling`: `{'race': False, 'decouple': False, 'pauseE2': False, 'slowdownE3': False}`
- `nc_decisive_advantage_deterrence`: `{'q': '99/100', 'G': '100', 'L': '1', 'q_star': '100/101', 'deterrence_holds': False}`
- `nc_prisoners_dilemma_trust`: `{'R': '4', 'T': '5', 'P': '2', 'S': '0', 'any_belief_makes_coop_best': False}`
