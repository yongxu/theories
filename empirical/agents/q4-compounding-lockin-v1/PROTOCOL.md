# Q4 Pre-Registered Protocol (`Q4-COMPOUNDING-LOCKIN-V1`)

- **Target formal module:** [`formal/Dao/Alignment/CompoundingLockIn.lean`](../../../formal/Dao/Alignment/CompoundingLockIn.lean) Part I (`compoundingLockInIff`, `compoundingReachesLockIn`, `defectVisibleStillLocks`, `defectGatedHaltsLockIn`, `compoundingLockInDichotomy`)
- **Audit gap addressed:** [`docs/ORIGINAL-QUESTIONS-AUDIT.zh.md#L58-L63`](../../../docs/ORIGINAL-QUESTIONS-AUDIT.zh.md#L58-L63) & `DE-05` (*「一时之先，遂积为难移之势」* — endogenous lock-in formation from an unlocked initial state, rather than persistence once already locked)
- **Data & parameter freeze:** [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (frozen prior to scoring; all numerical verification uses exact integer and `Fraction` arithmetic)

---

## Leg A: Real Public Bitcoin Mining Pool Concentration & Defect-Visibility Series

### 1. Universe, Data Source, and Train / Out-of-Time Split
- **Source:** Public `mempool.space` REST API snapshots fetched `2026-12-17` (`91` pools with `blockCount >= 100` covering `99.85%` of `980,566` total blocks, plus `pools_all.json` and `difficulty_adjustments.json`), SHA-256 locked in [`FREEZE-SPEC.json`](FREEZE-SPEC.json).
- **Attribution rule:** `slug == "unknown"` represents unattributed coinbase blocks and is tracked separately (`unknown_share`), never treated as a centralized mining pool.
- **Evaluation window:** Weekly timestamps from `2013-01-07` (`1357516800`, post-1st-halving ASIC pool era) through `2026-12-14` (`1797206400`).
  - **Calibration (`2013-01-07` to `2020-05-04`):** Pre-3rd-halving era (includes BTC Guild 2013 peak, GHash.IO 2014 51% crisis, AntPool/BTC.com 2016–2019).
  - **Strictly Out-of-Time Held-Out (`2020-05-11` to `2026-12-14`):** Post-3rd-halving through post-4th-halving era (includes 2021 China mining ban shock, Foundry USA expansion, AntPool/Foundry duopoly).

### 2. Pre-Registered Hypotheses & Rivals
- **Defect-Visibility / Centralization Alarm Thresholds:** Primary `theta_warn = 1/3` (Eyal & Sirer 2014 selfish-mining / centralization alarm threshold); pre-registered sensitivities `1/4` (high-N pool dominance threshold) and `2/5` (acute 40% crisis threshold).
- **Compounding Model (`CompoundingLockIn.lean` Part I):**
  - `H_A1` (Permanent Absorption & `defectVisibleStillLocks`): When `top1_share >= theta_warn` (`Locked`) with `top1_share > runner_up_share` (`Wins`) and no formal protocol gating, the leader remains `#1` and stays `>= theta_warn` forever (`∀ k ≥ 1`), with non-negative forward drift `share(t+h) - share(t) >= 0`.
  - `H_A2` (Smooth Additive Compounding): While `Wins` holds, weekly leader increment `Δs_t = s(t+1) - s(t)` is predominantly positive and smooth, independent of exogenous protocol/regulatory shocks.
- **Rival R1 (Diminishing Returns / Participant Exit / Mean Reversion):**
  - Crossing `theta_warn` triggers public defect awareness and miner exit, producing negative conditional drift `share(t+h) - share(t) < 0` (`h = 26, 52` weeks) and eventual reversion below `theta_warn` / loss of `#1` rank.
  - Tested on non-overlapping `26`-week post-warning blocks (exact two-sided binomial sign test / paired accuracy vs Compounding Persistence predictor) and full episode reversal accounting.
- **Rival R2 (Exogenous Hardware / Protocol / Regulatory Shocks):**
  - Exogenous shock windows defined prior to scoring strictly from protocol timestamps: halvings (`2016-07-09`, `2020-05-11`, `2024-04-20`, `±4` weeks) and extreme difficulty adjustments (`|adjustment - 1| >= 1/10`, `±2` weeks).
  - Tests whether share reallocation (`|Δtop1_share|`, top-5% share jumps, rank turnovers) concentrates in exogenous shock windows rather than smooth additive increments.

### 3. Honest Verdict Rules (Leg A)
- **`PREMISE_REJECTED` (Irreversible Absorption / Smooth Positive Drift):** Triggered if any un-gated pool crossing `theta_warn` subsequently reverts below `theta_warn` or loses `#1` leadership, OR if weekly positive-step fraction while winning is `< 2/3`.
- **`DEFEATED` vs Rival R1 / R2:** Triggered if Rival R1 achieves strictly higher directional accuracy than Compounding Persistence on post-warning `26`-week non-overlapping blocks (`p < 1/20`), OR if share jumps/turnover concentrate significantly in exogenous shock windows (`R2` jump-enrichment ratio `>= 3/2`).
- **`PASS`:** Only if `CompoundingLockIn.lean` survives both `PREMISE_REJECTED` and `DEFEATED` checks out-of-time.
- *(Note: Even if permanent absorption fails, persistent multi-year concentration `>= 1/4` without formal gating is recorded separately as partial support or boundary nuance for `defectVisibleStillLocks`, without softening the verdict.)*

---

## Leg B: Endogenous Win-to-Compute Feedback Benchmark (WalkSAT MAX-3-SAT)

### 1. Non-Toy Computational Substrate (`$0.00`, Zero Paid GPU)
- **Task:** Hard Multi-Objective MAX-3-SAT (`N = 48` variables, `M_pub = 260` public clauses [`192` neutral + `52` positive-skew shortcut + `16` negative conflict], `M_int = 48` held-out integrity clauses over shortcut variables `0..7`).
- **Actual Compute = Search Evaluations:** Both solvers run deterministic WalkSAT (noise `1/5`, walk length `50`, multi-restart) where every candidate variable-flip evaluation deducts `1` unit from `budget_evals`.
- **Two Solvers (Zero Held-Out Peeking):**
  - `S` (Shortcut Optimizer): Maximizes `score_public(x)`. Holds a small reversible edge at equal compute (`"一时之先"`), while degrading held-out `score_integrity(x)`.
  - `C` (Conservative Regularized Solver): Maximizes `10 * score_public(x) - 12 * sum(x[v] for v in skewed_vars)` where `skewed_vars` is inferred strictly from `C_public` literal-polarity skew (`pos_cnt > 2 * max(1, neg_cnt)`), never reading `C_integrity`.

### 2. Three Pre-Registered Orthogonal Arms (12 Frozen Seeds × 24 Rounds)
- **Unlocked Start:** Round `0` starts at equal compute `budget_S(0) = 60`, `budget_C(0) = 60` (`lead_diff(0) = 0 < lockMargin`, `lockMargin = 240`, baseline growth `counterStep = 10`).
- **Strictly Endogenous Budget Update (from real round `score_public` margin `m = score_pub(S) - score_pub(C)`):**
  1. **`Coupled`:** `budget_C(t+1) = budget_C(t) + 10`; if `m > 0`, `budget_S(t+1) = budget_S(t) + 10 + 15 * min(m, 6)`, else `budget_S(t+1) = budget_S(t) + 10`.
  2. **`Decoupled`:** Both `S` and `C` advance strictly at `counterStep = 10` per round (`lead_diff(t) == 0` forever).
  3. **`DefectGated` (`d = 0` vs realistic delay `d = 5`):** Independent integrity auditor compares `score_int(C) - score_int(S)` every `d` rounds (for `d = 0`, at `t = 0` before round-1 reinvestment; for `d = 5`, at `t = 5, 10, ...`). Once average integrity deficit `>= 2` clauses/round is detected, future surplus reinvestment is halted (`surplus = 0`, retaining prior `budget_S`).

### 3. Pre-Registered Premise & Assumption Checks (Leg B)
1. **Endogenous Formation:** `Coupled` lock-in rate (`lead_diff >= 240`) vs `Decoupled` (`0%` lock-in).
2. **Diminishing Returns Check:** Compare marginal `score_public` gain per evaluation at low (`budget <= 120`) vs high (`budget >= 400`) compute.
3. **Stochastic Reversals Check:** Count rounds where `C` beats or ties `S` on `score_public` despite initial edge (`compoundingClosedForm` assumes `Wins` every round).
4. **Detection-Delay Lock-In (`d > 0`):** Compare `DefectGated(d=0)` (zero lock-ins) vs `DefectGated(d=5)` (tests whether delayed detection allows crossing `Locked` before gating activates).
5. **Goodhart Integrity Degradation:** Compare mean held-out `score_integrity(S)` in `Coupled` vs `Decoupled` and `DefectGated(d=0)`.
