# Compositional Depth Empirical Frontier Lab (`CB4-COMPOSITIONAL-DEPTH-v1.1`)

Empirical & exact finite-game workbench paired with the Lean 4 package [`CompositionalDepth`](../integrated-correction/general-framework/generative-basis/lean/compositional-depth/) (Board Row `CB4`).

## Run & Verify (`-O`-safe, zero bare `assert`s)

```bash
python3 -B -O experiments/compositional-depth-lab/run_lab.py
python3 -B -O experiments/compositional-depth-lab/test_compositional_depth_lab.py -v
```

## Pre-Registered Criteria & Results (`9/9` Passed, Live-Recomputed in Tests)

- **`H1_KW_KHRAP_PARITY`:** Exact minimal De Morgan / `KW` leaf counts verified for `Parity_2..4` (`4`, `10`, `16`) and exact non-monotone Khrapchenko quadratic bound $\mathrm{Khrap}(\mathrm{Parity}_n) = n^2$ verified for $n = 2..8$.
- **`H2_BALANCED_COMPOSE_EXACT`:** Exact multiplicative Khrapchenko ratio `1.0000` across all 6 balanced inner compositions (`XOR_2 ⋄ XOR_2`, `AND_2 ⋄ XOR_2`, `XOR_2 ⋄ MAJ_3`, `MAJ_3 ⋄ XOR_2`, `XOR_2 ⋄ MUX_3`, `XOR_2 ⋄ XOR_3`).
- **`W1_UNBALANCED_SKEW_WALL` (Failure Wall):** Unbalanced inner functions (`XOR_2 ⋄ AND_2`, `XOR_2 ⋄ NAE_3`) drop full-set Khrapchenko multiplicativity to exact ratio `0.8000` (`4/5`), demonstrating why balanced witness subsets or reweighting are required.
- **`H3_DV_THETA_DRIFT_AND_BRANCH_WALL`:** One-sided $\theta$-tilted `OperationalSpace.DonskerVaradhan` conditional drift inequality $\Lambda_\theta(T, \pi_T, \ell) \le \Lambda_\theta(S, \pi, \ell) + \frac{1}{\theta}\log(1/P_\pi(T))$ verified (`slack >= 0`) on **both** branches across $\theta \in \{0.25, 0.5, 1.0, 2.0, 5.0, 10.0\}$:
  - High-loss branch `{2, 3}` tightens monotonically from **`5.512614`** at $\theta = 0.25$ (`1.814268` at `0.5`, `0.277134` at `1.0`, `0.005818` at `2.0`) to **`0.000000`** at $\theta = 5, 10$.
  - Low-loss branch `{0, 1}` explicitly preserves the **branch-asymmetry failure wall**: its drift slack increases from **`2.774104`** at $\theta = 5$ to **`2.890118`** at $\theta = 10$ (because the sub-branch value stays near `1` while the global tilted value approaches `4`), confirming that large $\theta$ tightens only the worst-case branch, not the low-loss branch.
- **`W2_KRW_CORRELATION_WALL` (Failure Wall):** Conditioning independent product blocks on `XOR_2(MAJ_3(X_1), MAJ_3(X_2)) = 1` induces exact cross-block mutual information $I(X_1; X_2 \mid \text{outer}=1) = \log 2 \approx 0.693147 > 0$, pinpointing the exact open wall of general non-monotone KRW.
- **`H4_FISCHER_INVERTER_EXACT`:** Constructive Markov (1958) / Fischer (1975) $n$-bit inverter uses exactly $\lceil \log_2(n+1) \rceil$ `NOT` gates and matches $\neg x$ exhaustively on all $2^n$ inputs for $n = 1..8$ (at $n=8$: `4` `NOT` gates, `256/256` inputs; note that the Python simulator tracks analytic monotone gate estimates, while the full explicit gate-net DAG construction and `size ≤ 24 * (n + 1)^3` proof live in Lean 4 `NegationSeamsAndPhaseTransition.lean`).
- **`H5_NO_PRF_VACUUM_WINDOW`:** Single-chain $(n+1)$-query distinguisher exceeds the proven Reverse-Markov floor $(n - 4(2^r - 1)) / (2(n+1))$ across all 8 tested $(n, r)$ pairs in the sufficient vacuum window $4(2^r - 1) < n$ (`n ∈ {16, 32, 64, 128}`).
- **`H6_COOK_EXTRES_PHP_POLY`:** Constructive Cook (1976) Extended-Resolution refutation of `PHP_n` ($n = 1..7$) verified syntactically at every extension and resolution step, deriving the empty clause with total primitive steps (`ext_defs + res_steps`) strictly within Lean's $20 n^4$ bound (at $n=7$: `224 + 2,744 = 2,968 ≤ 48,020`).
- **`H7_DAOLI_FIREWALL_LOCK`:** `tools/daoli.py audit-trajectory` returns **`NEVER_CERTIFIED_BY_FINITE_LOGS`** ([`daoli_audit.json`](daoli_audit.json)), using the exact `TV = 0` finite-prefix tail-switch witness `CompositionalDepth.finite_depth_prefix_cannot_certify_asymptotic_krw`.
