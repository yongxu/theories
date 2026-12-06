# Adversarial Review Notes — Row `TC0-1` (Deep-Water Scout B)

*Audit executed 6 December 2026 via read-only `claude -p --model opus --effort high --permission-mode plan --no-session-persistence` on all 7 worktree files prior to final commit and queue-card drop.*

Every P0, P1, and P2 finding raised by the hostile referee was verified directly and fixed before finalizing the commit.

## P0 Findings & Exact Fixes

1. **P0-1 (`Theorem A4a(3)` overclaim on depth-1 $\mathbf{AC}^0[2]$ minimality & `GapMCSP` membership):**
   - *Finding:* Depth-1 $\mathbf{AC}^0[2]$ only *computes* $H_{\text{mask}} \cdot y$ for linear codes, not *decides* $H_{\text{mask}} \cdot y \in H(Y)$; "exact minimal threshold" lacked lower bounds against $\mathbf{AC}^0[p]$ ($p$ odd) or $\mathbf{AC}^0 \circ \mathsf{MAJ}$, and conflated linear upper bounds with nonlinear codes.
   - *Fix:* Strictly separated **(a) linear syndrome computation** $y \mapsto H_{\text{mask}} y$ (depth-1 $\mathbf{AC}^0[2] \subseteq$ depth-2 $\mathbf{TC}^0$, linear codes only) from **(b) deciding `GapMCSP` membership** (citing Golovnev et al., ICALP 2019 for $\mathbf{AC}^0[p]$ lower bounds against MCSP), removed the "minimal" and nonlinear-upper-bound claims, and explicitly stated that $\mathbf{AC}^0[p]$ ($p$ odd) and $\mathbf{AC}^0 \circ \mathsf{MAJ}$ are not excluded by Theorem A4a.
2. **P0-2 (Circular ground truth at $n \ge 20$):**
   - *Finding:* `exact_boundary_refined_ground_truth` reused `quantile_tensor_mitm_capp`'s own `sure_ones`, bins, prefix tensor, and Kleene table, making $p_{\text{lo}} \le p_{\text{exact}} \le p_{\text{hi}}$ tautological for $n \ge 20$.
   - *Fix:* Replaced `exact_boundary_refined_ground_truth` completely with `exact_bitparallel_independent_ground_truth` — an isolated word-level $2^n$ verifier using direct left-sum dot products, sorted suffix bitmasks, and $2^{n_L}$-bit Python `int` bitwise algebra + `.bit_count()` sharing **zero** code or data structures with `quantile_tensor_mitm_capp`. Cross-checked `8/8` bit-for-bit against plain Gray-code brute force across $n \in \{16, 18, 20\}$, and verified **all `42/42` weight-sweep rows** plus adversarial & scaling rows using exact integer inequalities `sure_ones <= exact_sat <= 2^n - sure_zeros`.

## P1 Findings & Exact Fixes

3. **P1-3 (4 stale rows in Table 1A vs JSON):** Regenerated Table 1A directly from the fresh JSON AND added an automated doc-vs-JSON consistency test in `test_tc0_whitebox_capp_lab.py` that parses Tables 1A, 1B, and 1C and fails on any mismatch.
4. **P1-4 (Braverman/Tal exponent misquoted):** Updated to the exact proven bound from Tal (CCC 2017): $r(S, d, \gamma) = O(\log(S/\gamma))^{3d+3}$ (improving Braverman 2010's $O(\log(S/\gamma))^{2d^2+7d+3}$), yielding $S \ge \gamma \cdot 2^{\Omega(t^{1/(3d+3)})}$, noting $O(\log^{d-1} S \cdot \log(1/\gamma))$ as the conjectured optimum.
5. **P1-5 (Conservation Triangle bottom row overclaim):** Restored the `[Conditional on Tal 2017 & DGJSV 2010]` tag, restricted the exclusion strictly to exact $\delta = 0$ $t$-wise blindness, and explicitly marked general $\delta > 0$ $\mathbf{AC}^0$ as `[Open]`.
6. **P1-6 (`WilliamsBridge` link misstated):** Clarified that Lean's `HasFastCAPP` checks `T_fast n < 2^n`, that `williams_algo_to_lb_contradiction` requires `HasSuccinctCookLevin` (which $s_1 \le O(n/\log n)$ cannot supply for general $\mathbf{TC}^0$), and reported the exact separate thresholds for $2^{n-n^{1/3}}$ (`7, 26, 92, 321`) vs $2^{0.9n}$ (`7, 25, 85, 293`).
7. **P1-7 (Novelty, dominance counting, and related work):** Added explicit literature comparison (Williams 2014/2018, Impagliazzo–Paturi–Schneider 2013, Chen–Santhanam–Srinivasan 2016, Kane–Williams 2016, Chen–Tell 2019) and noted multi-dimensional dominance counting ($O^*(2^{n/2} n^{s_1 - 1})$ exact `#SAT`) alongside `Quantile-Tensor-MITM`'s $(2B)^{s_1}$ constant-base tradeoff.
8. **P1-8 (`Exact-Histogram-MITM` strawman cap):** Raised cap to `2,000,000` and labeled `WALL_1B_EXCEEDS_2N` strictly when `ops >= 2^n` (so $n=24, W=2$ runs and reports `EXACT_SUB_2N` at `0.645x`, while $W \ge 4$ genuinely exceeds $2^{24}$).
9. **P1-9 (Bit complexity vs Word-RAM):** Separated Word-RAM op count (independent of $W$) from bit complexity ($O(\log(nW))$ multiplier, polynomial in $\log W$), removing the invalid "even $W = 2^{2^n}$" claim.
10. **P1-10 (Smoothing overclaim):** Labeled `est_smooth_passthrough` honestly as an uncertified heuristic inside $[p_{\text{lo}}, p_{\text{hi}}]$, noting midpoint beats it on most symmetric depth-2 circuits while smoothing helps asymmetric depth-3 (up to `35.9x` at $n=24, d=3, W=2^{12}$), and led headlines with certified + midpoint errors.
11. **P1-11 (`Noisy-Repetition` $R$ formula mismatch & normal approx):** Updated to the exact Hoeffding formula $R = 8121$ (8-bit union bound `0.049977 <= 0.05`) and replaced every normal approximation with exact log-gamma binomial PMF summation (`uses_normal_approximations = False`).
12. **P1-12 (`Perm_RM` row errors):** Distinguished GV linear codes ($t = \Omega(N)$ for $N \ge 1024$) from finite `Perm_RM(2,5)` ($d^\perp = 8$), and restored `[Open]` for magnification survival per `PNP2` Theorem A3.
13. **P1-13 (Bit recovery vs deciding `GapMCSP` + `Tribes` scope):** Explicitly restricted parity-free / $\mathbf{AC}^0$ claims to the **bit-recovery** step (external lookup for `GapMCSP`), cited Golovnev et al. (ICALP 2019), and framed `Tribes` as a concrete witness illustrating the cited Russo–Margulis bound.
14. **P1-14 (`Planted-Tribe` 1-bit completeness vs full-TT recovery):** Separated `per_1bit_completeness = 1.0` from `yes_exact_full_tt_recovery_rate`, using `r = 10` (analytic union bound `3.13e-05`, `70/70 = 1.0` exact full-TT recovery).
15. **P1-15 (`Theorem A4c` DNF scope & $w \le t$ witness):** Scoped Theorem A4c(1) explicitly to union-bound-separated width-$\le w$ DNFs ($w \le t$) and added a verified `Planted-Tribe` instance at $t = 16 > w = 10$ (`m = 320`) directly inside the theorem's hypotheses.
16. **P1-16 (Conditional padding collapse):** Relabeled as a Conditional Scaling Observation holding strictly when $\alpha + \beta > \varepsilon_{\text{mag}}$ (adding a non-collapsing control row $\alpha=0.02, \beta=0.01 \implies 1.0194 > 1$).
17. **P1-17 (SPN negative control mislabeling):** Renamed to `has_small_s1_ltf_cut = False`, accurately describing 3-round SPN+carry as a $\mathbf{TC}^0$ circuit with high effective bottom width $s_1 \gg n/\log n$.
18. **P1-18 (Op undercounting on query side):** Recounted every inner op (offset-tree `3 * sum 3^k`, prefix lookups, 3-op axis differencing, Kleene accumulation, multilinear DP, dict/hash lookups, and `2 m log m` sort ops). Crossover moved honestly from $n=18$ to **$n=20$** (`1.035x -> 2.088x -> 4.385x` at $n=20, 22, 24$).
19. **P1-19 (Premature board row):** Updated `_process/board/rows/TC0-1.md` only after all fixes, re-runs, and tests passed, with accurate conditional tags and real commit/salvage hashes.

## P2 Polish Fixes Applied

- Unified $2\lceil s_1/(2\varepsilon)\rceil \approx s_1/\varepsilon$ notation across theorem, text, and ledger.
- Fixed parity-from-thresholds formula to $\bigoplus_{i=1}^w y_i = \sum_{k=1}^w (-1)^{k+1} \mathbf{1}[\sum y_i \ge k]$ and verified it programmatically for $w \in \{1, 4, 8, 16\}$.
- Replaced `<= 0.4^r` with the universal bound `<= 0.5^r` for all $m \ge 1$ ($\le 0.40^r$ for $m \ge 16$).
- Fixed stale docstrings (`448`, `0.998047`), computed `adversarial_5local_bayes_acc` and `exact_dual_distance_d_perp` dynamically, removed all dead code (`R_maj`, unused `step`, no-op `top_w` expression), labeled projected $s_1=6$ ops explicitly, tightened test checks to exact integer inequalities + live calls + doc-vs-JSON verification, and adopted calm scientific phrasing per `AGENTS.md`.
