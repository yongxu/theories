I read lane `tree2` and it is **ready**. I found no high or medium problems, only three low-severity points; one is a docstring wording and two are notes for landing and the page.

**What I checked**
- **The algebra, by hand.** Write t = p+q, W = whole, S = reached and C = cut. Then f = tW + pC + qW, `whole (n+1) = (tW)²` and `reached (n+1) = f·pS`.
  - `balance` follows from `branch_split`: tW = pS + (pC + qW), so f + pS = 2tW.
  - `floor` holds because (2q+p)W = tW + qW ≤ tW + pC + qW = f.
  - In `weighted_step`, after the substitution 2dc(tW)² = dcW·t(f + pS) the claim reduces to t·pS·c·dW ≤ t·pS·c·f, which is exactly `floor`. The premise 2p + c = t is used to turn c + 2p into t.
  - In `lower_with_remainder`, the base case is (2q+p)c + p(p+q) = 2q² when c = q − p. It checks out: 2q² − pq − p² + p² + pq = 2q². The step chains `weighted_step` with the induction hypothesis, and the last line uses t^(n+1)·f·pS = D·t^(n+1)·reached(n+1), where D = 2q².
- **An exact-arithmetic script** (`tmp/mp-round3-2026-11-30/lanes/tree2/reader/check.py`, Python Fractions):
  - It rebuilt the recursion and confirmed it against `cut_succ`.
  - It checked the remainder form, the lower bound and the upper bound for every 0 ≤ p ≤ q ≤ 8 (q > 0) at depths 0 to 7. None failed, including p = 0 and p = q.
  - It checked `weighted_step` on 200,000 random cases that meet its premises. None failed.
  - The real minimum of share/mⁿ is above K/D in every case (for example 0.657 against 0.625 at (1,2), and 0.529 against 0.444 at (2,3)). So the constant holds but is not optimal, as the lane's report says.
  - Depth values: (1,2) gives (W, S) = (1,1), (9,5), (729,245); (1,3) gives (1,1), (16,7), (4096,847).
- **The look-hardest questions:**
  - The lower bound needs only c + p = q (which forces p ≤ q). The upper bound (`share_le_first_moment`) needs nothing. p < q is used only to make K = (2q+p)c positive. At p = q, K = 0 and the positivity conjunct fails, so that premise is needed exactly there.
  - At p = 0 both bounds still hold: the lower one becomes trivial for n ≥ 1, and the upper one forces reached = 0.
  - Nothing claims a limit or an optimal constant. "Exact rate" appears only in the brief and report, meaning two-sided bounds with constants, and the report lists the limit as open.

**Findings**
1. `first_moment_lower`, docstring — docstring-overclaims, low. "Its prefactor is positive when `p < q`" is not part of this theorem's statement. It is proved in `subcritical_rate`. Fix: reword to "its prefactor is positive when `p < q` (`subcritical_rate`)", or drop the sentence.
2. Report, frozen target 2 ("Exact rate proved") — other, low. Accurate as frozen: one theorem gives both bounds and K, D > 0. Any page telling it should say "exact up to constants (K/D and 1)" and not imply a limit of share/mⁿ. The module header already words it correctly.
3. Landing — other, low. `Becoming.TreeSubcritical` is not yet in `CORE` in `check_becoming.py` (expected for an overlay). It imports only `Becoming.TreeThreshold`, which is core and not in `INSTANCES` or `APPLICATIONS`, so it should be added to `CORE` when it lands.

**Sound as stated**
- `coefficients_add`, `weighted_step`, `lower_with_remainder` and `first_moment_lower` say what their names and docstrings claim, with every premise visible.
- `subcritical_rate` is the two-sided form, and its claimed calls by proof term are present: `first_moment_lower` and `share_le_first_moment`. `lower_with_remainder` uses `whole_zero`, `reached_zero`, `branch_split`, `whole_succ` and `reached_succ_eq`, as the report says.
- `Witness.bounds_one_two` uses (K, D) = (5, 8) with rates 2 and 3. `Witness.bounds_one_three` uses (14, 18) with rates 2 and 4. Both constants are right. Both tests `decide` directly on `whole` and `reached` and do not call the lane's theorems, so they are independent checks, not met by construction.
- Not a re-packing: the stock search found no other subcritical lower bound and no other user of `TreeThreshold`. The proof joins the stock recursions with a new invariant.
- The build receipt shows `unclean: []`, 7 of 7 declarations, and an empty axiom report.
- The reading in the header is marked as one, and "mean number of continuers" correctly equals 2p/(p+q).

**Verdict:** ready. Finding 1 is a one-line docstring fix that can go in at landing.

**What I did not read or check**
- I did not check whether the witness tests were really written before the build. That is not visible in the file, and I did not read `cx-run1.txt` or `PROMPT.md`.
- I read only the `TreeThreshold` declarations the lane calls and their direct helpers, not the rest of that module or `ConditionalWeights`.
- I did not open the stock arithmetic helpers (`mul_turn`, `mul_assoc_nat`, `add_mul_split`, `Naturals.mul_right_comm`); I relied on the build for their rewrites.
- I did not run Lean, as instructed.
