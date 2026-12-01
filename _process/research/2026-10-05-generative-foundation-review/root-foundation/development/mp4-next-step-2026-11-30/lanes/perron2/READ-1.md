I found no false or unproved statements. Every theorem is true as stated, and the four frozen targets are met or pushed further. The one real gap is target 5: the cited wall drops the positive-power premise of `primitive_settles`, but the file never says that, and the wall shows nothing for `primitive_generalized`.

**Findings**

1. **Module header lines 17–18 and report target 5** (stops-short / docstring-overclaims, medium). The header says only that `swap_wall`'s matrix is nonnegative, fixes the ones, has rate one and a second eigenvalue −1, and "every power has a zero entry". It does not name the premise dropped (`hpos` of `primitive_settles`). It does not say which conclusion then fails. The stock `swap_wall` states dominance failing; it does not state non-settling. Non-settling follows by a short recognition: `x = (1, −1)` gives ratios `(−1)^t` that never converge. That step is not in Lean and is not marked as a reading.
   - The swap is **not** a wall for `primitive_generalized`. The swap's generalized eigenspace at 1 is the single line through `(1, 1)`, so the conclusion holds there.
   - It is not a wall for `primitive_left_eigen` either: the swap has the positive left eigenvector `(1, 1)`.
   - **Fix:** write in the header that the swap drops `hpos` (every other premise holds: nonnegative, `v = 1`, `ρ = 1`, `k > 0` is free) and that the settling conclusion fails at `x = (1, −1)`, as a reading or as a short theorem. Say the swap is no wall for targets 1 and 4. Optional walls:
     - target 4: the 2×2 identity, whose every vector is an eigenvector at 1;
     - target 1: `!![2,0;1,1]`, which has `v = (1,1)` at 2, while `Mᵀ w = 2w` forces `w₂ = 0`.

2. **`primitive_settles`: `hρ0 : 0 < ρ` can be dropped** (stops-short, low). It follows from `hM`, `hk`, `hpos`, `hv`, `hρ`: `ρ = rate (step M)` by `rate_eq_of_eigen`, and that rate is positive by `primitive_rate_is_root`. The stock's `positive_simple` derives `ρ > 0` the same way.
   - **End form:** drop `hρ0`, and optionally add a closing form like the stock's `positive_settles` that obtains `ρ`, `v`, `w` existentially through `primitive_rate_is_root` and `primitive_left_eigen`.
   - The report's claim that `primitive_generalized` needs no `ρ > 0` is right. The same holds here; it just isn't used.

3. **`spread_nonincreasing`** (trivial-or-repacking, low; accepted). It is exactly `spread_step` at `δ = 0`, closed by one `simpa`. The brief froze it as that case, so this is fine.
   - A natural end would be range preservation: `lo ≤ (P f) i ≤ hi`. The stock proves this only as internal `have`s (`avg_ge` / `avg_le`) inside `stoch_settles`.
   - Not blocking.

**Checked and sound as stated**

- **`primitive_left_eigen`:** a true carry-over, not a repacking. The stock `exists_left_eigen` needs positive `M`, and applying it to `M ^ k` would give only `(M^k)ᵀ w = ρ^k w`. The proof takes `primitive_rate_is_root` on `Mᵀ` (positivity through `transpose_pow`), then `rate_transpose` and `rate_eq_of_eigen`. Target 1 is met as frozen.
- **`primitive_settles`:** every premise is visible: `hM`, `0 < k`, `hpos`, `v > 0`, `w > 0`, `ρ > 0`, `Mv = ρv`, `Mᵀw = ρw`.
  - `δ` is pinned exactly: positive, at most every entry of `divided (M ^ k) v (ρ ^ k)`, and attained at some `(a, b)`. So it is the least entry, as the target asks.
  - `t / k` is natural-number division (`t k : ℕ`, real base raised to a ℕ power).
  - For `t < k`, `q = 0` and the bound is `hi − lo`. This is correct: after `r` steps both the ratio and `c` lie in `[y_a/v_a, y_b/v_b]`, whose width is at most `hi − lo` by `spread_nonincreasing` on `divided (M^r)`, which is nonnegative and stochastic.
  - The proof logic holds:
    - `y = ρ^{-r} M^r x`;
    - `settling` on `M^k` applied to `y`;
    - the limit `c` is identified by `limit_is_left_ratio` at `(M^k)ᵀ w = ρ^k w`;
    - `kept : w·y = w·x`;
    - `advance` uses `k*q + r = t`.
  - The limit `(w ⬝ᵥ x)/(w ⬝ᵥ v)` is the one claimed. Convergence uses `t / k → ∞` (`map_div_atTop_eq_nat`, which needs `k > 0`).
  - Every call listed in the report is in the proof text. Target 3 is met as frozen, and target 2 is used for the remainder steps as frozen.
- **`primitive_generalized`:** true without any sign on `M`, without `ρ > 0`, and even without `k > 0` (at `k = 0` it holds trivially). The stock `positive_simple` applies to `M ^ k` with `M^k v = ρ^k v`.
  - Hypotheses: `Nonempty ι` comes from the section variable, so the report's "finite nonempty" is accurate.
  - Factorization: `S (A − B) = A^k − B^k`, through `Commute.geom_sum₂_mul`, then `Commute S (A − B)` and `mul_pow`.
  - Conclusion: `(A^k − B^k)^m u = S^m (A − B)^m u = 0`. The same index `m` carries over, as the header says.
  - Target 4 is pushed further, and the report says so accurately.
- **Hygiene:**
  - `build.log` shows exactly `propext`, `Classical.choice` and `Quot.sound` for all four theorems.
  - No `private`.
  - The imports are the two stock Perron modules plus Mathlib's `GeomSum`, which is fine for a Mathlib-side file.
- **Report:** the summary, the call lists and targets 1–4 are accurate. Target 5's account is incomplete, as in finding 1.

**Verdict: ready after the listed fixes.** Finding 1 is a header and report sentence, plus an optional short non-settling or wall theorem. Finding 2 is an optional premise drop. No Lean changes are needed for correctness.

**What I did not read**
- The stock proofs behind `root_generalized_pow`, `exists_pos_eigen_of_primitive` and the `rate` machinery. I read their statements only.
- `PROMPT.md`, `cx-run1.txt`, `deps.log`, `build.sh`, or the `overlay/` and `olean/` contents.
- I did not build anything. The report's SHA-256 was not recomputed.
