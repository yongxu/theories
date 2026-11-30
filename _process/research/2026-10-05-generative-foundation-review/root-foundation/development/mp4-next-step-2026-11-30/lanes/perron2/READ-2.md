All three findings are handled, and the revised file is **ready after two small fixes**, both to wording rather than Lean. I read the revised file, the updated REPORT.md, `build.log`, and the stock `identity_wall` and `mulVec_mono'` the new proofs call. I ran no Lean.

**The three findings**

1. **Walls: handled.** Each wall meets every premise of its theorem except the positive power, and the failure of the conclusion is stated in Lean.
   - **`swap_settling_wall`:**
     - The swap is nonnegative, `v = 1` is positive, and `swap2 *ᵥ v = 1 • v` with `swap2ᵀ *ᵥ v = 1 • v` gives `w = v` at `ρ = 1`. The ratios of `x = (1, −1)` lie in `[−1, 1]`.
     - The dropped premise is `∀ k, ¬ ∀ i j, 0 < (swap2 ^ k) i j`, so it fails for every `k > 0` too.
     - What fails: the first ratio is `(−1)^t`, proved from `swap2 *ᵥ x = −x`. Then `¬ ∃ c, Tendsto ratio atTop (𝓝 c)`, by an even/odd argument I checked.
     - This is stronger than failing to converge to `(w·x)/(w·v) = 0`: there is no limit at all. It is a genuine failure of `primitive_settles`' conclusion, and the header describes it correctly.
   - **`identity_generalized_wall`:**
     - `v > 0` and `Mv = 1•v` hold, and the dropped premise holds at every `k`: entry `(0, 1)` of every power is zero, by the stock `identity_wall`.
     - What fails: `(A − 1•1)^1 *ᵥ (1, 0) = 0`, while `(1, 0)` is not a complex multiple of `v`. That breaks `primitive_generalized` at `m = 1`.
     - The shift is written `(1 : ℂ) • 1`, not `((1 : ℝ) : ℂ) • 1`. These are equal by `ofReal_one`, so it is fine.
   - **`triangular_left_eigen_wall`:**
     - The matrix is nonnegative and `M *ᵥ 1 = 2 • 1`. Entry `(0, 1)` of every power is zero, which gives `¬ hpos` for every `k`.
     - What fails: every `w` with `Mᵀw = 2w` has `w 1 = 0`, so no positive `w` exists. That is exactly the negation of `primitive_left_eigen`'s conclusion at `ρ = 2`.

2. **`0 < ρ` dropped: handled.**
   - **`primitive_settles`:** `hρ0` is now derived inside the proof (line 86), through `rate_eq_of_eigen` and `primitive_rate_is_root`. The other premises are unchanged and visible, and the docstring matches ("at the same `ρ`", with no sign claimed).
   - **`exists_primitive_settling`:**
     - Premises: only `hM`, `0 < k` and `hpos`.
     - Conclusion: `ρ > 0`, positive `v` and `w` with both eigen equations, and then exactly `primitive_settles`' conclusion.
     - Proof: by proof term from `primitive_rate_is_root`, `primitive_left_eigen` and `primitive_settles`.
     - The docstring says "positive root" without naming it as the rate. Here `ρ` is in fact the rate, but nothing is claimed beyond the Lean.

3. **`range_preserved`: handled.** It states `lo ≤ (P f) i ∧ (P f) i ≤ hi` for a nonnegative matrix with rows summing to one, and it is true. The proof uses the constant profile `a`, which `P` fixes, together with the stock `Perron.mulVec_mono'`.

**New findings**

- **Header lines 18–19** (docstring-overclaims, low). "The two-kind swap is a wall only for settling among the three conclusions here." The left-eigenvector half of this is proved: the wall shows `swap2ᵀ *ᵥ v = 1 • v`. That the swap's generalized eigenspace at 1 is the single line through the ones is not proved anywhere. **Fix:** mark the "only" as a reading, or drop it.
- **REPORT.md, theorem table** (other, low). The `primitive_settles` row has a copy of the `range_preserved` row spliced into it. The rest of its proof-call cell falls onto a broken line that starts with `` `spread_nonincreasing` ``, so the table does not render. **Fix:** rejoin the row.
- **`identity_generalized_wall`** (already-in-stock, low; no fix needed). The stock `identity_wall` already proves the real form: the real eigenvector `(1, 0)` off the line, and also non-settling. The new content is the complex lift at index one, which is what `primitive_generalized` needs. It is not a re-packing.

`build.log` shows nine theorems, each with exactly `propext`, `Classical.choice` and `Quot.sound`, and no `private`.

**Verdict: ready after the two low fixes listed.** Neither needs a Lean change.

I did not read the stock `identity_wall`'s proof, and I did not recompute the SHA-256.
