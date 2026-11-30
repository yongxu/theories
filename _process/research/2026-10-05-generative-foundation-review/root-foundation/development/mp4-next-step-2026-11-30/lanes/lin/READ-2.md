I read the revised file in full and checked it against all four findings. I ran no Lean and changed no file. The revised file has 27 authored theorems (29 counting the two generated equations). Its audit passed, using only `propext`, `Classical.choice` and `Quot.sound`, with no `private` and no `sorry`.

### Findings 1 to 4

1. **Walls: handled.**
   - **`observation_wall`:** this meets every premise of `annihilates_of_observable` except observability.
     - **Generation holds:** with `S = 1 ×₀ 0`, `Γ = fst`, `w = (1,1)`, the scalar identity controller started at 1 outputs 1, and the signal is 1 at every time.
     - **The annihilator transfers on the controller side:** `X − 1` kills the start, `aeval I p 1 = 0`.
     - **The conclusion fails, stated in Lean:** `aeval S p w = (0, −1) ≠ 0`. It also derives `¬ ObservableOnOrbit` from that.
   - **`unobserved_mode_wall`:** this meets generation (`F = 0`, `S = 1`, `Γ = 0`, both starts 1), the excited mode `S 1 = 1 • 1` with a nonzero `w`, and `aeval F X 1 = 0`. It drops only `seen`, stating `Γ 1 = 0`. Both conclusions fail in Lean: `¬ X.IsRoot 1` and `¬ F.HasEigenvalue 1`, on the finite-dimensional space `𝕜`.
   - **`silent_prescribed_start_fails`:** the name and docstring now say what it is.
2. **Divisibility corollary and the infinite-dimensional case: handled, with one wording note (new finding A).** `cyclic_minpoly_dvd_minpoly` is correct.
3. **The regulator equation along the orbit, and the injectivity witness: handled.**
   - **`generates_of_zero_error_tracking`:** `regulator` is now quantified over `t` on `S^t w`, and the rewrite `regulator t` matches the term after `pow_succ'`.
   - **`noninjective_input_tracking_without_generation`:** I checked each conjunct against the theorem's premises with `A = B = E = Π = C = D = G = 0`, `K = F = S = Γ = 1`, `w = 1`, and zero courses for `x` and `c`. Every premise holds except injectivity, which fails because `B = 0`. Generation fails at time 0, where the controller outputs 0 and the exosystem outputs 1. The wall is right. It restates the premises unfolded rather than as a call, which is acceptable.
4. **Docstrings: handled.** All eight now have one. The two mode theorems state "excited `S w = μ • w`", "observed `Γ w ≠ 0`", "no observability needed", and finite dimension for the eigenvalue form only. All accurate.

### The converse, `not_observable_iff_shift_witness`

- **The controller:** its state space is `ℕ → U` (output sequences). `F` is `signalShift = funLeft Nat.succ`, `K` is `proj 0`, and the start is `t ↦ Γ (S^t w)`.
- **`Generates` is proved:** `signalShift_pow_apply` gives `(shiftⁿ f) t = f (t+n)`, by induction with `omega`. `signalShift_generates_at` then gives generation with readout `Γ ∘ S^t`, through `pow_add`.
- **The forward direction is sound:** from an unobservable `u ≠ 0` in the span, `mem_cyclicSpan_iff` gives `u = p(S) w`. Applying `polynomial_output` at each index `t` shows `p(shift)` kills the sequence. The backward direction is `annihilates_of_observable`.
- **What it says:** observability fails exactly when annihilators fail to transfer for this one canonical controller. Together with the forward theorem, that does make observability exactly the premise under which annihilators transfer for every controller.

### New findings

- **A. `cyclic_minpoly_dvd` docstring: docstring-overclaims (argued, not proved), low.** These sentences are a paper argument with no Lean statement behind them: "If the excited span is infinite-dimensional, its cyclic generator admits no nonzero annihilator. A monic relation of degree d would put every iterate in the span of the first d iterates." The mathematics is right, but they should be marked as argued, not proved. Alternatively, state it in Lean (an infinite-dimensional span implies the restricted minpoly is `0`).
- **B. `not_observable_iff_shift_witness`: docstring-overclaims (understated scope), low-medium.**
  - **The scope problem:** "No dimension bound is assumed on the sequence controller" hides that the witness controller is always infinite-dimensional (`ℕ → U`). So the converse is not shown for the finite-dimensional controllers that `minpoly_annihilates_of_observable` and `hasEigenvalue_of_observed_mode` speak of. REPORT §4.3 has the same gap: "The converse is proved by exhibiting a generating controller…" with no mention of dimension.
  - **Fix:** say the witness is the infinite-dimensional sequence space, and that a finite-dimensional witness (for example the quotient by the unobservable subspace when `W` is finite-dimensional) is not given.
  - **A note on what the iff contains:** the `Generates` conjunct does not depend on `p` and always holds, so the iff's own content is close to unfolding `ObservableOnOrbit` through `mem_cyclicSpan_iff`. The docstring could state the generation fact separately and present the iff as the "transfer fails exactly when" reading.

### Verdict

**Ready after the listed fixes.** Fixes A and B are both docstring and report wording; no statement or proof needs to change.

### Not read

- The Mathlib source of `LinearMap.funLeft`, `LinearMap.prodMap` and `HasEigenvalue.exists_hasEigenvector`. I relied on the clean build for these.
- The rest of REPORT.md beyond the lines I searched for these items.
