# Row DT round 2: final read

Read only; receipts show `unclean: []` and `with_axioms: {}`.

## Part A

**N: fixed.**
- `counted_block`/`loss_eq_countedError` join the encodings by proof term.
- `weighted_error` applies `shifted_spread` (so `Typicality.spread`) at full run length.
- `window_error_le_ramp` applies `weighted_error_le_ramp`; `sharp_window_bound` and `minimax_window_iff` call it.
- `ramp_le_iff`/`ramp_lt_iff` lift the width results to `error`.
- `equal_sign_mean` uses `total_weight`.
- Open: the localized worst case re-proves `tracks_all_courses_iff` inline.

**S: fixed.**
- `widening_neither`, and in the fit `eventually_neither`, are cases of `neither_of_tail` by proof term.
- `rising_above_full`, `keeping_widening_neither` and the `tailOrder_decides` call are as told.
- `widening_comparison_record` uses `dense_of_tail`, not `neither_of_tail`.

**K.**
- `split_iff_read_or_step_on_orbit` proves both directions: forward from `settled`/`visible`, reverse from `joined`/`retains`. It earns "exactly when, somewhere on their joint new orbit", not "exactly where".
- `sameFuture_iff_read_and_carry_on_orbit` uses `sameFuture_coarsest.2.2` in its reverse, but the split law calls only its `.mp` (`.2.1`).
- `locating_splits_iff_markov` is an equivalence with binary `Markov`.
- `keepsWidening_iff_admissions_arise_outside` joins round 1 by recognition.

## Part B: THE-DEEPER-THREE.md

1. **l.49, misattributed join.** "The reverse direction uses the coarseness…(`sameFuture_iff_read_and_carry_on_orbit`)." → "Its reverse uses only that the new step keeps new kinds (`sameFuture_coarsest.2.1`). Coarseness itself is the reverse half of `sameFuture_iff_read_and_carry_on_orbit`: where no orbit pair still of one earlier kind breaks, the two stay one kind."
2. **l.16.** → "Where later kinds refine earlier ones, classmates split exactly when, somewhere on their joint new orbit, a pair still of one earlier kind is read apart or stepped into different earlier kinds. Locating that pair uniformly from a refuted agreement is equivalent to Markov's principle."
3. **l.15.** "Keeps opening" names the stock's weaker `KeepsOpening`. → "A strict order on all level paths puts every course that keeps widening above every one that does not; within each status it agrees with eventual widening (lexicographic). On a family, such an order keeps every eventual widening exactly when no stopper eventually widens a keeper. Where both kinds exist, no finite record decides keeping widening."
4. **l.46.**
   - "no order avoids it:" → "on a family holding such a pair no keeper-first order avoids it:".
   - "turns the stock's saturation reading (`not_monotone`)" → "turns the reading told beside `not_monotone`".
5. **l.47.**
   - "so is the comparison" → "so is any comparison strictly ranking keepers above stoppers (through `dense_of_tail`)".
   - "unchanged by tails" → "preserved when sequences agree from some step on".
   - "case by proof" → "case by proof term, in the fit".
6. **l.50**, a law from one witness. → "**A step-break nothing reads makes no kind.** Under a constant reading a swap parts earlier classmates, yet all new futures agree; refinement fails there, so the converse needs it."
7. **l.51.**
   - "costs omniscience" → "costs Markov's principle".
   - Add "with earlier membership settled and readings decidably comparable along the orbit".
   - "can be known before where" → "is proved on that witness, while locating it decides x = y".
8. **l.52.**
   - Prefix "On numbered configurations with decidable future equivalence,".
   - "exactly where kinds keep splitting at every stage" → "exactly when, after every stage, some earlier kind later splits".
9. **l.14.**
   - "Error is exactly…" → "On a steady ramp, mean squared error is exactly (d·weighted mean age)² + v·Σbᵢ²/(Σbᵢ)², the worst case over courses moving at most d per step."
   - "2e²·m), while an equal window helps only when" → "2v·m), while some equal window helps exactly when".
10. **l.71.**
    - "the mean of w readings" → "on a stretch rising by d per step, the mean of its w readings".
    - Add "(unit-weight case of `weighted_error_le_ramp`)".
    - Give the bracket T_{w−1} ≤ 4v ≤ T_w, T_w = d²(2w−1)w(w+1).
11. **l.73.** "Keeping everything exceeds every bound" → "on a ramp, the whole history's error exceeds B² once the rise exceeds 2B".

Verdict: the Lean stands as the revised reports tell it. The page stands narrower: items 1–8 fix wider words and one misattributed join, and items 9–11 add missing premises.
