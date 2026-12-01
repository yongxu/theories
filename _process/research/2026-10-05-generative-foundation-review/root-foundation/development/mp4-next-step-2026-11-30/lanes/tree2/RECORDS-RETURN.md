I've drafted both files for lane `tree2` from the module as it now stands. I wrote no crosswalk edits, because I found no crosswalk line that this lane makes wrong.

**Record id:** `tree-reach-below-the-threshold-falls-at-the-mean-rate-up-to-constants`
- Status "open", kind theorem, family F01, the same standard boundaries as the tree record.
- Three laws:
  - the bound that keeps the remainder (`coefficients_add`, `weighted_step`, `lower_with_remainder`);
  - the plain lower bound and the two-sided theorem (`first_moment_lower`, `subcritical_rate`);
  - the two depth 0–2 witnesses.
- It says "exact up to constants" and states no limit of the share divided by its rate. `does_not_show` says outright that this limit is not stated.
- Every field is within its limit: statement 280 of 300 characters, validation scope 550 of 600.
- The reference is to the landing path, with sha256 `61615fb987491e1ce8f5159d142fb1e1c385d969ac8685c8c2e0f4ccb4dfc842` for the file as it now stands.
- The one dependency is `tree-reach-keeps-a-floor-exactly-where-kept-outweighs-dropped`, one of row MP2's seven ids.

**Where the paragraph goes:** in `theories/becoming/chapters/05-COLLECTIVES.md`, section 5 (`#giving-waits`). It goes after row MP2's tree paragraph and its Reading, and before `<a id="r-a-pair-tolerates-only-within-a-window"></a>` (between lines 156 and 158 on the worktree). There are no line edits to neighbouring paragraphs. Row MP2's sentences "counting kept lines bounds it by (2p/(p+q))^n" and "The share's limit as a real number is not stated" both stay true.

**Things I was unsure of:**
1. **The build is of older bytes.** `build.json` (17:12) was made before the docstring rewording (the file changed at 17:26), so the bytes the record hashes have not been built. `validation_scope` says this. The batch's core run will cover it, or the lane can run one more scratch build first. I compared only the theorem signatures and the changed area with what I read before, not the whole file.
2. **Dependencies.** The proofs also call the shared arithmetic helpers in `Becoming.Prelude` (`mul_turn`, `mul_assoc_nat`, `add_mul_split`, `Naturals.mul_right_comm`). Like row MP2's tree record, I did not list records for them.
3. **Correspondence.** The classical locators are from memory and marked unverified: Kolmogorov 1938; Heathcote, Seneta and Vere-Jones 1967; Harris 1963. The comparison with the second-moment method is my own hand calculation, marked "by hand, not checked". It gives a lower constant of (q−p)/q, below the one proved here when p > 0. I got this wrong in a first pass and corrected it in the file.
4. **Next step.** The record's next step says the share divided by `(2p/(p+q))^n` never rises. That is true classically, and an exact computation agreed for 1 ≤ p < q ≤ 8 to depth 7. It is not in the Lean, and the record states it only as the next step.
5. **A crosswalk line that may be stale, from row MP2 rather than this lane.** `cx-dpc-transcritical` still says "no chance of extinction is stated" in its `source_adds`. Once row MP2's tree record lands, which states the survival floor, that may be incomplete. This lane did not cause it, so I left it alone.

Files are in tmp/mp-round3-2026-11-30/lanes/tree2/:
- record-draft.json
- HOME-draft.txt
- reader/ratio.py
