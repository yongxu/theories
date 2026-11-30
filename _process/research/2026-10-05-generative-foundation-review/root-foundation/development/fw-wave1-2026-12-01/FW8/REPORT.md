I proved all four parts of C1 as the reader stated them, the tie included. The module compiles clean: `unclean` is empty and `with_axioms` is `{}`, with 52 theorems and 59 declarations, after 4 Lean runs of the 60 allowed.

The brief asks for `REPORT.md` in the overlay, but the harness refused that write. This message is the full report; the parent will need to copy it to `/Users/ren/theories/tmp/frontier-wave1-1201/FW8/REPORT.md`.

The module is `/Users/ren/theories/tmp/frontier-wave1-1201/FW8/Becoming/KeptAllAlong.lean`. It is a new core leaf that imports only `Becoming.PassingOn`. Nothing else was written, and no git command was run.

## Setting

Courses are the `Typicality.courses` lists, latest step first. `true` is a fall with weight `d`, and `false` is a rise with weight `u`, the same convention as `endMass`.

- **`keptAlong h w`:** on every prefix in time (every suffix of the list), the falls are at most `h` plus the rises.
- **`keepMass u d h G`:** the total weight of the `G`-step courses that keep the holding all along.
- **The reading is a premise:** "kept" meaning "the line never falls more than `h` below the founder" is assumed, not derived, and the module says so.
- **How the proofs work:** they run on `keepFrom`, the same weight built from the first step in time. `keepMass_eq` proves the two agree, using `total_courses_first`, which sums over courses by their earliest step.

## 1. Theorems proved

**K1: a floor at every horizon**
- **`kept_floor`:** `u^(h+1)·(u+d)^G ≤ u^(h+1)·keepMass u d h G + d^(h+1)·(u+d)^G`. It has no premises and holds for all `u, d, h, G`.
- **`kept_share_floor`:** the reader's form, `(u^(h+1) − d^(h+1))·(u+d)^G ≤ u^(h+1)·keepMass`, with truncated subtraction.
- **`kept_floor_above`:** if `d < u`, then `(u+d)^G ≤ u^(h+1)·keepMass` at every `G`.

**K2: certain loss at and below the cutoff, the tie included**
- **`lost_at_or_below_cutoff`:** if `u ≤ d` and `0 < d`, then for every `h` and every `M` there is a `G₀` with `M·keepMass u d h G < (u+d)^G` for all `G ≥ G₀`.
- **How it is proved:** by the stopped-level argument in counts, with no reals and no ballot theorem.
  - **`reach_bound`:** with `u ≤ d`, the weight reaching ceiling `C` satisfies `C·reachCeil ≤ l·(u+d)^G`.
  - **`block`:** a generic lemma for any level function that is zero at level 0 and grows by at most one step. A block of `k ≥ l` steps loses at least the straight-fall weight `d^k`.
  - **`stay_decay`:** inside the strip below ceiling `c+1`, the kept weight over `c·q` steps is at most `r^q`, where `r + d^c = (u+d)^c`.
  - **`keep_split`:** a kept course either stays in the strip or reaches the ceiling first.
  - **`keepFrom_later`:** the kept weight grows by at most a factor `(u+d)` per step, which carries the bound from one horizon to all later ones.
  - **Choosing the horizon:** the landed `powers_outgrow` picks it, and the ceiling is `2M(h+1)+1`.

**K3: on learner histories**
- **`learnerKeptShare`:** the kept share over learner histories.
- **`learner_kept_mass`:** for every nonempty cohort `N = n+1`, `learnerKeptShare a b N G h = ⟨keepMass (riseWeight a b N) (b^N) h G, T a b N ^ G⟩`. It is `learner_course_total` with the kept indicator as the statistic, in the same shape as `learner_endpoint_mass`.
- **`learner_kept_floor`:** K1 on learner histories.

**K4: the dichotomy**
- **`kept_bounded_iff`:** if `0 < d`, then `(∃ M, ∀ G, (u+d)^G ≤ M·keepMass u d h G) ↔ d < u`.
- **`kept_by_cohort_size`:** assume `0 < a` and `0 < b`. There is a `k` with `0 < k ≤ b+1` (the first rising size) such that:
  - at every size `N ≥ k`, the kept share is at least `1/riseWeight^(h+1)` at every horizon;
  - at every size `N < k`, the tie included, `M·part < whole` holds for every `M` from some horizon on.
- **`keeping_never_certain`:** if `0 < d` and `h+1 ≤ G`, then `keepMass u d h G < (u+d)^G`, because `h+1` straight falls end the holding.

**Joins with the endpoint laws**
- **`kept_le_ended`:** `keepMass u d 0 G ≤ endMass u d G false`. Keeping with no margin implies ending at or above the start.
- **`lost_by_endpoint`:** K2 at `h = 0`, strictly below the tie and at odd horizons, follows as a corollary of `lost_generation_courses`.
- **`tie_contrast`:** at `u = d = p > 0`, `2·endMass p p (2k+1) false = (p+p)^(2k+1)`, so the endpoint share is exactly one half. Yet the kept share tends to zero at every margin.

**Counts checked by `decide` and `rfl`**
- `keepMass 1 1 0 3 = 3`, `keepMass 1 1 0 4 = 6`, `keepMass 3 1 0 3 = 45`, `keepMass 1 2 0 3 = 5`, `keepMass 2 1 1 3 = 24`.
- `learnerKeptShare 1 2 1 3 0 = ⟨5, 27⟩`: a single heir with gain 1 and loss 2 keeps 5 of 27.

## 2. What did not go through

Nothing in C1 failed. Three things remain argued or open rather than proved:
- **The limit of the kept share:** the reader's limit `1 − d/u` at `h = 0` above the cutoff is not proved. Only the floor is.
- **A decay rate at the tie:** no rate such as order `(h+1)/√G` is proved, only that the share tends to zero.
- **The horizon in K2:** `G₀` comes from `powers_outgrow`. It is constructive, but no explicit formula is stated.

## 3. Landed laws used or extended

- **`PassingOn.learner_course_total`:** the basis of K3.
- **`handoff_total` and `riseWeight`:** used throughout the learner-history statements.
- **`first_rising_size` and `handoff_bias`:** give `kept_by_cohort_size`. `lost_iff_below_threshold` was not needed.
- **`tied_across_generations`:** used in `tie_contrast`.
- **`lost_generation_courses`, `endMass` and `endsToward`:** used in `kept_le_ended` and `lost_by_endpoint`. Through these, the endpoint law becomes a case of keeping. K2 is strictly stronger: it covers the tie, every margin and every horizon.
- **Other landed pieces:**
  - the `ConditionalWeights` share and mass lemmas;
  - the `Typicality` totals;
  - `powers_outgrow`, `ReadInTime.powers_eq_pow`, `Loops.pow_mul_nat` and `FreeEnergyCounting.pow_succ_lt_pow_succ`;
  - the `Naturals` and Prelude arithmetic.

## 4. Walls proved

- **`rising_keeps_wall`:** K2 fails without `u ≤ d`. At `u = 2, d = 1, h = 0`, K1 refutes the claim with `M = 2`.
- **`no_weight_wall`:** K2 fails without `0 < d`. At `u = d = 0` the whole is 0 from the first generation on.
- **`keeping_never_certain`:** the positive counterpart of the reader's "for b > 0 keeping is never certain".

## 5. Build

- **Last output:** `"unclean": []`, `"with_axioms": {}`, 52 theorems, 59 declarations.
- **Lean runs:** 4 of 60.
  - **Run 1:** two errors, plus unused-simp-argument warnings.
  - **Run 2:** it compiled, but carried `propext`. The source was `simp` closing the rearrangement lemmas, plus the core lemma `Nat.mul_left_comm`.
  - **Run 3:** I replaced both with explicit rearrangements and the Prelude's `mul_turn`; the build was clean.
  - **Run 4:** I added `lost_by_endpoint` and reworded docstrings; still clean.
- **For other lanes:**
  - In this Lean version, `Nat.mul_left_comm` carries `propext`; use `mul_turn` instead.
  - An AC-normalising `simp only` that closes its goal also brings in `propext`.
  - Prelude lemmas such as `le_of_add_le_add_right`, `sub_eq_zero_of_le`, `exists_add_of_le` and `le_dest` sit in the root namespace, not in `Naturals`.

## 6. Sentences the Lean shows wrong or overstated

- **Reader's K4, "a positive kept share at every horizon holds exactly when u > d":** wrong as written. Whenever `u > 0` the kept weight is positive at every horizon, even below the cutoff, because the all-rise course is always kept. What holds exactly when `d < u` is a share bounded below uniformly in `G` (`kept_bounded_iff`).
- **Reader's K4, "N at or above the first rising size and not at a tie":** the clause "and not at a tie" is redundant. `k ≤ N` is already equivalent to `b^N < riseWeight a b N`, so the tie always lies below `k`.
- **Row FW8, "a positive chance to last exactly above the first rising size":** it should read "at and above". The kept share is bounded below exactly when `N ≥ k`, so `N = k` is included.
- **Reader's limits "tending to 1 − d/u" and the numerical shares:** not proved. Only the floor `1 − (d/u)^(h+1)` is proved.
- **Reader's K2 sketch:** confirmed as written. The tie, expected to be the hardest case, needed no separate argument: the same stopped-level bound at `u ≤ d` covers both the strict case and the tie.