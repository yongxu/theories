# FW8 / `KeptAllAlong`: second reader's report

I read the module, the implementer's report, the board row and candidate C1. I also read the landed `PassingOn`, `Typicality`, `Weighted` and `ConditionalWeights` definitions that the module depends on. I ran no build or test. The source agrees with the report's count: 52 `theorem` plus 7 `def` make 59 declarations, with 2 `example`s, and no `sorry`, `axiom`, `native_decide` or `private`.

**Verdict:** K1, K2 and K4 prove what the docstrings and the report say. The walls are correct. One finding must be fixed before landing: on learner histories, the kept predicate reads time backwards. Five prose items should be fixed.

## Must fix before landing

### 1. `learnerKeptShare` (lines 559–563) selects keeping read backwards in time

The module reads a course as latest step first. The docstring of `keptAlong` (lines 49–51) says so: "A course lists its latest step first, so its prefixes in time are its suffixes". `Typicality.courses` (Typicality.lean:111) and `ConditionalWeights.courses_add` use the same convention.

Learner histories are `Becoming.courses [()] …` from `Weighted.lean`, which run the other way:
- `Weights.along s (p :: h) = mul (weight s p.1 p.2) (along weight f p.2 h)` (Weighted.lean:165–168).
- `Weights.transfer` decomposes by the first step.
- So the head of a history is its **first** step in time, and `independentWeight` is built on `along`.

`PassingOn.learnerCourse` is a plain `map`, and `matchesCourse` pairs the head of the history with the head of the course. So `learnerCourse hist` lists the first cohort first. Applied to that list, `keptAlong h` checks every final stretch of cohorts k…G: falls minus rises at most h. That means "the final level is never more than h below any earlier level". It does not mean "never more than h below the founder".

The two events differ on single histories. At h = 0 and G = 2, take the history rise-then-fall in time:
- Read forward, it is kept.
- The defined predicate checks the final stretch "fall" alone, so it is not kept.

The numbers in `learner_kept_mass`, `learner_kept_floor` and `kept_by_cohort_size` stay true. Cohorts are independent, so reversing a history keeps its weight, and the reversed event has the same mass. But the docstring "The share of learner histories whose best keeps the holding all along" describes a different event from the one defined. So do K3 in the row ("on learner histories the same share") and K3/K4 in the report.

**The fix is cheap.** Define the share with `keptAlong h (learnerCourse hist).reverse` and add a reversal lemma: `total (courses G) (fun w => weight p q w * F w.reverse) = total (courses G) (fun w => weight p q w * F w)`.
- The lemma follows by induction on G from the module's own `total_courses_first` and `extend`.
- It also needs `weight p q w.reverse = weight p q w`, which follows from `ConditionalWeights.weight_append`.
- `learner_kept_mass` then goes through as now.

If the fix is not made, the docstring must at least state the orientation and the reversal-symmetry argument. As a note: `PassingOn` already mixes the two conventions silently. That is harmless for its endpoint laws, which only count, but it matters for any "all along" statistic.

## Should fix (overstatements in prose)

### 2. Report §3: "Through these, the endpoint law becomes a case of keeping. K2 is strictly stronger"

The direction is reversed:
- `kept_le_ended` gives keepMass at h = 0 ≤ endMass. So `lost_by_endpoint`, the slice of K2 at h = 0 with u < d at odd horizons, follows from `lost_generation_courses`.
- The endpoint law is not made a case of keeping.
- K2 does not imply the endpoint law. At the tie, K2 holds while the endpoint share is exactly ½ (`tie_contrast`).

**Corrected:** "Through `kept_le_ended`, the slice of K2 with no margin, strictly below the tie and at odd horizons, follows from the endpoint law (`lost_by_endpoint`). K2 is stronger than that corollary: it covers the tie, every margin and every horizon. It neither implies nor is implied by the endpoint law, which is about a different event."

### 3. Docstring of `lost_by_endpoint` (lines 645–647): "is already a case of the endpoint law"

**Corrected:** "already follows from the endpoint law … through `kept_le_ended`". It is a corollary obtained by an inequality, not an instance.

### 4. Row FW8: "a positive chance to last exactly above the first rising size"

The implementer's correction to "at and above" is right: `kept_by_cohort_size` includes N = k. "Positive" is also too weak. Whenever u > 0 the all-rise course keeps a positive share at every horizon, even below the cutoff. What holds exactly from k on is a share bounded below uniformly in G (`kept_bounded_iff`).

**Corrected:** "…has a kept share bounded below at every horizon exactly at and above the first rising size, and a kept share tending to zero below it, the tie included."

The same applies to C1's 自求多福 line, "a positive kept share exists only where renewal outweighs loss". It should read "a kept share bounded below at every horizon exists only where u > d".

### 5. Row's "一代不如一代 situated (certain at and below the cutoff, not above)", and C1's "certain loss … holds at and below the first rising size"

C1's wording is false at N = k: there b^N < riseWeight, so the share is bounded below (`kept_by_cohort_size`, first conjunct). The row's "cutoff" is ambiguous between the weight cutoff u = d and the size k.

**Corrected:** "certain (kept share tending to zero) where u ≤ d, that is below the first rising size; not from it on." The implementer's §6 did not catch this one.

### 6. Row's K2 clause omits a premise and a qualifier

- "tending to zero where u ≤ d" needs `0 < d` (b > 0 for cohorts).
- "at the tie the endpoint laws give exactly one half" holds at odd horizons (`tied_across_generations`).

The docstring of K2 (lines 533–534), "At the tie the endpoint share stays one half", should also say "at every odd horizon"; the module header already does.

## Checked and correct

- **`keptAlong`** (line 52): it checks every nonempty prefix in time under the latest-first reading. The convention is `weight d u`, with true a fall weighed d, consistent with `endMass`.
- **`keepMass_eq`** (line 185): keepMass h G = keepFrom (h+1) G, by `total_courses_first` and the three snoc lemmas.
- **`kept_floor` (276), `kept_share_floor` (283), `kept_floor_above` (299):**
  - The statements match the docstrings.
  - `kept_floor` has no premise and is trivially true where d ≥ u, which the docstring says.
  - `kept_floor_above` gives only the floor 1/u^(h+1). The docstrings claim no more, and the sharp floor 1 − (d/u)^(h+1) is `kept_share_floor`.
- **`keeping_never_certain`** (339): the premise h+1 ≤ G is tight, since every course of length G ≤ h is kept.
- **K2, `lost_at_or_below_cutoff`** (535): the quantifiers are right (∀ h M, ∃ G₀, ∀ G ≥ G₀), and the premises `u ≤ d` and `0 < d` are neither vacuous nor circular. The chain is sound:
  - `reach_bound` is optional stopping with ceiling C under u ≤ d.
  - `stay_decay` uses `block` with blocks of c straight falls in the strip [1, c].
  - `keep_split` splits a kept course into staying in the strip or reaching the ceiling first.
  - The ceiling c = 2M(h+1) uses `powers_outgrow`.
  - `keepFrom_later` carries the bound to all later horizons.
  - Edge case M = 0: c = 0 and r = 0, so the claim reduces to 0 < (u+d)^G.
- **`kept_bounded_iff`** (545): both directions hold, with `0 < d` used only for the forward direction.
- **`kept_by_cohort_size`** (607): the k ≤ N side uses `first_rising_size` and `handoff_bias.2` to get `kept_floor_above`. The N < k side gets ¬(b^N < riseWeight), so u ≤ d, and applies K2 with `Nat.pow_pos loss`. The implementer is right that "and not at a tie" is redundant, and that `lost_iff_below_threshold` is not needed.
- **`tie_contrast`** (656): correct, because endMass … false counts courses ending at or above the start.
- **The small counts are consistent with the definitions:**
  - The ballot numbers 3 and 6.
  - keepMass 1 2 0 3 = 1 + 2 + 2 = 5, which matches `learnerKeptShare 1 2 1 3 0 = ⟨5, 27⟩`.
  - That agreement does not test orientation (finding 1), since the masses are equal either way.
- **Implementer's §6:** all four corrections to the reader are right.

## Walls

- **`rising_keeps_wall`** (667): it meets `0 < d` (d = 1) and every h (h = 0 is used), and fails only `u ≤ d` (2 > 1). The "one half" in its docstring is K1 at h = 0: 2·3^G ≤ 2·keep + 3^G. Correct.
- **`no_weight_wall`** (679): it meets `u ≤ d` and fails only `0 < d`.
  - **Note:** the wall is necessarily degenerate. With u ≤ d, d = 0 forces u = 0, so the whole weight is 0 and there is no share at all. The docstring says as much.
  - The wall is stated pointwise at G + 1 rather than as the negation of K2's conclusion, but it implies that negation for M = 1.

## Ring direction

The module imports only `Becoming.PassingOn`. I walked the 128 modules in its transitive import closure: none is in `INSTANCES` or `APPLICATIONS` of `check_becoming.py` (lines 140–141). Clean.

## Notes

- **A join that was missed, and C1's search claim:** `ConditionalWeights` already has a first-passage law for a weighted fair walk, `fallsWithin`, with `fallsWithin_share` and `fallsWithin_bound` (ConditionalWeights.lean:852–915). With unit weights it is the ±1 walk.
  - At p = q = 1, with the two step values swapped, `keptAlong h` is the negation of `fallsWithin 1 1 (h+1)`.
  - So at the unit tie, `fallsWithin_share` gives a finite-horizon floor: kept share ≥ 1 − G/(h+1)².
  - K2 shows the same share tends to zero, so the two would pair naturally in `tie_contrast`.
  - C1's search, "No first-passage or keep-all-along law for a ±1 walk was found in what was read", missed this landed law. It should be listed among C1's nearest records. The new content still stands: the floor for u ≠ d, decay to zero at the tie, and the dichotomy by cohort size.
- **Composition left implicit:** 天命靡常 ("witnessed at every cohort size with b > 0") needs `keeping_never_certain` composed with `learner_kept_mass`. That is immediate, but not stated for learner histories.
- **What stays open, as the report says:** the limit 1 − d/u, a decay rate at the tie, and an explicit G₀. The C1 shares quoted from scratch enumeration (0.667, 0.203, 0.20/0.58/0.75) are not proved and should not travel into the row or any records.