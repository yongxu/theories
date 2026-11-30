I've applied all of the second reader's FW8 findings to `KeptAllAlong`, and taken the unit-tie join and one small learner-history theorem as well. The module builds clean in 2 Lean runs of the 25 allowed: `"unclean": []`, `"with_axioms": {}`, 63 theorems, 70 declarations. I wrote only `/Users/ren/theories/tmp/frontier-wave1-1201/FW8/Becoming/KeptAllAlong.lean`.

## Findings

**1 (must fix): fixed in Lean.**
- **Definition:** `learnerKeptShare` now reads `keptAlong h (learnerCourse hist).reverse`. Its docstring says why: a learner history lists its first cohort first (`Weights.along`), and the reversed list is in the module's order, latest step first.
- **Reversal lemma:** `total_reverse (p q) : ∀ G F, total (courses G) (fun w => weight p q w * F w.reverse) = total (courses G) (fun w => weight p q w * F w)`.
  - It is proved by induction on G from `total_extend`, `total_courses_first` and `weight_snoc_true/false`.
  - It needs no lemma about the weight of a reversed course, because both sides reduce to the same recursion.
  - I didn't use core `List.reverse_cons`, whose proof uses `simp` and might carry `propext`. I proved small Bool versions instead.
- **Kept theorems:** `learner_kept_mass`, `learner_kept_floor` and `kept_by_cohort_size` are unchanged in statement and still proved. `learner_kept_mass` now goes through `learner_course_total` and then `total_reverse`.
- **Orientation example:** added. In time, rise then fall is the list `[false, true]`; it keeps with no margin once reversed and does not without the reversal (`by decide`). `learnerKeptShare 1 2 1 3 0 = ⟨5, 27⟩` still holds by `rfl`.

**2 (report §3): nothing to change in the module.** The header now carries the reader's corrected sentence. The report itself still needs correcting; see the last section.

**3 (`lost_by_endpoint` docstring): fixed in prose.** It now says the result "already follows from the endpoint law … through `kept_le_ended`: a corollary obtained by an inequality, not an instance". The header says the endpoint law is not a case of keeping, and that K2 neither implies it nor is implied by it.

**4 and 5 (board row and C1 wording): not in the module.** They need correcting in the record. The module header now says "certain loss at and below the weight cutoff `u = d`" and, for cohorts below the first rising size, "where `u ≤ d` … the kept share tends to zero".

**6 (K2 docstring): fixed in prose.** It now says the endpoint share at the tie is exactly one half "at every odd horizon" (`tied_across_generations`, `tie_contrast`). It also says both premises are used, and that the theorem fails without `0 < d` (`no_weight_wall`).

## Additions

- **Unit-tie join, taken:**
  - **`kept_iff_not_falls`:** `keptAlong h w = !(ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not))`, for every list.
  - **`kept_unit_floor`:** `(h+1)(h+1)·2^G ≤ (h+1)(h+1)·keepMass 1 1 h G + G·2^G`, so the kept share is at least `1 − G/(h+1)²`. It comes from the landed `fallsWithin_bound`.
- **`learner_keeping_never_certain`:** the reader's note on 天命靡常, which was cheap. If `0 < b` and `h+1 ≤ G`, the kept part is below the whole on learner histories at every nonempty cohort size.
- **Helpers:** `append_assoc_bool`, `reverseAux_append`, `reverse_cons_bool`, `ones_map_not`, `zeros_map_not`, `weight_unit`, `total_map_not`.
- **Renames:** none.

## Build

```
"unclean": [],
"audits": { "Becoming.KeptAllAlong": { "theorems": 63, "declarations": 70, "with_axioms": {} } }
```

- **Run 1:** two `rw [decide_eq_…]` patterns didn't match until their types were stated, and I had the wrong name for `mass`.
- **Run 2:** clean, with no warnings shown.

## Sentences in REPORT.md or the board row that are now wrong

- **REPORT opening and §5:** "52 theorems and 59 declarations" should be 63 and 70. The build counts in §5 should be updated the same way.
- **REPORT §1, K3 (`learnerKeptShare` and `learner_kept_mass`):**
  - The share now reads keeping on the reversed learner course, which is the order in time.
  - `learner_kept_mass` is proved by `learner_course_total` and then `total_reverse`, not by `learner_course_total` alone.
- **REPORT §3:** "Through these, the endpoint law becomes a case of keeping. K2 is strictly stronger…" should be replaced by the reader's corrected sentence. In short: `lost_by_endpoint` follows from the endpoint law through `kept_le_ended`, K2 is stronger than that corollary, and K2 neither implies nor is implied by the endpoint law.
- **REPORT §1 and §3 lists:** they should add `kept_iff_not_falls`, `kept_unit_floor`, `learner_keeping_never_certain` and `total_reverse`. The landed `ConditionalWeights.fallsWithin` and `fallsWithin_bound` should be listed among the laws used.
- **C1's search claim:** "No first-passage or keep-all-along law for a ±1 walk was found" is wrong. `ConditionalWeights.fallsWithin` is that law, and it is now joined.
- **Board row and C1, findings 4–6:**
  - "a positive chance to last exactly above the first rising size" should read "a kept share bounded below at every horizon exactly at and above the first rising size, tending to zero below it, the tie included".
  - "certain at and below the cutoff" and "certain loss … at and below the first rising size" should read "certain (kept share tending to zero) where `u ≤ d`, that is below the first rising size; not from it on".
  - The K2 clause needs the premise `0 < d`, and its "one half at the tie" needs "at odd horizons".
  - C1's 自求多福 line, "a positive kept share exists only where renewal outweighs loss", should read "a kept share bounded below at every horizon exists only where `u > d`".
- **Board row K3, "on learner histories the same share":** this is now true of keeping read in time, and no longer only by symmetry.
- **Scratch shares:** the C1 figures (0.667, 0.203, 0.20/0.58/0.75) are still unproved and should not go into the row.