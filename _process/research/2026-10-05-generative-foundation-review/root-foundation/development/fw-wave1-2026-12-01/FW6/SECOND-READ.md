**Second reader's report: row FW6, `Becoming.BalancedRuin`**

The Lean says what it means. I found no statement that proves something other than its docstring claims, and none is vacuous. One false sentence in the prose needs fixing before landing: "balance is needed for ruin". The rest is prose that goes a little past the Lean, which I would also fix.

**What I read:** `tmp/frontier-wave1-1201/FW6/Becoming/BalancedRuin.lean` (683 lines), the implementer's report in `tmp/frontier-wave1-1201/FW6/REPORT.md`, `_process/board/rows/FW6.md`, and Candidate 1 in `tmp/frontier-2026-12-01/w-ruin-and-time.md`. Against those I read the landed `ConditionalWeights.lean` (`fallsWithin`, `fallsWithin_append`, `courses_add`, `fallsWithin_bound`, lines 95–125), `Typicality.lean` (`courses`, `weight`, `ahead`, `behind`), the `exit-from-a-margin` record, and `check_becoming.py`. I ran no builds.

## 1. Main theorems against their docstrings

Some definitions first, because each theorem depends on them:
- **`fallsWithin 1 1 m w`** checks, at every earlier part of the course including the empty one, whether `ones + m ≤ zeros`. So `never m` means "the level never falls to 0, start included". This is what the docstrings say.
- **`courses_succ_first`** (`courses_add 1 n`) puts the earliest step at the end of the list, `v ++ [b]`. This matches how a course lists its latest step first.

The theorems:
- **`reflection` (l. 249).** For every `n` and `m`, the count of `never m` equals the count of `band m m`. `band m m` is `−m < ones − zeros ≤ m`, which is the classical `P(min > −m) = P(−m < Sₙ ≤ m)`.
  - The quantifier is right, with no premise. The `m = 0` case is as claimed.
  - The candidate's table agrees: at `m = 1`, `n = 16` the band count is `C(16,8) = 12870`.
- **`mean_kept` (l. 371).** For every `n` and `m`, `total standing = m·2ⁿ`.
  - On a course that never reaches the need, the level stays above 0 at every step, so `m + ahead − behind` loses nothing to natural-number subtraction.
  - On a course that does reach it, the stopped level is 0, which unit steps hit exactly.
  - Calling it the counting form of optional stopping is a fair reading.
- **`exit_band` (l. 435).** `n · #inside m k ≤ m·k·2ⁿ`.
  - `never k (flip w)` correctly means "never reaches `m + k`".
  - The induction is sound: `(a+2)c + a(c+2) + 2 = 2(a+1)(c+1)`, with `#inside ≤ 2ⁿ⁺¹` carrying the `+1` in `n + 1`.
  - "Share at most m·k/n" is right.
- **`ruin_in_time` (l. 526) and `ruin_eventually` (l. 561).** I checked the arithmetic.
  - `2r·#inside < 2ⁿ` uses `n > (2rm)² ≥ 0`.
  - `(1+2r)·topFirst ≤ 2ⁿ` comes from `top_bound`.
  - `never_le` joins the two, giving `2r·#never < 2ⁿ⁺¹`.
  - The premise can be met, and at `r = 0` the theorem is trivially true.
  - The `∃ N, ∀ n ≥ N` form is right.
- **`topFirst` (l. 459).** It is a recursion that is never identified with an event. The bound stays valid: `never_le` and `top_bound` are proved about this same function, so `ruin_in_time` is sound whatever `topFirst` counts.
- **`band_thins` (l. 570).** `reflection ▸ ruin_in_time`. At `m = 1`, `band 1 1` is "ones − zeros ∈ {0, 1}", which is `C(n, ⌊n/2⌋)` for both odd and even `n`. The docstring is right.
- **`kept_by_few` (l. 578).** This is `mean_kept` combined with `ruin_in_time`, multiplied by `m > 0`. `standing` is 0 off the `never` courses, so "where any stand, their mean exceeds r·m" is a correct reading. It is a direct corollary, not a new law (note).
- **`drift_bound` (l. 611).** `pᵐ · mass_{weight p q}(fallsWithin 1 1 m) ≤ qᵐ (p+q)ⁿ`, for all `p`, `q`, `n`, `m`.
  - The weights follow `Typicality.weight`: a one, which raises the level, weighs `p`. So the share is at most `(q/p)ᵐ` at every horizon, as stated.
  - "No premise on the weights" is right. The bound is trivial when `p ≤ q`.

## 2. "Case of", "reproves", "sharpens"

- **"`reflection` sharpens `fallsWithin_bound` at p = q = 1 from a bound to an exact count"** (docstring l. 247–248; report §3). *Note.* This is a reading, not a join in the Lean.
  - The theorem counts the complement exactly, as a band count. Nothing in the module derives `fallsWithin_bound` from it or refers to it.
  - Corrected sentence: "At `p = q = 1` it counts exactly the complement of what `fallsWithin_bound` bounds."
- **"Reaches the upper wall first, which the kept mean bounds"** (header l. 29–30). The report says the same in its opening paragraph ("from the two-wall exit bound (e) plus the kept mean") and in §1 (`top_bound`, "from the kept mean"). *Should fix.*
  - `ruin_in_time` never uses `mean_kept`.
  - `top_bound` (l. 499) has its own induction on `topFirst`. It shares only the identity `two_sides` (l. 315) with `mean_kept`.
  - Corrected sentence: "or reaches the upper wall first, a count bounded by the same earliest-step identity that keeps the mean (`two_sides`, `top_bound`)."
- **"`ruin_in_time` is the counting form on a half-line of the recurrence of the simple symmetric walk (Pólya 1921)"** (header l. 43–44). *Note.* This is a reading. What is proved is that a level below is hit with share tending to 1. A return to the start infinitely often is not stated.

## 3. Walls

- **`ruin_needs_balance` (l. 656).** Same unit steps, same `m = 1`, every `n`. Only the weights change, to 2:1, and the conclusion fails at `r = 2` against the total `3ⁿ`. The Lean is a valid wall.
  - But the wall shows only that ruin fails under *favourable* drift. **Its name and the sentences around it are false as written. *Must fix before landing* (prose and name only; the proof is right).**
  - Under adverse drift (`p < q`) the level is ruined in time too, as the candidate itself says ("under balanced or adverse play"). So balance is not necessary for ruin.
  - Header l. 37–38, "balance is needed for ruin (`ruin_needs_balance` …)". Corrected: "under favourable weights ruin in time fails (`ruin_needs_balance`: …)".
  - Docstring l. 652, "Ruin in time needs balance". Corrected: "Ruin in time fails under favourable drift". A name such as `no_ruin_under_favour` would also fit.
  - Docstring l. 518–519, "No premise beyond the balance of the steps (…; `ruin_needs_balance` is the wall)". Corrected: "Beyond `n > (2rm)²`, the steps are balanced. Under favourable weights it fails (`ruin_needs_balance`). Under adverse weights it holds too, but that is not proved here."
- **`reflection_needs_equal_weights` (l. 676).** At `n = 2`, `m = 1`, weights 2:1, I checked by hand: the `never 1` courses are `[t,t]` weighing 4 and `[f,t]` weighing 2, total 6. The band courses are the two mixed ones at 2 each, total 4. Only the weights differ from `reflection`'s setting, so the wall is valid.
  - *Note:* header l. 20 says "It needs the two weights equal". Equal weights other than 1 keep the identity up to scaling, and only one unequal pair is shown. Corrected: "It fails at unequal weights (`reflection_needs_equal_weights`)."
- *Note:* `mean_kept` and `exit_band` have no walls. A drifted counterexample for `mean_kept`, provable by `decide`, would map where it fails. This is optional.

## 4. Overstatements in the prose (should fix unless marked)

1. **`ruin_in_time` docstring, l. 524–525:** "It is the lower side that `ConditionalWeights.fallsWithin_bound` lacks, whose record reads 'a balanced walk recurs, which is not proved here': in counts, it is proved here."
   - The record means steps `+q`/`−p` weighted `p`/`q`. This module proves only `p = q = 1`.
   - Corrected: "At `p = q = 1` (unit steps of equal weight) it is the lower side that `fallsWithin_bound` lacks. The record's general balanced case (steps `+q` and `−p`, weighted `p` and `q`) is still not proved."
2. **`exit_band` docstring, l. 434:** "It gives the lower side that `ConditionalWeights.fallsWithin_bound` (an upper bound on leaving) lacks."
   - `exit_band` bounds from below the chance of reaching *either* of two walls. `fallsWithin_bound` bounds reaching one wall, the need. They are different events, and the setting is again only `p = q = 1`.
   - Corrected: "At `p = q = 1` it bounds from below the leaving of a two-walled band; the one-sided lower side, against `fallsWithin_bound`, is `ruin_in_time`, derived from it."
3. **Board row FW6:** "It supplies the lower side `exit-from-a-margin` lacks (its does_not_show: …)." The implementer flags this correctly in report §6.
   - Corrected: "At unit steps of equal weight it supplies the lower side `exit-from-a-margin` lacks."
   - The record's DNS line should be narrowed to the `+q`/`−p` case, not removed.
4. **Header, l. 47–48:** "the balanced walk with unequal unit steps (`+q` with weight `p`, `−p` with weight `q`…)". Steps of `+q` and `−p` are not unit steps.
   - Corrected: "the balanced walk with steps of unequal size (`+q` with weight `p`, `−p` with weight `q`…)".
5. **`topFirst` docstring, l. 456–458:** "The courses reaching the upper wall before the lower, counted by their earliest step: an auxiliary count … not identified here with an event". The first clause asserts what the second disowns.
   - Corrected: "An auxiliary count, by the earliest-step recursion the courses reaching the upper wall first would follow; it is not identified here with an event on the courses."
6. ***Note.* `drift_bound` docstring, l. 609:** "where `p = q` the bound is void and `ruin_in_time` holds instead". `ruin_in_time` is stated only at weights 1:1.
   - Corrected: "where `p = q` the bound is void; at `p = q = 1`, `ruin_in_time` holds instead."
7. ***Note.* Board row:** "under favourable play the share ever reaching the need is at most (q/p)^m". The Lean says "within `n` steps, for every `n`". Reading "ever" as the uniform bound is fine, but "within any horizon" matches the Lean exactly.
8. ***Note.* Report §6, the Thucydides line:** "now proved, as `drift_bound`, for unit stakes". This is right for unit stakes, which `drift_bound` covers. Reading the theorem as fixed-size stakes in general is a recognition, not a theorem.

The report's own §2 and §6 are accurate otherwise. That includes the threshold comparison: `4r²m²` against the candidate's `≈ (2/3)r²m²`, a factor of 6.

## 5. Ring direction

The module imports only `Becoming.ConditionalWeights`, which imports `Becoming.Typicality`, which imports `Becoming.Weighted`. None of these is in `INSTANCES` or `APPLICATIONS` (`check_becoming.py` l. 140–141). It passes.

## 6. Joins and simpler statements (optional, notes)

- **Identify `topFirst` with an event.** Define "reaches the upper wall before the lower" with `fallsWithin` and `flip`, and derive `top_bound` from a two-walled stopped mean, as `mean_kept` does on one side. The telling "the kept mean bounds it" would then be literally true, and the report's open item would close.
- **A two-sided bracket on the central band.** At `p = q = 1`, `reflection` and `fallsWithin_bound` together give `#band m m · m² ≥ (m² − n)·2ⁿ`. With `band_thins` this brackets the central band from both sides, and the bracket of "time of order m²" would be stated in one place.
- **Narrowing the record's DNS.** The `exit-from-a-margin` DNS line "a level whose rises and falls do not balance" is now partly answered by `drift_bound` for unit steps. So is "exponential exit bounds … within the horizon", in the drifted case. When the record is updated, those lines could be narrowed too.
- **The share form.** `ruin_in_time` and `drift_bound` could also be stated as `Share.le`, as `fallsWithin_share` is, for uniformity with the record. This is cosmetic.

## Ratings

- **Must fix before landing:** the "needs balance" wording, in the name `ruin_needs_balance`, its docstring at l. 652, header l. 37 and l. 518–519. It is false, because adverse play also ruins. The Lean itself is right.
- **Should fix:**
  - "from the kept mean": header l. 29–30, report §1 and the report's opening paragraph.
  - `ruin_in_time` l. 524–525 and `exit_band` l. 434, left unqualified about the setting and, for `exit_band`, about which event it bounds.
  - The board row's "supplies the lower side" (as the implementer already says).
  - "unequal unit steps" at l. 47.
  - The `topFirst` docstring.
- **Notes:**
  - Reflection "sharpens `fallsWithin_bound`" is a reading.
  - "Recurrence" is a reading.
  - `kept_by_few` is a direct corollary.
  - The `p = q` sentence in `drift_bound`.
  - "ever" in the row.
  - There are no walls for `mean_kept` and `exit_band`.
  - The joins in §6.