I proved all five parts of FW6, (a) to (e), in `BalancedRuin.lean`, and the last build is clean. The harness blocked me from writing `REPORT.md` because subagents may not write report files, so the full report is below and someone else needs to save it there.

The one departure from the brief: I proved (b), ruin in time, without the central-binomial bound. It comes from the two-wall exit bound (e) plus the kept mean instead. Nothing in the candidate turned out false as written.

# Row FW6 report: a balanced level is ruined in time while its mean is kept

Module: `/Users/ren/theories/tmp/frontier-wave1-1201/FW6/Becoming/BalancedRuin.lean`. It has 683 lines, imports only `Becoming.ConditionalWeights`, and sits as a new core leaf beside it.

## 1. Theorems proved (all clean)

Setting: Typicality's courses with unit steps. Each one raises the level by 1 and each zero lowers it by 1. `never m w := !fallsWithin 1 1 m w` means a level starting `m` above the need never reaches it at any step, the start included. Counts are `mass (courses n) (weight 1 1) _`.

- **`reflection` (a).** For every `n` and `m`, with no premise, the courses never reaching the need are exactly as many as those whose ones less zeros end in `(−m, m]`:
  - `mass … (never m) = mass … (band m m)`, where `band m m w` is `behind 1 w < ahead 1 w + m ∧ ahead 1 w ≤ behind 1 w + m`.
  - At `m = 0` both sides are 0.
  - Proof: by the earliest step, with no bijection and no use of symmetry. An earliest one moves the margin to `m+1` and the band to `(−m−1, m−1]`; an earliest zero moves them to `m−1` and `(−m+1, m+1]`. Both new bands differ from the inductive ones by the same courses, those ending in `(m−1, m+1]` (`mass_band_split`).
- **`mean_kept` (c).** `total (courses n) (standing m) = m * 2^n` for every `n` and `m`, with no premise. `standing m w` is 0 if the need was reached, and `m + ahead − behind` otherwise.
- **`exit_band` (e).** `n * mass … (inside m k) ≤ m * k * 2^n`, with no premise.
  - `inside m k` means the level reaches neither the lower wall `m` below nor the upper wall `k` above; the upper wall is checked on the turned-over course (`flip`).
  - So the share still between the walls is at most `m·k/n`.
  - Proof: by the earliest step, through the identity `(m+1)(k−1) + (m−1)(k+1) + 2 = 2mk`.
- **`ruin_in_time` (b).** If `(2rm)² < n`, then `r * mass … (never m) < 2^n`.
  - The only premise is unit, equally weighted steps.
  - `ruin_eventually` gives the `∃ N` form, with `N = (2rm)² + 1`.
  - Proof: put an upper wall `2rm` above the level. A course that never reaches the need either stays between the walls (bounded by `exit_band`) or reaches the upper wall first (bounded by `top_bound`, from the kept mean). `never_le` joins the two.
- **`band_thins`** (from (a) and (b)). The band `(−m, m]` count thins the same way. At `m = 1` this is the central binomial term: times `r`, it is below `2^n` once `n > 4r²`.
- **`kept_by_few`** (from (b) and (c)). For `m > 0` and `n > (2rm)²`, `m * (r * #never) < total standing`. Where any courses still stand, their mean level exceeds `r·m`.
- **`drift_bound` (d).** For all `p`, `q`, `n`, `m`, with no premise: `p^m * mass (courses n) (weight p q) (fallsWithin 1 1 m) ≤ q^m * (p+q)^n`.
  - The steps are unit steps weighted `p` up and `q` down.
  - So the share reaching the need is at most `(q/p)^m` at every horizon.
  - This is Ville's bound in counts, proved by the earliest step (`mass_first_weighted`).
- **Reusable helpers.**
  - `courses_succ_first` and `mass_first`: a course decomposed by its earliest step.
  - `fallsWithin_true` and `fallsWithin_false`: the margin moves ±1 under an earliest step.
  - `fallsWithin_zero`, `total_first`, `count_le`, `flip_append`, `inside_step`.
  - `topFirst`: an auxiliary first-step count, used only as a bound. It is not identified with an event on the courses.

## 2. What did not go through

- **The candidate's central-binomial route for (b) was not taken.** (b) was proved as described above instead.
  - Threshold here: `n > 4r²m²`. The candidate's is `2⌈r²m²/3⌉ + 2`: the same order in `m²`, but about 6 times better in the constant.
  - The inequality `C(2k,k)²(3k+1) ≤ 16^k` was not attempted.
- **Not reached:**
  - The balanced case with unequal step sizes (`+q` weighted `p`, `−p` weighted `q`, as in `fallsWithin_bound`).
  - "With p < q it tends to one" in (d).
  - The sharp rate `m·√(2/(πn))`.
  - The exact expected exit time `m·k`; `exit_band` is only the Markov bound read from it.
  - `topFirst` as the count of an explicit "upper wall first" event.

## 3. Landed laws used or extended

- **Used:**
  - From `ConditionalWeights`: `fallsWithin`, `fallsWithin_append`, `courses_add`, `mass_append`, `mass_map`, `mass_congr`, `mass_split`, `mass_none`, `mass_mul_left`, `weight_append`, `ones_append`, `zeros_append`, `whole_typical`, `entry_test_le`.
  - `Weighted.mass_mono`.
  - From `Typicality`: `courses`, `weight`, `ahead`, `behind`, `total_congr`.
  - Prelude `Naturals` arithmetic.
- **Extended:**
  - `reflection` turns `ConditionalWeights.fallsWithin_bound` at `p = q = 1` from an upper bound into an exact count.
  - `ruin_in_time` and `exit_band` supply the lower side that `exit-from-a-margin` and the `ConditionalWeights.lean` docstring name as missing ("a balanced walk recurs; not proved here"). This covers unit, equally weighted steps only.

## 4. Walls proved

- **`ruin_needs_balance`.** With weights 2 and 1, `3^n ≤ 2 * mass (courses n) (weight 2 1) (never 1)` at every `n`. At least half the weight never reaches the need, so ruin in time needs balance. It follows from `drift_bound`.
- **`reflection_needs_equal_weights`.** With weights 2 and 1, at `n = 2` and `m = 1`, the never-reaching mass is 6 but the band mass is 4. Proved by `decide`.

## 5. Build

- **Last output:** `"unclean": []` and `"with_axioms": {}`, with 62 theorems and 69 declarations.
- **Lean runs:** 15 of 60. Two of them tested tactics.
- **Hand-written arithmetic:** in this core, `omega` and `ac_rfl` bring in `propext`, and `omega` also brings in `Classical.choice` on goals with `¬` or `↔`. So all the arithmetic is written by hand.
- **Core lemmas replaced:** three of them brought in `propext`:
  - `Nat.add_sub_add_right` became `Naturals.succ_sub_succ`.
  - `Nat.le_of_add_le_add_left` became the `Naturals` version.
  - `Nat.pow_one` is avoided with `change`.

## 6. Sentences the Lean shows wrong or overstated

- **Candidate, (a).** "a bijection on `List Bool` that flips the steps after the first time the level reaches the need": no bijection is needed; the earliest-step recursion proves it without one. This is about method; the statement itself is right.
- **Candidate, (e).** "follows from (b) applied at each wall": true, and one wall is enough, since `inside m k` lies within `never m`. Here the order runs the other way: (e) is proved first, with the rate `m·k/n`, and (b) is derived from it.
- **Candidate, (d).** "applies `stochastic_sublevel_exit_bound`" (a result over the reals): it was proved directly in counts instead, with no premise on `p` and `q`.
- **Row FW6.** "supplies the lower side `exit-from-a-margin` lacks": this holds only for unit steps with equal weights. The record's general balanced case (`+q`/`−p` with weights `p`/`q`) is still unproved. Its "does_not_show" line should be narrowed to that case, not removed.
- **Candidate's sayings, Thucydides line.** "For fixed-size stakes it holds with a share at least 1 − (q/p)ᵐ under favourable play": this is now proved, as `drift_bound`, for unit stakes.