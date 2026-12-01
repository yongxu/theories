All six findings are handled except the optional duplication in finding 6, which the report defers to landing. I found no new problem in the revised files.

**Verdict: ready.**

## The six findings

1. **Closed threshold: handled.**
   - **Statement:** `chaitin_limit_word''` has the premise `big : let h := size s + 2 * size (size s) + 1; h + size h + 1 ≤ n`. It reaches silence through `silent_where_room` and `room_of_ge_size`.
   - **First fact, checked on paper:** `threshold_lt_pow`, `m + size m + 1 < 2 ^ (size m + 1)`. It holds because `m < 2 ^ size m` and `size m + 1 ≤ 2 ^ size m`.
   - **Second fact, checked on paper:** `size_add_le`, `size (n + d) ≤ size n + d`, by induction on `d` through `size_succ_of_lt` and `size_succ_of_ge`.
   - **The step between them:** `room_of_ge_size` writes `n = t + d` with `le_dest` and adds `d` to both sides. It is sound.
   - The docstrings now say the closed bound charges the index's bit length once and the coarse bound charges it twice.
2. **Coarse bound as a call: handled.** `chaitin_limit_word''_double` is `chaitin_limit univ word''_overhead sound big x`, the stock law called directly.
3. **The obstruction: handled.**
   - **"Injective":** `inj : ∀ {e w e' w'}, pair e w = pair e' w' → e = e' ∧ w = w'`, both arguments jointly. The proof uses `.2` within one index's row and `.1` across rows.
   - **How `Overhead` enters:** `over e w` bounds `size (pair e w)` by `(N - o e) + o e = N`. The subtraction is safe because `fits e listed : o e ≤ N` is used through `Naturals.sub_add_cancel`.
   - **The counting, checked on paper:** the inputs with `size w ≤ N - o e` are exactly the numbers below `2 ^ (N - o e)`. Their images are distinct and lie below `2 ^ N`. `length_le_of_matched` is called by proof term. The bound holds.
   - **`index_size_weight`, checked:** index 0 weighs `2 ^ (D+1)`. Each bit-length block `j + 1` with `j ≤ D` has `2 ^ j` members of weight `2 ^ (D - j)`, so it totals `2 ^ D`. The block count `k` is at most `D + 1` as required.
   - **`no_constant_index_allowance`:**
     - The conclusion is `∀ c, ¬ Overhead pair (fun e => size e + c)`, the plain impossibility for every constant `c`.
     - It takes `D = 2 ^ (1 + c)` and `N = D + 1 + c`, over the indices below `2 ^ (D+1)`.
     - The capacity `2 ^ N` equals `D * 2 ^ D`. The mass is at least `(D + 1) * 2 ^ D`, which is larger.
   - **The prefix-free docstring sentence:** it is gone. The docstring now cites `no_constant_index_allowance` and claims only that the overhead fails. It makes no claim about the least limit, which the report lists as open.
4. **Kraft join and length wall: handled.**
   - `prefix_free_reads` calls `ReadingSchedule.kraft_reads` by proof term, with the items `ps.map (q, q.length)`, `D = L`, and the bound moved across by `total_map`.
   - The wall `kraft_depth_needed` uses `[[false], [true]]` at `L = 0`. The list is prefix-free, both words are longer than `L`, and the total is 2, above 1. It drops only `fits`.
5. **Header and `PrefixFree` docstring: handled.** The header states what is proved, with premises. The report records that the stock header's sentence on the `word'` decoder is now stale.
6. **Duplicated `inner` bound: deferred, not handled.** It is still duplicated; the report proposes sharing it at landing. Low and optional.

## Imports and receipts

- **New import:** `Becoming.ReadingSchedule`, which brings in `Kernel.FiniteCounting`, `Regulation` and `Retaining`. All are core modules, and none is in `INSTANCES` or `APPLICATIONS`.
- **Core receipt:** `unclean: []`, `with_axioms: {}`, 20 theorems, and `build.err` is empty.
- **Mathlib side:** 4 theorems, each with only `propext`, `Classical.choice` and `Quot.sound`, and no `private`. `chaitin_K_word''_closed` comes by proof term from `chaitin_limit_word''` and `sound_of_K`.

## Optional notes, not blocking

- **Cosmetic, low:** the `let h := …` inside the `big` premises of `chaitin_limit_word''` and `chaitin_K_word''_closed` is correct, but a caller will see a `let`. Writing it out, or using a named `def` for `H`, would read more plainly.
- **Possible next step:** `kraft_of_injective_overhead` would also give the further lower bound, that the allowance above `size e` cannot stay bounded on any infinite set of indices. The report already lists the optimal growth rate of that allowance as open.

I did not re-read `build.err` beyond its zero size, `cx-run1.txt`, or the stock bodies of `steps_within`, `steps_distinct`, `total_congr`, `total_map`, `total_steps_add` and `Regulation.total_steps_*`. I took those on their names and the clean build.
