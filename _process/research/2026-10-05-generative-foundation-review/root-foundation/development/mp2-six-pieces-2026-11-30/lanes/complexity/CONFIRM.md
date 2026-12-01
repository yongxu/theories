I'd call the lane ready once one sentence is fixed. That sentence calls the `word'` bound "the classical form, its own size plus a constant", but the bound proved is `4 · size s + 3`, not size plus a constant. I re-read both revised files in full and did not build. Every hand check holds. The axiom output on disk is clean: the core build reports 46 theorems with no axioms, and the Mathlib side uses only `propext`, `Classical.choice` and `Quot.sound`.

## 1. The nine earlier findings

1. **Wall name:** handled. It is now `invariance_fails_when_input_charged_by_value`, plus `input_by_value_no_overhead`, which states that the swapped pairing meets no overhead bound. The header line is fixed.
2. **The limit's strength:** handled. The limit is generic in the overhead `o`, and each instance's docstring says how strong it is. One new overclaim came with the fix (new finding A below).
3. **Conflict with `ShortDescriptions`:** handled in this module. The new header paragraph "The stock's open premise, met" is accurate. `ShortDescriptions`' own "What is not here" still says the limit "was cut" and that "nothing here is … Chaitin's". That is its owner's edit, and it has to happen at landing.
4. **Missing premise in the `few_described` header bullet:** handled; it now names fuel monotonicity.
5. **"The family is all partial recursive functions":** handled. `index_partrec` adds the converse direction, so "is" now holds.
6. **`K` docstring:** handled, with one remainder: "equals the classical plain complexity only up to an additive constant" is stated as fact but is not proved (new finding C).
7. **`fewer_than_double`:** handled; dropped.
8. **`toy_describes`:** handled; the second part now goes through `invariance` with `word_overhead`.
9. **Axiom report:** handled. `codes3.log` prints the axioms for 8 declarations, all standard. The eight `#print axioms` lines are still at the end of the file and should be removed before landing.

## 2. The new and changed declarations

**Hand checks:**

- **`word'_succ`:** correct. With `L = size e` and `A = w·2^L + e`, `word' e w + 1 = A·2^(L+1) + 2^L = (2A+1)·2^L = word L A`. The proof's steps (`twice`, then `add_mul_split`) match this.
- **`word'_overhead`:** correct for all `e` and `w`, including the edge cases.
  - First, `A < (w+1)·2^L ≤ 2^(size w + L)`, so `size A ≤ size w + L`.
  - Then `size (word' e w) ≤ size (word' e w + 1) = size A + 1 + L ≤ size w + 2L + 1`.
  - `e = 0`: `word' 0 w = 2w`, and `size (2w) ≤ size w + 1` holds.
  - `w = 0`, `e > 0`: `word' e 0 = e·2^(L+1) + 2^L − 1`, of size `2L + 1`, so the bound is exact.
  - `e = w = 0`: the word is 0, of size 0.
- **`chaitin_limit_word'`:** correct. `2 · (2 · size s + 1) + 1 = 4 · size s + 3`. The generic `room_of_ge` (`2m + 1 ≤ n → size n + m ≤ n`) at `m = 2 · size s + 1` gives `size n + (2 · size s + 1) ≤ n`. Its `m = 0` case uses `n < 2^n`; its successor case is the old `room_of_ge_succ`.
- **`word'_inj`:** correct.
  - Add one to both sides and apply `word_inj` to `word L A = word L' A'`; this gives `L = L'` and `A = A'`.
  - `e` is `A mod 2^L`, because `e < 2^(size e)`. That holds for `e = 0` too, since `0 < 2^0`.
  - Cancelling `2^L` then gives `w = w'`.
  - So the pairing is one to one: from the low end, the run of ones fixes `L`, the next `L` bits are `e`, and the rest is `w`.
- **`exists_universal_of`:**
  - Its premises are what the decoding by search needs. `Primrec₂ pair` makes the check computable; `Computable` would be enough, but every pairing here meets the stronger premise. Injectivity makes `Nat.pair e w` the only, and so the least, `k` the search accepts. That is what `decodeRun_pair` uses.
  - On a number not of the form `pair e w`, the search never stops and `U` computes nothing. `Universal` only quantifies over `pair e w`, so this is harmless.
- **The header and the `K` docstring:**
  - Each bound's strength is stated correctly except the overclaim in finding A.
  - The answer to `ShortDescriptions`' cut reason is accurate: the core states the premise as `Universal run U word'` with `Overhead word' (2 · size e + 1)`, and only the Mathlib side discharges it, which the header says.
  - "Kolmogorov" and "Chaitin" now appear only as "a form of", except in the file name the brief set and in finding A.

**The rest of the list:**

- **Core** (`Overhead`, `word_overhead`, `ones`, `ones_succ`, `size_succ_of_lt`, `size_succ_of_ge`, the generic `Universal`, `invariance`, `silent_where_room`, `room_of_ge_succ`, `chaitin_limit`, `chaitin_limit_word`, `input_by_value_no_overhead`, `invariance_fails_when_input_charged_by_value`): sound as stated.
  - `input_by_value_no_overhead` at `e = 0` and input `2·o 0 + 1` gives `2·o 0 + 2 ≤ 2·o 0 + 1`, a contradiction, so it is correct.
  - In the wall at `x = 2c + 1`: `v < 2^(size x + c) ≤ 2^x ≤ 3·2^x ≤ v`, so it is correct.
- **Mathlib side** (`index_partrec`, `primrec_size`, `size_eq_rec`, `primrec_word'`, `K_invariant`, `sound_of_K`, `chaitin_K_word'`): sound as stated.
  - `primrec_size` checks that the core's own `size` recursion is primitive recursive (through `size_eq_rec`), and `primrec_word'` builds on it through `word'_succ`.
  - `K_invariant` gives `K x ≤ K' x + o U'` for any two pairings, one direction; the other follows by swapping.

**New findings:**

- **A. `chaitin_limit_word'` docstring and header lines 35–36: overclaims, medium.** Both call `4 · size s + 3` "the classical form 'the certifier's own size plus a constant'". What is proved is linear in the bit length with factor 4. The factor comes from a doubling in the code (`2 · size s + 1`) and another doubling in the coarse room bound. The classical order of growth is reached; the classical shape, size plus a constant, is not. **Fix:** "linear in the bit length of the index (the classical order of growth; the exact room is `size n + 2 · size s + 1 ≤ n`)". `REPORT.md` repeats the claim.
- **B. Header line 33, "This is a form of Chaitin's incompleteness theorem": telling, low.** The header itself says the formal-theory reading is not stated, so this is the computable-certifier form. Suggest "the computable-certifier form of Chaitin's limit".
- **C. `K` docstring, "equals the classical plain complexity only up to an additive constant": reading not marked, low.** This is true by the usual argument (optimal among members, and numbers versus strings differ by at most one bit), but it is not proved. Mark it as a reading.

## 3. A telling for a reader of the map

1. The core proves, for any numbered family of fuelled partial functions:
   - a member that runs every other member on a paired word describes everything member `e` describes within `k` bits within `k + o e` bits, where `o` bounds what the pairing adds to the input's size;
   - where more fuel never changes an answer, any one member describes at most `2^k` values within `k` bits.
2. Under the same premises, a member that outputs on input `n` only values with no description within `n` bits outputs nothing once `n ≥ 2 · o s + 1`. That is `2s + 3` under the pairing `(2w+1)·2^e`, and `4 · size s + 3` under the self-delimiting pairing `word'`.
3. Two walls show the premises are needed: a member without that soundness outputs everywhere, and a pairing that charges the input by its value meets no overhead bound, under which invariance fails.
4. The Mathlib side shows that Mathlib's partial recursive codes, run by `evaln`, are exactly the partial recursive functions and have a universal member under both pairings. It defines the least description size `K` classically and reads the limit in terms of `K`; overhead is counted in Mathlib's code numbers, one measure among others.

## 4. Verdict

**Ready after finding A's one-sentence fix.** For landing:
- remove the eight `#print axioms` lines;
- `ShortDescriptions`' owner updates its "What is not here" paragraph;
- the main checkout needs `Becoming.DescriptionComplexity` and `Mathlib.Computability` built there, since the Mathlib side currently compiles against copied scratch oleans.

Findings B and C are optional one-line edits.
