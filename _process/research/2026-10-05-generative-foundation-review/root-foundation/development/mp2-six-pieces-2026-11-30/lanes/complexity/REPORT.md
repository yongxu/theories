All nine items are done. The classical form of the limit now holds: under the self-delimiting pairing, a sound certifier is silent from `4 * size s + 3` on, which is linear in the bit length of its code number. Mathlib's codes have a universal member for that pairing.

The core rebuilt clean on the first try: 46 theorems, `unclean: []`, `with_axioms: {}`. The Mathlib side compiled clean, also on the first try, and its axioms were printed once on the final bytes. A `REPORT.md` now exists in the lane folder from your save of my first answer; the updated report below replaces it.

# Lane `complexity`: report (revised after the independent read)

## 1. What the lane proves

The setting is any numbered family of fuelled partial functions `run e w f`. A member `U` is universal under a pairing `pair` if, on `pair e w`, it computes exactly what member `e` computes on `w`. The pairing has overhead `o` if `size (pair e w) ≤ size w + o e`.

Under those two premises:
- **Invariance:** what member `e` describes within `k` bits, `U` describes within `k + o e` bits.
- **Count:** under fuel monotonicity, at most `2^k` values are described within `k` bits by any one member.
- **Limit:** a sound member `s` outputs nothing on any `n ≥ 2 * o s + 1`, by Berry's argument.

There are two instances. `word` has overhead `e + 1`, so its bound `2s + 3` is linear in the index. The self-delimiting `word'` has overhead `2 * size e + 1`, so its bound `4 * size s + 3` is linear in the index's bit length; this is the classical "own size plus a constant".

On the Mathlib side, the family of partial recursive codes is exactly the partial recursive functions. It has universal members under both pairings. `K` is defined classically, with invariance and the limit, through the core's theorems by proof term.

## 2. Theorems

**Core** (`/Users/ren/theories/tmp/mp-round2-2026-11-30/lanes/complexity/overlay/Becoming/DescriptionComplexity.lean`, 46 theorems):

*Bit length:*
- `size_le_iff`: `size w ≤ k ↔ w < 2^k`.
- `size_bounds`: `w < 2^size w` and `2^size w ≤ 2w + 1`.
- `size_mono`: a larger number has no smaller size.
- `size_succ_of_lt`, `size_succ_of_ge`: the two cases of the recursion.
- Helpers: `sizeStep_cases`, `pow_two_succ`, `double_lt`.

*Pairings and their overhead:*
- `Overhead pair o := ∀ e w, size (pair e w) ≤ size w + o e`.
- `size_word`: `size (word e w) = size w + 1 + e`.
- `word_overhead`: `Overhead word (e + 1)`.
- `ones`, `ones_succ`: `ones L + 1 = 2^L`.
- `word' e w := (w * 2^size e + e) * 2^(size e + 1) + ones (size e)`.
- `word'_succ`: `word' e w + 1 = word (size e) (w * 2^size e + e)`. Calls `mul_assoc_nat` and `add_mul_split`.
- `word'_overhead`: `Overhead word' (2 * size e + 1)`. Calls `word'_succ`, `size_word` and `size_mono`.
- `lt_word`: the index is below its word.

*The family:*
- Definitions: `Family`, `FuelMonotone`, `Computes`, `Universal run U pair`, `Described`.
- `computes_unique`: one input, one value, under fuel monotonicity.
- `Described.mono`.
- `invariance`: `Universal run U pair → Overhead pair o → Described e k x → Described U (k + o e) x`.
- Helpers: `none_ne_some`, `more_fuel`.

*Count:*
- `few_described`: under fuel monotonicity, at most `2^k` values are described within `k` bits. Calls `length_le_of_matched`, `Undecided.mem_upto` and `Kernel.FiniteCounting.upto_length`.
- `not_all_described`: not every value below `2^k + 1` is described within `k` bits. Calls `PacedStock.upto_distinct` and `PacedStock.upto_lt`.

*Limit:*
- `Sound`: whatever `s` outputs on input `n` has no description within `n` bits under `U`.
- `silent_where_room`: if `size n + o s ≤ n`, then `s` computes nothing on `n`.
- `room_at`, `room_of_ge_succ`, `room_of_ge`: `2m + 1 ≤ n → size n + m ≤ n`.
- `chaitin_limit`: silent from `2 * o s + 1`, for any pairing with overhead `o`.
- `chaitin_limit_word`: silent from `2s + 3`.
- `chaitin_limit_word'`: silent from `4 * size s + 3`.
- `certifies_only_below`: a sound `s` outputs only on `n < 2 * o s + 1`.
- `no_certifier_without_bound`: a sound `s` does not output on inputs beyond every bound.

*Toy family:*
- `half_double`, `half_odd`, `split_word`: the fuelled decoder for `word`.
- `toyRun_mono`, `toy_mono`: the toy family is fuel-monotone.
- `toy_universal`: `Universal toy 0 word`.
- `toy_describes`: the first conjunct is computed; the second follows by `invariance` with `word_overhead`.

*Walls:*
- `soundness_needed`: the identity is not sound, and it outputs on every input.
- `input_by_value_no_overhead`: the swapped pairing `word w e` meets no `Overhead` bound.
- `invariance_fails_when_input_charged_by_value`: the wall family is fuel-monotone, universal under the swapped pairing, and has no overhead bound. For every `c` some `x` has `Described wall 1 (size x) x` and `¬ Described wall 0 (size x + c) x`.
- Helpers: `runSwapped_some`, `runSwapped_of`, `runSwapped_mono`, `wallRun_mono`, `wall_lower`, `wall_universal`.

**Mathlib side** (`/Users/ren/theories/tmp/mp-round2-2026-11-30/lanes/complexity/KolmogorovCodes.lean`, 28 theorems):
- `codeRun_mono`: calls `Code.evaln_mono`.
- `computes_iff_eval`: calls `Code.evaln_complete`.
- `index_partrec`: every member computes a partial recursive function.
- `every_partrec_has_index`: every partial recursive function is some member. Calls `Code.exists_code`.
- `word_inj_of_le`, `word_inj`: `word` is one to one.
- `word'_inj`: `word'` is one to one. Calls the core's `word'_succ` and `size_bounds`.
- `primrec_pow`, `primrec_word`.
- `size_eq_rec`, `primrec_size`: the core's `size` is primitive recursive. Call `size_succ_of_lt`/`_of_ge` and `Primrec.nat_rec₁`.
- `primrec_word'`.
- `partrec_decodeRun`, `decodeRun_pair`, `exists_universal_of`: every primitive recursive, one-to-one pairing has a universal member. Call `Partrec.rfind`, `Code.eval_part` and `Code.exists_code`.
- `exists_universal_word`, `exists_universal_word'`.
- `const_computes`, `exists_described`.
- `K`, `K_spec`, `K_min`.
- `K_invariance`: calls the core's `invariance`.
- `K_invariant`: two universal members differ by at most the overhead of the other's index.
- `few_described_codes`: calls the core's `few_described`.
- `sound_of_K`.
- `chaitin_K`: calls the core's `chaitin_limit`.
- `chaitin_K_word`: calls `chaitin_limit_word`.
- `chaitin_K_word'`: calls `chaitin_limit_word'`.

## 3. Last build

- **Core** (3 runs through `mpq.sh`, all with `BECOMING_JOBS=1`; this revision rebuilt clean on its first run): `unclean: []`, `with_axioms: {}`, 46 theorems, 69 declarations. Output is in `build3.log`.
- **Mathlib side** (10 compiles in all; this revision went through in one): clean, with no errors or warnings. `#print axioms` on the final bytes gives `[propext, Classical.choice, Quot.sound]` for:
  - `exists_universal_word'`, `exists_universal_word`
  - `every_partrec_has_index`, `index_partrec`
  - `K_invariant`, `few_described_codes`
  - `chaitin_K_word'`, `chaitin_K_word`

  Output is in `codes3.log`.
- **Where things live:** the private Mathlib oleans are in `lanes/complexity/olean/`, a symlink mirror plus 6 compiled files. The core oleans are copied into `lanes/complexity/core-olean/`. Nothing was written to the main checkout's `.lake`.

## 4. Frozen targets

1. **Proved.** `Family`, `Computes` and `FuelMonotone`, with `size` defined as bit length. Its equality with `Nat.size` is not proved.
2. **Proved, generalised.** `Universal` takes a pairing, and `Overhead` is the premise on it. The `word` size is exact (`size_word`).
3. **Proved:** `Described`.
4. **Proved:** `invariance`, as `k + o e`.
5. **Proved:** at most `2^k`, via `length_le_of_matched`. `fewer_than_double` was dropped.
6. **Proved and pushed further.** The limit is generic, silent from `2 * o s + 1`. It is `2s + 3` under `word` and `4 * size s + 3` under `word'`, which is the classical form.
7. **Proved:** `no_certifier_without_bound` and `certifies_only_below`, both generic.
8. **Proved:** the toy family on `word`. Its second computed description now goes through `invariance`.
9. **Proved, both walls.** The pairing wall was renamed; the condition is now stated as the failure of the overhead premise.

Mathlib side:
- **Proved:** universal members for `word` and for `word'`.
- **Proved:** `K` with invariance, between members and between two universal members.
- **Proved:** the limit in terms of `K`, with bounds `2s + 3` and `4 * size s + 3`.
- **Proved:** that the family is exactly the partial recursive functions.

## 5. Already in the stock

- `ShortDescriptions` already had the count for one decoder, the LLPO calibration for search, and the cut Berry/Chaitin limit.
- No universal family, invariance, or limit was found in `Becoming/`.
- `length_le_of_matched` and the `upto` lemmas were reused, not reproved.
- **`ShortDescriptions`' "What is not here" paragraph is now out of date.** It says the limit's content lies in a universality premise with logarithmic overhead. That premise is now `Universal codeRun U word'` with `Overhead word' (2 * size e + 1)`, and it is discharged for Mathlib's codes. Updating the paragraph is its owner's edit; I did not touch it.

## 6. What stays unproved, and doubts

- **Overhead measure.** The overhead is counted in the bit length of Mathlib's `Denumerable` code number. That is a reasonable measure of a code's size but not a canonical one, and `K` equals classical plain complexity only up to an additive constant.
- **Not stated:** prefix-free complexity, the halting probability, and the incompleteness reading for a formal theory.
- **Not built:** a fuelled decoder for `word'` in the core. The toy family stays on `word`.
- **Not proved:** `size = Nat.size`, because `Data.Nat.Size` is not built.
- **For landing:** the Mathlib file imports the core module from copied scratch oleans. The main checkout needs both the core module and `Mathlib.Computability` built there.

## Items from the independent read

- **A (done).** `Universal` takes a pairing and `Overhead` is its premise. `invariance`, `silent_where_room` and `chaitin_limit` are generic, with instance bounds `chaitin_limit_word` (`2s + 3`) and `chaitin_limit_word'` (`4 * size s + 3`). I checked the `word'` arithmetic myself: `word' e w + 1 = word (size e) (w * 2^size e + e)`, which gives overhead `2 * size e + 1`. The Mathlib `word'` instance went through, including `primrec_size` and `word'_inj`.
- **B (done).** The wall is renamed to `invariance_fails_when_input_charged_by_value`. `input_by_value_no_overhead` states that the swapped pairing meets no `size w + o e` bound. The header line is fixed.
- **C (done).** The header and the docstring of `chaitin_limit` say how strong each bound is (linear in the index, or in its bit length). A header paragraph says how the `ShortDescriptions` premise is met and with which overhead; its paragraph is recorded above as out of date.
- **D (done, six fixes):**
  - The `few_described` header bullet now names the fuel-monotonicity premise.
  - I added `index_partrec` as the converse, so the header keeps "is".
  - The `K` docstring says `Universal` is relative to this lane's pairing, that the overhead is counted in the `Denumerable` number (its bit length for `word'`), which is not canonical, and that `K` matches classical plain complexity only up to an additive constant.
  - `fewer_than_double` is dropped.
  - `toy_describes` now proves its second conjunct through `invariance`.
  - Names are descriptive. "Kolmogorov complexity" and "Chaitin's incompleteness theorem" appear only in docstrings, as what the statements are forms of. The one exception is the file name `KolmogorovCodes.lean`, which the brief set.
