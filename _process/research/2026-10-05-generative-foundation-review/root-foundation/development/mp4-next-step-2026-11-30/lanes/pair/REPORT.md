# MP4 · Pairing with logarithmic overhead

The pairing `word''` has a total decoder and charges at most `H(e) = size e + 2 * size (size e) + 1` bits above the input length. If `U` is universal for this pairing and `s` is sound for `U`, then `s` is silent wherever `size n + H(s) ≤ n`, in particular for every `n ≥ H(s) + size(H(s)) + 1`. Mathlib’s partial recursive codes admit such a `U`, and the same closed bound holds when every output on input `t` has plain complexity above `t`. For every injective pairing with overhead `o`, any finite list of distinct indices with `o(e) ≤ N` satisfies `Σ 2^(N − o(e)) ≤ 2^N`, ruling out `size e + c` as a uniform overhead for every constant `c`. For a prefix-free list of binary words of lengths at most `L`, the finite Kraft inequality supplies a single schedule that reads every listed word `p` within every window of `2^p.length` steps.

## Theorems

The first twenty are in `Becoming.DescriptionPairing`. The last four are in `KolmogorovPairing`.

| Theorem | Statement | Proof uses |
|---|---|---|
| `word''_overhead` | For all `e,w`, the paired size is at most `size w + H(e)`. | `word'_overhead`, `size_le_iff`, `size_bounds`, `Naturals.pow_add` |
| `readBlock_pack` | If `e < 2 ^ width`, reading `w * 2 ^ width + e` at that width returns `(e,w)`. | `CoreHelpers.div_mul_add_rem`, `Naturals.two_pow_pos`, `Naturals.add_sub_cancel_left` |
| `readWord'_word'` | Decoding `word' e w` returns `(e,w)`. | `word'_succ`, `split_word`, `lt_word`, `size_bounds`, `readBlock_pack` |
| `readWord''_word''` | Decoding `word'' e w` returns `(e,w)`. | `readWord'_word'`, `readBlock_pack`, `size_bounds` |
| `word''_inj` | Equal encodings imply equality of both indices and both inputs. | `readWord''_word''`, `congrArg` |
| `silent_where_room_word''` | Under universality for `word''` and soundness of `s`, `size n + H(s) ≤ n` implies silence at `n`. | `silent_where_room`, `word''_overhead` |
| `threshold_lt_pow` | For every budget `m`, `m + size m + 1 < 2^(size m + 1)`. | `size_bounds`, `pow_two_succ`, `Naturals.lt_two_pow` |
| `size_add_le` | For all `n,d`, `size(n + d) ≤ size n + d`. | `size_succ_of_lt`, `size_succ_of_ge`, induction on `d` |
| `room_of_ge_size` | From `m + size m + 1 ≤ n` follows `size n + m ≤ n`. | `threshold_lt_pow`, `size_le_iff`, `le_dest`, `size_add_le` |
| `chaitin_limit_word''` | Under universality for `word''` and soundness of `s`, `H(s) + size(H(s)) + 1 ≤ n` suffices for silence. | `silent_where_room`, `word''_overhead`, `room_of_ge_size` |
| `chaitin_limit_word''_double` | Under the same premises, the coarser `2 * H(s) + 1 ≤ n` also suffices. | `chaitin_limit`, `word''_overhead` |
| `completions_length` | For any list and depth `L`, the generated list has length `Σ 2 ^ (L − p.length)`, using natural subtraction. | `ListTests.length_append`, `length_map`, `Typicality.courses_length` |
| `completion_parts` | Each generated word is a listed prefix `p` followed by a suffix of length `L − p.length`. | `mem_append_cases`, `preimage_of_mem_map`, `Typicality.mem_courses_iff` |
| `completions_distinct` | A prefix-free list generates no duplicate extension at any depth. | `distinct_append`, `distinct_map_on`, `TypicalRuns.distinct_courses`, `preimage_of_mem_map`, `List.append_cancel_left`, `List.prefix_or_prefix_of_prefix`, `completion_parts` |
| `kraft_of_prefix_free` | If no two list positions have comparable prefixes and every word has length at most `L`, then `Σ 2 ^ (L − p.length) ≤ 2 ^ L`. | `length_le_of_matched`, the three completion lemmas above, `Typicality.courses_length`, `Typicality.mem_courses_iff`, `ListTests.length_append`, `Naturals.add_sub_of_le` |
| `prefix_free_reads` | For a prefix-free list with all lengths at most `L`, the reader built from the length-tagged list reads each listed `p` within every window of `2^p.length` steps. | `ReadingSchedule.kraft_reads`, `kraft_of_prefix_free`, `total_map`, `preimage_of_mem_map`, `ListTests.mem_map_of` |
| `kraft_depth_needed` | At depth zero there exists a prefix-free list all of whose words exceed that depth and whose dyadic sum exceeds one. | The two one-bit words, elimination of list membership and prefix witnesses, `Nat.lt_succ_self` |
| `kraft_of_injective_overhead` | If `pair` is injective with overhead `o`, a finite list of distinct indices whose overheads fit in `N` satisfies `Σ 2^(N − o(e)) ≤ 2^N`. | `length_le_of_matched`, `distinct_append`, `distinct_map_on`, `PacedStock.upto_distinct`, `Kernel.FiniteCounting.upto_length`, `ListTests.mem_flatMap_iff`, `preimage_of_mem_map`, `ListTests.length_append`, `length_map`, `PacedStock.upto_lt`, `Undecided.mem_upto`, `size_le_iff`, `Naturals.sub_add_cancel` |
| `index_size_weight` | For `k ≤ D + 1`, the sum of `2^(D + 1 − size e)` over `0 ≤ e < 2^k` is exactly `2^(D + 1) + k * 2^D`. | `pow_two_succ`, `total_steps_add`, `Regulation.total_steps_congr`, `Regulation.total_steps_const`, `size_le_iff`, `Naturals.succ_sub_succ`, `Naturals.pow_add`, `Naturals.add_sub_of_le` |
| `no_constant_index_allowance` | For every injective pairing and every natural `c`, overhead `fun e => size e + c` is impossible on all natural indices and inputs. | `kraft_of_injective_overhead`, `index_size_weight`, `steps_distinct`, `steps_within`, `total_congr`, `size_le_iff`, `Naturals.sub_sub`, `Naturals.add_sub_cancel`, `Naturals.pow_add`, `Naturals.two_pow_pos` |
| `primrec_word''` | The two-argument pairing is primitive recursive. | `primrec_word'`, `primrec_size`, `primrec_pow`, primitive recursive addition, multiplication, projections, constants and composition |
| `exists_universal_word''` | Some `U` satisfies `Universal codeRun U word''`. | `KolmogorovCodes.exists_universal_of`, `primrec_word''`, `word''_inj` |
| `chaitin_K_word''` | Given such a `U`, if every output `x` of `s` on `t` satisfies `t < K hU x`, then `s` is silent wherever `size n + H(s) ≤ n`. | `KolmogorovCodes.sound_of_K`, `silent_where_room_word''` |
| `chaitin_K_word''_closed` | Under universality for `codeRun` and `word''`, if every output on input `t` has `K > t`, then the code is silent for every `n ≥ H(s) + size(H(s)) + 1`. | `chaitin_limit_word''`, `KolmogorovCodes.sound_of_K` |

## Last guarded builds

**Both passed with exit 0 and no warnings.** The core audit reported 20 theorems, 26 declarations, `unclean = []` and `with_axioms = {}`. The Mathlib build checked 4 theorems. Each axiom report listed exactly `propext`, `Classical.choice` and `Quot.sound`.

| File | SHA-256 |
|---|---|
| [DescriptionPairing.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DescriptionPairing.lean) | `e4dc2a03c1eb0630e3c28de5df525bc764260f9ee7360b14c07724170417a4f3` |
| [KolmogorovPairing.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/description-complexity/KolmogorovPairing.lean) | `6397172ed41634cc697a820c6316168c6af43c8bcee4eb9e9f7cfb7758eb7aa6` |

## Frozen targets

1. **Overhead proved** for the exact `word''` in the brief.
2. **Injectivity proved and pushed further** with executable core decoders and round trips for both `word'` and `word''`.
3. **Certifier limit proved and sharpened** to the closed threshold `H(s) + size(H(s)) + 1`. The original room condition and the coarser stock threshold also hold.
4. **Finite Kraft inequality proved and joined** to the schedule constructor, with a counterexample if the length bound is dropped.
5. **Code universality and both limits for K proved** through the stock universality and soundness theorems.

## What was already in the stock

`DescriptionComplexity` supplies the overhead of `word'`, the fuelled decoder for `word`, the room argument and the coarse closed limit. Its header’s sentence “A fuelled decoder for `word'` in the core is not built” is now out of date. This lane’s total decoder supplies the fuel from the encoded input and proves the round trip. `KolmogorovCodes` supplies universality for primitive recursive injective pairings. `ReadingSchedule.kraft_reads` constructs the schedule once the dyadic bound is supplied.

## Scope and review findings

1. The sharper closed threshold charges the certifier’s size once. The proof places the initial threshold below the next power of two and proves that increasing a threshold by `d` costs at most `d` additional bits.
2. The doubled threshold remains available as a direct application of the stock’s `chaitin_limit`.
3. The general finite Kraft bound for injective pairings follows by matching their encoded words against the numbers below `2^N`. At depth `D + 1`, each positive index bit length up to that depth contributes exactly `2^D` to the index-size weight. Taking `D = 2^(1 + c)` makes the proposed constant allowance exceed capacity.
4. The prefix-free list’s lengths supply the premise of `ReadingSchedule.kraft_reads`. The two one-bit words at depth zero give a prefix-free witness with total weight two and capacity one.
5. The module header gives the hypotheses and conclusions. The `PrefixFree` docstring now states the condition on distinct list positions and its consequence for repeated words.
6. The lane retains the inner bound `size (w * 2 ^ size e + e) ≤ size w + size e`. At landing, this can be shared with stock `word'_overhead` as one lemma.

All requested statements are proved. The closed threshold is sufficient. Its least possible value and the optimal growth rate of the extra overhead above the index length remain open here.
