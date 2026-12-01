# MP4 pair

## Package table row

```markdown
| L1 | [`Becoming.DescriptionPairing`](Becoming/DescriptionPairing.lean) | Pairing by a self-delimited index length (L1 through `Becoming.DescriptionComplexity` and `Becoming.ReadingSchedule`): `word''` adds at most `H(e) = size e + 2 * size (size e) + 1` bits to the input (`word''_overhead`). Total decoders recover both arguments of `word'` and `word''` (`readWord'_word'`, `readWord''_word''`, `word''_inj`). For a member universal under `word''` and a certifier `s` sound under that member, `s` is silent wherever `size n + H(s) ≤ n`, hence from `H(s) + size(H(s)) + 1` onward (`silent_where_room_word''`, `chaitin_limit_word''`). For every injective pairing with overhead `o`, any list of distinct indices with `o(e) ≤ N` satisfies `Σ 2^(N − o(e)) ≤ 2^N`, which rules out uniform overhead `size e + c` on all natural indices and inputs for every fixed `c` (`kraft_of_injective_overhead`, `no_constant_index_allowance`). For a prefix-free list of binary words of lengths at most `L`, the weights `2^(L − length)` total at most `2^L`, and one reader reads each listed word within every window of `2^length` steps (`kraft_of_prefix_free`, `prefix_free_reads`). At depth zero the two one-bit words weigh two against capacity one (`kraft_depth_needed`). The least silence threshold and optimal extra overhead remain open here. |
```

## Region notes

### Becoming.DescriptionPairing

The length-first pairing adds at most the index length plus logarithmic terms, and no injective pairing on all natural inputs and indices can always add at most the index length plus a fixed constant (row MP4 pair, 03)

### KolmogorovPairing

For the length-first pairing a universal code exists, and any code certifying only outputs whose plain complexity under it exceeds the input is silent from its code length plus logarithmic terms (row MP4 pair, 03)

## Checker SCOPE for KolmogorovPairing

For Mathlib's partial recursive codes numbered by Denumerable, size is the bit length of a natural number. The length-first pairing word'' is primitive recursive in its two arguments. Together with the core proof of joint injectivity, primitive recursiveness gives a code U such that U computes x on the paired input word'' e w exactly when code e computes x on w. For any U universal under this pairing, let K_U(x) be the least size of a description of x under U. Suppose every output x of code s on every input t satisfies t < K_U(x). Put H = size(s) + 2 * size(size(s)) + 1. Then s has no output on any n with size(n) + H <= n, in particular on every n >= H + size(H) + 1. These sufficient bounds leave open the least threshold. The file does not prove a bound for prefix-free complexity or for the theorems of an enumerated formal system.

## Stale sentences

Paths are relative to the worktree root. Each old block is a unique literal replacement target.

### experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DescriptionComplexity.lean

Old

```text
Under `word` the bound is `2 * s + 3` (`chaitin_limit_word`), linear in the index;
  under `word'` it is `4 * size s + 3` (`chaitin_limit_word'`), linear in the index's bit length.
  That is the classical order of growth, not the classical shape "own size plus a constant": the
  exact room is `size n + 2 * size s + 1 ≤ n`.
```

New

```text
For a member universal under the indicated pairing and a certifier sound for that member,
  the sufficient thresholds here are `2 * s + 3` under `word` and `4 * size s + 3` under `word'`.
  For a member universal under the length-first pairing of `Becoming.DescriptionPairing` and a
  certifier sound for it, silence begins by `H + size H + 1`, where
  `H = size s + 2 * size (size s) + 1`.
```

### experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DescriptionComplexity.lean

Old

```text
A fuelled decoder for `word'` in the core is not built.
```

New

```text
This module decodes `word`. In `Becoming.DescriptionPairing`, total decoders recover the index
and input of every word encoded by `word'` or by the length-first pairing `word''`.
```

### experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DescriptionComplexity.lean

Old

```text
**Under `word'`, silent from `4 * size s + 3`**: a bound linear in the bit length of the
certifier's index. This is the classical order of growth; the classical shape, own size plus a
constant, is not reached (the exact room is `size n + 2 * size s + 1 ≤ n`).
```

New

```text
**Under a member universal for `word'`, a certifier sound under it is silent from
`4 * size s + 3` onward.** Its room condition is `size n + 2 * size s + 1 ≤ n`.
For the sharper closed threshold under a member universal for `word''` and a certifier
sound under that member, see `Becoming.DescriptionPairing.chaitin_limit_word''`.
```

### experiments/integrated-correction/general-framework/generative-basis/lean/description-complexity/KolmogorovCodes.lean

Old

```text
* **Universal members for both of the core's pairings** (`exists_universal_of`): for any pairing
  that is primitive recursive and one to one, some code decodes a word by unbounded search and
  runs the code it names (`Code.eval_part`, `Partrec.rfind`, `Code.exists_code`). Instances:
  `exists_universal_word` (`word`, `word_inj`) and `exists_universal_word'` (the self-delimiting
  `word'`, through `primrec_size` for the core's `size` and `word'_inj`).
```

New

```text
* **Universal members for primitive recursive, jointly injective pairings**
  (`exists_universal_of`): for any such pairing a code simulates each indexed code on its
  paired inputs. The instances here use `word` and `word'` from `DescriptionComplexity`.
  `KolmogorovPairing` instantiates the same construction for `DescriptionPairing.word''`.
```

### experiments/integrated-correction/general-framework/generative-basis/lean/description-complexity/KolmogorovCodes.lean

Old

```text
* `chaitin_K`, `chaitin_K_word`, `chaitin_K_word'`: the core's `chaitin_limit`, read here: a member
  `s` that on input `n` outputs only values `x` with `n < K x` outputs nothing on any
  `n ≥ 2 * o s + 1`; under `word'` from `4 * size s + 3` on, linear in the bit length of `s`.
```

New

```text
* For a code `U` universal for a pairing with overhead `o`, if all outputs `x` of `s` on
  input `t` have `t < K x` under `U`, then `s` is silent from `2 * o s + 1` onward
  (`chaitin_K`), and from `4 * size s + 3` for a code universal under `word'`.
  For any code universal under `word''` with the same output condition relative to it,
  `KolmogorovPairing` gives the threshold `H + size H + 1`,
  where `H = size s + 2 * size (size s) + 1`.
```

### experiments/integrated-correction/general-framework/generative-basis/lean/description-complexity/KolmogorovCodes.lean

Old

```text
`Universal` is relative to the pairing `pair` (`word` or `word'`), and the
overhead of a code is counted in its Mathlib `Denumerable` number (for `word'`, in that number's
bit length): one reasonable measure of a code's size, not a canonical one.
```

New

```text
`Universal` is relative to the chosen pairing. This file uses `word` and `word'`.
`KolmogorovPairing` uses the same least-description definition with a code universal
under `word''`. For the length-first pairing the overhead bound uses the bit length of
the index in Mathlib's `Denumerable` numbering.
```

### experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ShortDescriptions.lean

Old

```text
In the core it builds a universal member only for a small toy
family under the pairing `word` (`toy_universal`), none for a family that runs every computable
function, and no fuelled decoder for the pairing `word'`. Outside the core, `KolmogorovCodes`
discharges the premise for Mathlib's partial recursive codes under `word'`
(`exists_universal_word'`), whose overhead is `2 * size e + 1` (the core's `word'_overhead`), with
the three standard axioms.
```

New

```text
In the core `Becoming.DescriptionComplexity` constructs a universal member for its toy family
under `word`. Its decoder handles `word`. The total decoders in `Becoming.DescriptionPairing`
recover both inputs of every encoding under `word'` and `word''`. Outside the core,
`KolmogorovCodes` and `KolmogorovPairing` prove that Mathlib's partial recursive codes
admit universal members under `word'` and `word''`, respectively.
```
