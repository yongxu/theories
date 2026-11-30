# MP6 halt · Stage 2

**No Mathlib partial recursive code decides whether the code numbered by its input halts on that input.** The proof applies the core’s diagonal obstruction after showing that every code’s zero set is a code’s halting set and that codes admit diagonal precomposition under `word''`. For every code `U` universal under `word''`, no code decides its halting, `U` diverges on `word'' (succAfter U) (succAfter U)`, and no total numerical table selects an output of `U` on every paired input. The stock theorem `KolmogorovPairing.exists_universal_word''` supplies a code satisfying the universality premise.

## Theorems

All eleven theorems are in the `KolmogorovHalting` namespace. A binary decider returns 0 or 1 on every input and returns 1 exactly where the predicate holds.

| Theorem | Statement | Direct theorem calls |
|---|---|---|
| `halts_iff_dom` | Member `e` halts on `x` iff `((ofNat Code e).eval x).Dom`. | `computes_iff_eval`, `Part.dom_iff_mem`, `exists_congr` |
| `codeRun_gate` | For each code number `d`, some code halts exactly where `d` returns zero. | `Partrec.nat_casesOn_right`, `Computable.id`, `Computable.const`, `Partrec.none`, `Partrec.to₂`, `Partrec.nat_iff`, `Nat.Partrec.comp`, `index_partrec`, `every_partrec_has_index`, `Part.mem_bind_iff`, `Part.notMem_none`, `Part.mem_some`, `computes_iff_eval` |
| `exists_diagonal_code` | Some code returns `word'' x x` on every input `x`. | `primrec_word''`, `Primrec₂.comp`, `Primrec.id`, `Primrec.to_comp`, `Computable.partrec`, `Partrec.nat_iff`, `Code.exists_code` |
| `eval_onDiagonal` | On every input `x`, the composed code `onDiagonal d` has the same partial value as code `d` on `word'' x x`. | `exists_diagonal_code.choose_spec`, `Part.bind_some`, the defining equation for `Code.eval` on composition |
| `codeRun_diagonal` | For every `d`, the number of `onDiagonal d` witnesses diagonal precomposition, preserving the full output relation. | `computes_iff_eval`, `Denumerable.ofNat_encode`, `eval_onDiagonal` |
| `codeRun_succ_after` | For any `U`, if it gives `y` on `word'' x x`, then `succAfter U` gives `y+1` on `x`. | `computes_iff_eval`, `Denumerable.ofNat_encode`, `eval_onDiagonal`, `Part.mem_bind_iff`, `Part.mem_some` |
| `diagonal_halting_undecided` | No code is a binary decider for diagonal halting. | `HaltingGap.no_halting_decider`, `codeRun_mono`, `codeRun_gate` |
| `diagonal_eval_undecided` | No `d : Code` returns 0 or 1 everywhere with `1 ∈ d.eval x` iff `((ofNat Code x).eval x).Dom` for every `x`. | `diagonal_halting_undecided`, `computes_iff_eval`, `Denumerable.ofNat_encode`, `halts_iff_dom` |
| `universal_halting_undecided` | For every `U` universal under `word''`, no code decides halting of `U`. | `HaltingGap.no_universal_halting_decider`, `codeRun_mono`, `codeRun_gate`, `codeRun_diagonal` |
| `universal_diverges` | Every such `U` has no output on `word'' (succAfter U) (succAfter U)`. | `HaltingGap.universal_diverges_at`, `codeRun_mono`, `codeRun_succ_after`, the forward simulation supplied by universality |
| `universal_no_table` | For every such `U`, no total `T : ℕ → ℕ → ℕ` selects an output of `U` on `word'' e w` for every `e,w`. | `HaltingGap.universal_no_total_table`, `codeRun_mono`, `codeRun_succ_after`, the forward simulation supplied by universality |

## Last guarded build

**Passed.** The dependency chain compiled both stock modules with exit 0. The final file build passed with warnings treated as errors. The axiom audit exited 0 and reported **17 constants, 11 theorems**, and exactly `Quot.sound`, `Classical.choice`, and `propext`.

[KolmogorovHalting.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/description-complexity/KolmogorovHalting.lean) · SHA-256 `4611ce73a421b5ca79818f4e89e166c292320c2b14adbd0739aa85cf70541f47`

## Targets

1. **Proved.** The gate runs the given code, returns zero if its output is zero, and diverges on a successor.
2. **Proved.** Composing with a fixed code for `x ↦ word'' x x` realizes diagonal precomposition.
3. **Pushed further.** The successor-after construction works for every code number, without a universality premise. Its definition uses one noncomputably chosen code for diagonal pairing. With that code fixed, the exhibited word is the stated expression in `U`.
4. **Proved.** Each of the four instances calls its corresponding `HaltingGap` theorem. The diagonal result also has a statement entirely in Mathlib’s `Code.eval` and `Part.Dom` vocabulary.
5. **Completed.** The header distinguishes Mathlib’s fixed-input `ComputablePred.halting_problem`, proved through Rice’s theorem, from this diagonal result over code numbers. The source comparison is limited to `Mathlib/Computability/Halting.lean` as read.

## Stock and remaining scope

The stock already identifies `codeRun` outputs with `Code.eval`, supplies indices for partial recursive functions through `Code.exists_code`, and proves existence of a universal code under `word''`. The three core Lean files retain their stage-1b hashes. Equivalence between the core family `scheme` and Mathlib’s partial recursive functions remains unproved in both directions.
