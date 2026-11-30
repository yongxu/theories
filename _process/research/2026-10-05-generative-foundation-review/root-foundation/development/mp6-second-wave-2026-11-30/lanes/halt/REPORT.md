# MP6 halt · Consolidated lane report

Under universality and diagonal precomposition, a member halts exactly where the input halts on itself, and the kernel’s diagonal gap shows that no member of any numbered family realizes the complement as its halting set. In the core family the witness is the interpreter precomposed with the diagonal word, and for every Mathlib code universal under `word''` it is that code’s diagonal precomposition. The core interpreter is built from the family’s own indices and simulates every member on paired inputs in both directions, while `tagStep_local` proves that a single tag step can depend on inner calls only at its children and itself. In both families persistence and the zero gate rule out a binary decider for diagonal halting, and diagonal precomposition rules out a decider for the halting of a member universal under `word''` (for Mathlib codes, definedness of `c.eval (encode c)` is also a noncomputable predicate of `c`). The successor-after construction exhibits a divergence word and rules out a total output table for each such universal member, and a certifier sound for the core interpreter is silent from the stated index-overhead threshold onward.

## Theorems

Each row gives the statement and its direct proof calls. A dash means the proof uses definitions and Lean core reasoning. When a pair appears as an input, it denotes the corresponding encoded word. A binary decider is an everywhere-defined function to {0, 1} whose ones pick out the predicate.

### Becoming.HaltingGap

| Theorem | Statement | Direct proof calls |
|---|---|---|
| `halts_gap` | In every family, no member halts exactly where the diagonal fails to halt. | `Kernel.Diagonal.claims_gap` |
| `halts_diagonal_precomp_iff` | If U is universal and g reproduces its outputs on diagonal words, g halts on x iff x halts on itself. | The two given computation equivalences |
| `diagonal_halting_is_halting_set` | Under universality and diagonal precomposition, some member halts exactly on the diagonal halting set. | `halts_diagonal_precomp_iff` |
| `diagonal_halting_boundary` | Under those two premises, the diagonal halting set is a member’s halting set and its complement is the halting set of no member. | `diagonal_halting_is_halting_set`, `halts_gap` |
| `no_zero_set_of_unhalted_at` | If a member’s zero set is some member’s halting set, that zero set cannot be the complement of diagonal halting. | `halts_gap` |
| `no_zero_set_of_unhalted` | If each member’s zero set is a member’s halting set, no zero set equals the complement of diagonal halting. | `no_zero_set_of_unhalted_at` |
| `no_halting_decider` | Under that gate premise and fuel monotonicity, no member decides diagonal halting. | `no_zero_set_of_unhalted`, `computes_unique` |
| `no_universal_halting_decider` | With the gate, fuel monotonicity, universality under the pairing and diagonal precomposition, no member decides halting of the universal member. | `no_halting_decider` |
| `succ_moves` | Every natural differs from its successor. | `Naturals.succ_ne_self` |
| `universal_no_total_table` | Suppose outputs persist, `U` reproduces every member output on paired inputs, and `g(x)` gives `y+1` whenever `U(x,x)` gives `y`. No total table chooses an output of `U(e,w)` for every pair. | `Kernel.Diagonal.gap_unsaid`, `succ_moves`, `computes_unique` |
| `universal_diverges_at` | Under those same three premises, `U` has no output on the pair `(g,g)`. | `succ_moves`, `computes_unique` |
| `gate_needed` | The family returning its index is fuel-monotone and every diagonal halts. Member 1 decides diagonal halting, its empty zero set equals the diagonal complement, and the gate fails. | — |
| `succ_after_needed` | The constant-zero family is fuel-monotone. Under any pairing member 0 is universal, halts everywhere and has a total table. The successor-after premise fails. | — |

### Becoming.SchemeFamily

| Theorem | Statement | Direct proof calls |
|---|---|---|
| `readIdx_mk` | For `t < 16`, decoding `mk t a b` recovers `(t,a,b)`. | `readBlock_pack`, `readWord''_word''` |
| `bind_keeps` | If a first computation and all its continuations preserve returned values under replacement, their bind does too. | `ListTests.bind_eq_some` |
| `tagStep_keeps_local` | If inner calls preserve returned values at both children and the member itself, every returned tag-step value is preserved. | `bind_keeps` |
| `tagStep_local` | Agreement of inner calls on all inputs at the two children and the member itself suffices for equality of tag-step results, including missing answers. | `tagStep_keeps_local`, `Option.ext` |
| `tagStep_keeps` | Replacing inner calls by calls preserving every returned value preserves each tag-step output. | `tagStep_keeps_local` |
| `scheme_mono` | Every output at fuel `f` persists at `f+1`. | `tagStep_keeps`, `none_ne_some` |
| `run_mk` | For a tag below 16, a constructed index at fuel `f+1` executes its tag rule with inner fuel `f`. | `readIdx_mk` |
| `computes_mk` | For a tag below 16, a constructed index computes a value iff its tag rule returns it at some inner fuel. | `run_mk`, `none_ne_some` |
| `common_fuel` | Any two witnessed scheme computations admit one fuel witnessing both. | `more_fuel`, `scheme_mono` |
| `constant_iff` | A constant `some v` equals `some y` at some fuel iff `y = v`. | — |
| `computes_zero` | The zero index computes exactly 0. | `computes_mk`, `constant_iff` |
| `computes_succ` | The successor index computes exactly the input plus one. | `computes_mk`, `constant_iff` |
| `computes_id` | The identity index computes exactly the input. | `computes_mk`, `constant_iff` |
| `computes_left` | The left index computes exactly the first decoded component. | `computes_mk`, `constant_iff` |
| `computes_right` | The right index computes exactly the second decoded component. | `computes_mk`, `constant_iff` |
| `computes_pred` | The predecessor index computes exactly the truncated predecessor. | `computes_mk`, `constant_iff` |
| `computes_select` | The selector returns exactly the supplied alternative selected by its decoded zero test. | `computes_mk`, `constant_iff` |
| `computes_low` | The low-block index computes exactly the low four bits. | `computes_mk`, `constant_iff` |
| `computes_high` | The high-block index computes exactly the part above the low four bits. | `computes_mk`, `constant_iff` |
| `computes_sub` | The subtraction index computes exactly the truncated difference of the decoded components. | `computes_mk`, `constant_iff` |
| `computes_pair` | Pairing computes `y` iff both children compute values on the input and their encoded pair equals `y`. | `computes_mk`, `bind_eq_some`, `common_fuel` |
| `computes_comp` | Composition computes `y` iff the inner member computes a value on which the outer member computes `y`. | `computes_mk`, `bind_eq_some`, `common_fuel` |
| `run_search` | At fuel `f+1` on `(x,k)`, an inner zero returns `k`, a successor continues at `(x,k+1)`, and a missing answer propagates. Both calls use fuel `f`. | `run_mk`, `readWord''_word''` |
| `firstZero_of_run` | A search run returning `y` from `k` has `k ≤ y`, a zero test at `y`, and a defined nonzero test at every `k ≤ i < y`, with the same parameter. | `run_search`, `bind_eq_some`, `none_ne_some` |
| `computes_search` | Search computes `y` iff all three preceding conditions hold. | `firstZero_of_run`, `le_dest`, `run_search`, `bind_eq_some`, `common_fuel` |
| `computes_prec` | Primitive recursion computes `y` on `(x,k)` iff the base on `x` and the next `k` steps on `(x,(i,previous))` give successive values ending in `y`. | `computes_mk`, `readWord''_word''`, `bind_eq_some`, `common_fuel` |
| `computes_gate` | The gate computes `y` on `x` iff both are zero. | `computes_pair`, `computes_id`, `computes_zero`, `computes_left`, `readWord''_word''`, `computes_comp`, `computes_search`, `Naturals.succ_ne_zero` |
| `gate_halts_iff` | The gate halts exactly at zero. | `computes_gate` |
| `scheme_gate` | For every member `d`, composing the gate after `d` realizes its zero set as a halting set. | `computes_comp`, `gate_halts_iff`, `computes_gate` |
| `computes_diagWord` | The diagonal-word member computes exactly `word'' x x` on `x`. | `computes_pair`, `computes_id` |
| `computes_on_diagonal` | A member precomposed with the diagonal-word member computes exactly its outputs on the diagonal word. | `computes_comp`, `computes_diagWord` |
| `scheme_diagonal` | Every member admits diagonal precomposition under `word''`. | `computes_on_diagonal` |
| `scheme_halting_undecided` | No member decides diagonal halting. | `no_halting_decider`, `scheme_mono`, `scheme_gate` |
| `index_examples` | Fourteen specified evaluations, one per recognized tag, return their stated values at the stated fuel. | Fourteen proofs by `rfl` |

### Becoming.SchemeUniversal

| Theorem | Statement | Direct proof calls |
|---|---|---|
| `compile_val` | If the lookup builder implements the given table at an input for every query program, a compiled finite expression has its denoted value there. | Structural induction |
| `pack_unpack` | Re-encoding a decoded optional-answer code preserves the code. | — |
| `dispatch_val` | Tag dispatch evaluates the selected listed alternative, or zero beyond the list. | Structural induction |
| `oracle_word` | At `(e,w)`, the encoded oracle gives the code of the supplied inner function’s answer at `e,w`. | `readWord''_word''` |
| `rules_oracle` | If a table encodes the inner calls on every paired word, each expression branch gives the encoded result of its tag rule. | — |
| `layer_oracle` | Under the same table premise, the whole expression computes one encoded scheme step on the decoded query. | `dispatch_val`, `rules_oracle` |
| `drop_cons` | Dropping `k+1` links from an encoded head and tail equals dropping `k` from the tail. | `readWord''_word''` |
| `tabulate_offset` | In a reversed tabulation of width `q+1+d`, the entry at offset `d` is the supplied value at `q`. | `readWord''_word''`, `drop_cons` |
| `cell_inside` | Lookup below the width of a tabulation returns its supplied value. | `le_dest`, `Naturals.add_sub_cancel_left`, `tabulate_offset` |
| `cell_outside` | Lookup at or above the width gives the missing-answer code on any table. | `sub_eq_zero_of_le` |
| `answer_zero` | Every query has a missing answer before the first round. | `cell_inside`, `cell_outside` |
| `answer_succ` | Below the width, a next-round answer equals the local rule evaluated on preceding answers. | `cell_inside` |
| `fold_agrees` | If a numerical sequence matches a fold at its base and each indexed step, the fold returns the sequence entry at every count. | Structural induction |
| `minus_val` | The subtraction program subtracts its second program value from its first with truncation. | `readWord''_word''` |
| `previous_val` | On an encoded primitive-recursion step input, the previous-result projection recovers that result. | `readWord''_word''` |
| `drop_val` | The drop program follows the specified number of right links from the supplied table. | `fold_agrees`, `previous_val` |
| `cell_val` | The compiled cell reader implements bounded numerical lookup for every width, table and query supplied by total programs. | `minus_val`, `drop_val` |
| `appendCell_val` | At an encoded fold input the builder prepends the local-rule result for that query and preceding table. | `readWord''_word''`, `compile_val`, `cell_val`, `previous_val` |
| `round_val` | The round program tabulates the local rule on all queries below the supplied width. | `readWord''_word''`, `previous_val`, `fold_agrees`, `appendCell_val` |
| `blank_val` | The initialization program produces the width-sized zero-round table. | `fold_agrees`, `previous_val` |
| `tables_val` | The table program constructs the specified table at every computed width and round count. | `fold_agrees`, `blank_val`, `round_val` |
| `pack_hit` | An optional answer has code `y+1` iff it is `some y`. | — |
| `answer_sound` | A table answer `y+1` on `(e,w)` at any width and fuel implies that `e` returns `y` on `w` at that same fuel. | `answer_zero`, `cell_outside`, `pack_unpack`, `layer_oracle`, `answer_succ`, `pack_hit`, `oracle_word`, `tagStep_keeps` |
| `term_settles` | If each fixed query eventually agrees with a limiting table, each finite expression at a fixed input eventually agrees too, including expressions with data-dependent queries. | Structural induction |
| `answer_settles` | For each fixed fuel and query, every sufficiently wide table agrees with the evaluator on the decoded query, including missing answers. | `answer_zero`, `term_settles`, `answer_succ`, `layer_oracle`, `oracle_word` |
| `probe_val` | On a query and trial word, the probe reads the answer at the width and fuel decoded from that trial. | `cell_val`, `tables_val`, `readWord''_word''` |
| `probe_iff` | Some trial returns code `y+1` for `(e,w)` iff member `e` computes `y` on `w`. | `probe_val`, `answer_sound`, `answer_settles`, `readWord''_word''`, `oracle_word`, `pack_hit` |
| `program_iff` | An index packaged with a proof that it returns its specified value everywhere computes exactly that value. | `computes_unique`, `scheme_mono` |
| `miss_iff` | The trial test gives zero iff its probe returns a successor code. | `program_iff` |
| `first_of_hit` | If a total test gives zero at a supplied candidate, it has a first zero from zero, with defined nonzero outputs at every earlier candidate. | `program_iff` |
| `firstTrial_iff` | The trial selector computes `i` iff it is the first zero of the missing-answer test for the query. | `computes_comp`, `program_iff`, `computes_search` |
| `universal_graph` | The assembled index computes `y` iff a first successful trial exists and its probe code has predecessor `y`. | `computes_comp`, `computes_pair`, `computes_id`, `firstTrial_iff`, `program_iff` |
| `scheme_universal` | For all `e,w,y`, the interpreter computes `y` on `(e,w)` iff member `e` computes `y` on `w`. | `universal_graph`, `miss_iff`, `probe_iff`, `first_of_hit`, `computes_unique`, `scheme_mono` |
| `scheme_diagonal_halts` | `comp universalIndex diagWord` halts on x iff member x halts on x. | `halts_diagonal_precomp_iff`, `scheme_universal`, `computes_on_diagonal` |
| `scheme_diagonal_boundary` | In `scheme`, diagonal halting is a member’s halting set and its complement is no member’s halting set. | `HaltingGap.diagonal_halting_boundary`, `scheme_universal`, `scheme_diagonal` |
| `unrecognized_diverges` | If the decoded tag of `e` is 9 or at least 15, the interpreter has no output on `(e,w)` for any `w`. | `scheme_universal`, `none_ne_some`, `le_dest` |
| `scheme_succ_after` | If the interpreter gives `y` on `(x,x)`, `succAfter` gives `y+1` on `x`. | `computes_comp`, `computes_on_diagonal`, `computes_succ` |
| `scheme_universal_halting_undecided` | No family member decides halting of the interpreter. | `no_universal_halting_decider`, `scheme_mono`, `scheme_gate`, `scheme_universal`, `scheme_diagonal` |
| `scheme_universal_diverges` | The interpreter has no output on `word'' succAfter succAfter`. | `universal_diverges_at`, `scheme_mono`, `scheme_universal`, `scheme_succ_after` |
| `scheme_universal_no_total_table` | No total numerical function selects an interpreter output on every paired member and input. | `universal_no_total_table`, `scheme_mono`, `scheme_universal`, `scheme_succ_after` |
| `scheme_chaitin_limit` | A sound certifier `s` has no output at any `n ≥ h + size h + 1`, for `h = size s + 2 * size (size s) + 1`. | `DescriptionPairing.chaitin_limit_word''`, `scheme_universal` |

### KolmogorovHalting

| Theorem | Statement | Direct proof calls |
|---|---|---|
| `halts_iff_dom` | Member `e` halts on `x` iff `((ofNat Code e).eval x).Dom`. | `computes_iff_eval`, `Part.dom_iff_mem`, `exists_congr` |
| `codeRun_gate` | For each code number `d`, some code halts exactly where `d` returns zero. | `Partrec.nat_casesOn_right`, `Computable.id`, `Computable.const`, `Partrec.none`, `Partrec.to₂`, `Partrec.nat_iff`, `Nat.Partrec.comp`, `index_partrec`, `every_partrec_has_index`, `Part.mem_bind_iff`, `Part.notMem_none`, `Part.mem_some`, `computes_iff_eval` |
| `exists_diagonal_code` | Some code returns `word'' x x` on every input `x`. | `primrec_word''`, `Primrec₂.comp`, `Primrec.id`, `Primrec.to_comp`, `Computable.partrec`, `Partrec.nat_iff`, `Code.exists_code` |
| `eval_onDiagonal` | On every input `x`, the composed code `onDiagonal d` has the same partial value as code `d` on `word'' x x`. | `exists_diagonal_code.choose_spec`, `Part.bind_some`, the defining equation for `Code.eval` on composition |
| `codeRun_diagonal` | For every `d`, the number of `onDiagonal d` witnesses diagonal precomposition, preserving the full output relation. | `computes_iff_eval`, `Denumerable.ofNat_encode`, `eval_onDiagonal` |
| `codeRun_diagonal_halts` | For every U universal under `word''`, the code numbered `encode (onDiagonal U)` halts on x iff code number x halts on x. | `halts_diagonal_precomp_iff`, `computes_iff_eval`, `Denumerable.ofNat_encode`, `eval_onDiagonal` |
| `codeRun_diagonal_boundary` | For every `U` universal under `word''`, diagonal halting in `codeRun` is a code’s halting set and its complement is no code’s halting set. | `HaltingGap.diagonal_halting_boundary`, `codeRun_diagonal`, the given universality proof |
| `codeRun_succ_after` | For any `U`, if it gives `y` on `word'' x x`, then `succAfter U` gives `y+1` on `x`. | `computes_iff_eval`, `Denumerable.ofNat_encode`, `eval_onDiagonal`, `Part.mem_bind_iff`, `Part.mem_some` |
| `diagonal_halting_undecided` | No code is a binary decider for diagonal halting. | `HaltingGap.no_halting_decider`, `codeRun_mono`, `codeRun_gate` |
| `diagonal_eval_undecided` | No `d : Code` returns 0 or 1 everywhere with `1 ∈ d.eval x` iff `((ofNat Code x).eval x).Dom` for every `x`. | `diagonal_halting_undecided`, `computes_iff_eval`, `Denumerable.ofNat_encode`, `halts_iff_dom` |
| `diagonal_not_computablePred` | `¬ ComputablePred (fun c : Code => (c.eval (encode c)).Dom)`: definedness on a code’s own number is not a computable predicate of the code. | `Computable.encode`, `Computable.comp`, `ComputablePred.decide`, `Computable.ofNat`, `Computable.partrec`, `Partrec.nat_iff`, `Code.exists_code`, `diagonal_eval_undecided`, `encode_ofNat` |
| `universal_halting_undecided` | For every `U` universal under `word''`, no code decides halting of `U`. | `HaltingGap.no_universal_halting_decider`, `codeRun_mono`, `codeRun_gate`, `codeRun_diagonal` |
| `universal_diverges` | Every such `U` has no output on `word'' (succAfter U) (succAfter U)`. | `HaltingGap.universal_diverges_at`, `codeRun_mono`, `codeRun_succ_after`, the forward simulation supplied by universality |
| `universal_no_table` | For every such `U`, no total `T : ℕ → ℕ → ℕ` selects an output of `U` on `word'' e w` for every `e,w`. | `HaltingGap.universal_no_total_table`, `codeRun_mono`, `codeRun_succ_after`, the forward simulation supplied by universality |
| `exists_universal_halting_gap` | Some `U` is universal under `word''`, diverges on `word'' (succAfter U) (succAfter U)`, has no total output table on paired inputs, and has no code deciding its halting. | `KolmogorovPairing.exists_universal_word''`, `universal_diverges`, `universal_no_table`, `universal_halting_undecided` |

## Last guarded builds

The joint core build exited 0 with `unclean: []` and empty standard error. It reused `HaltingGap` and its audit and ran `SchemeFamily`, `SchemeUniversal` and their audits. The Mathlib dependency chain then rebuilt both stock objects with exit 0. The file compiled with warnings as errors (exit 0), and the final axiom audit exited 0.

| Module | Theorems | Core declarations / Mathlib constants | Core `with_axioms` / Mathlib axioms | SHA-256 |
|---|---:|---:|---|---|
| [Becoming.HaltingGap](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/HaltingGap.lean) | 13 | 17 | `{}` | `7702554aa5c76226616c947f8b1f8ca5450b0bba59ffecce1d0183ce420dba6d` |
| [Becoming.SchemeFamily](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SchemeFamily.lean) | 34 | 64 | `{}` | `8cc38ac2f5c14ad71e243ff7ab2513458af20b2ad2ee1eab94ee8883155b4cdf` |
| [Becoming.SchemeUniversal](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SchemeUniversal.lean) | 41 | 83 | `{}` | `b9877730182cac845f33a578234b4e6106bcf07e6b87564bca9d1d53b2e0dff0` |
| [KolmogorovHalting](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/description-complexity/KolmogorovHalting.lean) | 15 | 21 | `Quot.sound`, `Classical.choice`, `propext` | `3618c7d4915be2f3e8cc9f973e5fb350d6a8c9c2755fa63b916c56e5a532ebfd` |

The core has 88 theorems across 164 audited declarations. Mathlib has 15 theorems across 21 constants. The lane has 103 theorems in total.

## Frozen targets

### Stage 1

| Target | Verdict |
|---:|---|
| 1 | Defined `Halts` by existence of a finite-fuel output. |
| 2 | Proved the complement obstruction without premises by `Kernel.Diagonal.claims_gap`. Under universality and diagonal precomposition, the positive half now gives the sharp boundary. |
| 3 | Proved the zero-gate obstruction. The per-member proof requires a gate only for that member. |
| 4 | Proved diagonal binary undecidability with the gate and fuel monotonicity. |
| 5 | Proved binary undecidability for the universal member with those premises, universality and diagonal precomposition. |
| 6 | Proved that successor moves every natural under equality. |
| 7 | Proved the table obstruction through `gap_unsaid succ_moves`, assuming persistent outputs, the one-way lift and the successor-after member. |
| 8 | Proved divergence on `pair g g` under those same three premises. |
| 9 | Proved both walls. The missing-gate example also identifies the empty zero set of member 1 as the complement of diagonal halting. |
| 10 | Defined the numbered evaluator by structural recursion on fuel and proved output persistence. |
| 11 | Proved for the primitive in stage 1. Stage 1b replaced it with the assembled `universalIndex` and proved universality under the same pairing. |
| 12 | Proved all computation iffs, including search and primitive recursion on encoded `word'' x k`. Search includes defined nonzero outputs at every preceding candidate. |
| 13 | Proved the gate graph and diagonal precomposition. The successor-after witness now uses the assembled interpreter in place of stage 1’s primitive. |
| 14 | Proved both undecidability instances, exhibited divergence and the certifier bound. The instances that used the primitive now use stage 1b’s interpreter. |

### Stage 1b

| Target | Verdict |
|---|---|
| A | Removed the reflection tag. Five added tags perform total numerical operations, each with a computation iff. The one-way preservation law and the equality law prove locality at the two children and the member itself. The docstring of `tagStep_local` marks the comparison with the former tag 9 as an argument about the earlier design. |
| B | Proved `Universal scheme universalIndex word''` for every member number by finite-table construction and unbounded search. Every successful table entry is sound at its fuel, and every fixed query agrees with the evaluator at that fuel for all sufficiently large widths. The interpreter diverges on unrecognized tags. |
| C | Constructed the successor-after member and proved the interpreter’s halting undecidability, divergence on its exhibited word, absence of a total output table and the silence bound for every certifier sound under `universalIndex`. Diagonal precomposition of that same interpreter supplies the positive halting-set witness. The joined boundary also states that no member has the complement as its halting set. |

### Stage 2

| Target | Verdict |
|---:|---|
| 1 | Proved the zero gate for `codeRun` by applying a partial zero test after the given code. |
| 2 | Proved diagonal precomposition under `word''` using a fixed code computing the diagonal word. |
| 3 | Constructed the successor-after code for any code number U. Universality is needed only for its applications. The construction uses one noncomputably chosen diagonal-pairing code. |
| 4 | Instantiated all four core obstructions, including a named divergence word for every `U` universal under `word''`. Diagonal undecidability holds in evaluation semantics and as a `¬ ComputablePred` statement over codes. For each such `U`, `encode (onDiagonal U)` realizes diagonal halting, whose complement is no code’s halting set. Some universal code satisfies divergence, the table obstruction and the decider obstruction together. |
| 5 | The header identifies Rice’s theorem as the proof route for Mathlib’s fixed-input `ComputablePred.halting_problem` and the core diagonal as the route for the present result. The comparison is limited to `Mathlib/Computability/Halting.lean` as read. The header explains that the divergence word for `U` universal under `word''` uses a code for `x ↦ word'' x x` chosen through `Code.exists_code`. Both `onDiagonal` and `succAfter` are noncomputable. |

## Stock found

`Kernel.Diagonal` supplies both the predicate gap and the moving-map gap. `DescriptionComplexity` supplies fuel persistence lemmas, uniqueness of outputs and the toy family with a primitive universal member under `word`. `DescriptionPairing` supplies the decoders and the conditional certifier bound under `word''`. The new core interpreter discharges that universality premise for its own family. On the Mathlib side, `KolmogorovCodes` already relates `codeRun` to `Code.eval` and realizes partial recursive functions as codes. The proof of `exists_universal_halting_gap` takes its witness from `KolmogorovPairing.exists_universal_word''`. The direct import `Mathlib.Computability.RE` supplies `ComputablePred` and `ComputablePred.decide` for the diagonal predicate proof.

## What stays unproved

Equivalence between the core family `scheme` and Mathlib’s partial recursive functions remains open in both directions. The lane gives no running-time bound and does not prove Rice’s theorem or the recursion theorem. The two walls establish the necessity of the gate and the successor-after member in their respective results. They do not establish necessity of fuel monotonicity or the one-way lift. The choice observation in the divergence docstring is a reading.
