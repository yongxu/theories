# MP6 halt · Stage 1b

**The family has an interpreter written in the family.** For every member number `e`, input `w` and output `y`, `universalIndex` computes `y` on `word'' e w` iff `e` computes `y` on `w`. The index searches finite evaluation tables: every successful entry comes from a run at the same fuel, and at each fixed fuel and query every sufficiently wide table agrees with the evaluator. No member decides the interpreter’s halting, the interpreter diverges on `word'' succAfter succAfter`, and no total table selects outputs on all paired inputs. Every certifier sound for this interpreter is silent from its stated index-overhead threshold onward.

## Theorems

In the tables, `(e,w)` denotes the encoded word when used as an input. The last column gives direct project theorem calls, including calls within the lane. A dash means definitions and Lean core reasoning suffice. A binary decider outputs 0 or 1 on every input and outputs 1 exactly where its predicate holds.

### Becoming.HaltingGap

| Theorem | Statement | Calls |
|---|---|---|
| `halts_gap` | In every family, no member halts exactly where the diagonal fails to halt. | `Kernel.Diagonal.claims_gap` |
| `no_zero_set_of_unhalted` | If each member’s zero set is a member’s halting set, no zero set equals the complement of diagonal halting. | `halts_gap` |
| `no_halting_decider` | Under that gate premise and fuel monotonicity, no member decides diagonal halting. | `no_zero_set_of_unhalted`, `computes_unique` |
| `no_universal_halting_decider` | With the gate, fuel monotonicity, universality under the pairing and diagonal precomposition, no member decides halting of the universal member. | `no_halting_decider` |
| `succ_moves` | Every natural differs from its successor. | `Naturals.succ_ne_self` |
| `universal_no_total_table` | Suppose outputs persist, `U` reproduces every member output on paired inputs, and `g(x)` gives `y+1` whenever `U(x,x)` gives `y`. No total table chooses an output of `U(e,w)` for every pair. | `Kernel.Diagonal.gap_unsaid`, `succ_moves`, `computes_unique` |
| `universal_diverges_at` | Under those same three premises, `U` has no output on the pair `(g,g)`. | `succ_moves`, `computes_unique` |
| `gate_needed` | The family returning the member index is fuel-monotone, member 1 decides diagonal halting, and the gate fails. | — |
| `succ_after_needed` | The constant-zero family is fuel-monotone. Under any pairing member 0 is universal, halts everywhere and has a total table. The successor-after premise fails. | — |

### Becoming.SchemeFamily

| Theorem | Statement | Calls |
|---|---|---|
| `readIdx_mk` | For `t < 16`, decoding `mk t a b` recovers `(t,a,b)`. | `readBlock_pack`, `readWord''_word''` |
| `bind_keeps` | If a first computation and all its continuations preserve returned values under replacement, their bind does too. | `ListTests.bind_eq_some` |
| `tagStep_keeps` | Replacing inner calls by calls preserving every returned value preserves each tag-step output. | `bind_keeps` |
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

| Theorem | Statement | Calls |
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
| `unrecognized_diverges` | If the decoded tag of `e` is 9 or at least 15, the interpreter has no output on `(e,w)` for any `w`. | `scheme_universal`, `none_ne_some`, `le_dest` |
| `scheme_succ_after` | If the interpreter gives `y` on `(x,x)`, `succAfter` gives `y+1` on `x`. | `computes_comp`, `computes_on_diagonal`, `computes_succ` |
| `scheme_universal_halting_undecided` | No family member decides halting of the interpreter. | `no_universal_halting_decider`, `scheme_mono`, `scheme_gate`, `scheme_universal`, `scheme_diagonal` |
| `scheme_universal_diverges` | The interpreter has no output on `word'' succAfter succAfter`. | `universal_diverges_at`, `scheme_mono`, `scheme_universal`, `scheme_succ_after` |
| `scheme_universal_no_total_table` | No total numerical function selects an interpreter output on every paired member and input. | `universal_no_total_table`, `scheme_mono`, `scheme_universal`, `scheme_succ_after` |
| `scheme_chaitin_limit` | A sound certifier `s` has no output at any `n ≥ h + size h + 1`, for `h = size s + 2 * size (size s) + 1`. | `DescriptionPairing.chaitin_limit_word''`, `scheme_universal` |

## Last guarded build

**Passed**, exit 0, `unclean: []`, empty standard error. All **80 theorems** and all **156 source declarations** are covered by the three module audits.

| Lean file | Theorems | Declarations | `with_axioms` | SHA-256 |
|---|---:|---:|---|---|
| `HaltingGap.lean` | 9 | 13 | `{}` | `ee175a5d8344c2c12d22862cbabd0148dc18f7c362961ee760daa89faa63760c` |
| `SchemeFamily.lean` | 32 | 62 | `{}` | `38b13ca470944be9dfd46737fbb473339f8ced473595c31b88c31a0e586f9aac` |
| `SchemeUniversal.lean` | 39 | 81 | `{}` | `908259e939bd354f84ca3d4fddab1713b88b63016d7015d31d135ea88079f5f9` |

## Targets

- **A — Proved.** Tag 9 is unrecognized. The five added tags are total operations on numbers: predecessor, selection between supplied values, low and high block projections, and truncated subtraction. Each has a computation iff. The retained stage-1 theorem statements match the fallback, with the requested update to the index examples.
- **B — Proved for every natural index.** The alternative route uses primitive recursion to build finite tables and unbounded search over encoded width–fuel pairs. Every lookup reads a previously built numerical cell. The two directions are witnessed by `answer_sound` and `answer_settles`. The theorem `unrecognized_diverges` explicitly covers invalid tags.
- **C — Proved.** The successor-after witness, halting undecidability, exhibited divergence and absence of a total output table use the assembled interpreter. The silence theorem has soundness as its only assumption on the certifier.

## Stock found

The stock supplies the diagonal gaps, fuel persistence and output uniqueness, the `word''` decoder, and the conditional certifier bound. The stage-1 closure iffs supply the compiler’s pairing, composition, primitive recursion and final search. The stock sweep found no core interpreter theorem for this family without a reflection primitive.

## What stays open

Equivalence with Mathlib’s partial recursive functions remains unproved in both directions. This stage establishes neither Rice’s theorem nor the recursion theorem and gives no running-time bound.
