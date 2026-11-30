# Lane halt: independent read 2 (the final three modules: the universal member without a primitive)
*AI-written, 30 November 2026. The same Opus reader as read 1; it did not write the Lean. It built nothing and changed no repository file.*

**Files read**, all three hashes matching the ones sent:
- `overlay/Becoming/HaltingGap.lean` (`ee175a5d…`), 130 lines, in full.
- `overlay/Becoming/SchemeFamily.lean` (`38b13ca4…`), 446 lines, in full, and diffed against `variantA/Becoming/SchemeFamily.lean`.
- `overlay/Becoming/SchemeUniversal.lean` (`908259e9…`), 704 lines, in full.
- `STAGE-1B.md`, `REPORT-1B.md` and `build.json`.

### Findings

1. **The positive half is still missing (read 1, finding 3), and now matters more.** `HaltingGap` and `SchemeUniversal`. Kind: stops-short. Severity: medium.
   - Under `Universal run U pair` and `DiagonalPrecomp run pair`, the diagonal halting set is a halting set: `∃ g, ∀ x, Halts run g x ↔ Halts run x x`, with `g` the diagonal precomposition of `U`.
   - In `scheme` the member is `comp universalIndex diagWord`, through `computes_on_diagonal` and `scheme_universal`. It is now built without a primitive.
   - Without this half, the lane says only what is *not* a halting set. With it, the lane states the sharp boundary: the diagonal halting set is a member's halting set, and its complement is no member's (`halts_gap`).
   - Fix: a general theorem in `HaltingGap`, its `scheme` instance in `SchemeUniversal`, and a header sentence. About ten lines.

2. **`Decides` is called "a decision" without the premise that makes it one.** `HaltingGap.Decides`, line 26. Kind: hidden-premise. Severity: low.
   - The docstring: "A decision gives zero or one on every input and gives one exactly where the predicate holds".
   - Without `FuelMonotone`, a member meeting `Decides` may compute both `0` and `1` on one input. It is a 0/1 decision only with persistent outputs. Every theorem using it does take `mono`, so nothing false is stated.
   - Fix: add "with persistent outputs (`FuelMonotone`) it is a function to `{0, 1}`".

3. **The `halts_gap` docstring does not say that it is the kernel's `claims_gap` at `Halts run`, and that it uses no property of halting** (read 1, findings 1 and 2, taken only in part). `HaltingGap.halts_gap`, line 35. Kind: trivial-or-repacking (unsaid). Severity: low.
   - The docstring: "For any family, no member halts exactly where the diagonal fails to halt."
   - Fix: "This is `Kernel.Diagonal.claims_gap` at `ψ := Halts run`; it holds for every `Nat → Nat → Prop`."

4. **The walls' docstrings do not say which premise of which theorem they show needed.** `gate_needed` and `succ_after_needed`. Kind: other. Severity: low.
   - `gate_needed` ends "and the zero gate fails". It does not say that this shows the gate cannot be dropped from `no_halting_decider`. Nor does it say that the same family also refutes target 3 without a gate: member 1 never outputs 0, and every diagonal halts.
   - `succ_after_needed` does not say that it is the wall of `g` in `universal_no_total_table` and `universal_diverges_at`.
   - No wall exists for `FuelMonotone` or `lift`, and nothing says that they are not shown needed (read 1, finding 7, still open).

5. **An unmarked reading remains in `universal_diverges_at`'s docstring** (read 1, finding 5, open). `HaltingGap`, lines 94–95. Kind: docstring-overclaims. Severity: low.
   - The sentence: "whereas assembling such witnesses into a table requires choice in general". Nothing in Lean states it.
   - Fix: mark it as a reading, or write "(not proved here)".
   - The docstring of `universal_no_total_table` also does not say that it follows from `universal_diverges_at` in one step: `table g g` is a halt at `pair g g` (read 1, finding 4, open).

6. **The `HaltingGap` header still covers only targets 2–5** (read 1, finding 8, partly taken). Kind: other (header incomplete). Severity: low.
   - The false last sentence is gone ("the member universal under `word''` is a primitive"). The header is now true.
   - It still says nothing of the table and divergence forms, the walls, or that `halts_gap` is a call of `claims_gap`.

7. **The search and recursion laws hold only on encoded inputs, and the header does not say so** (read 1, finding 9c, open). `SchemeFamily` header, line 9: "Composition, pairing, search and primitive recursion have exact computation laws." Kind: docstring-overclaims (slight). Severity: low.
   - `computes_search` and `computes_prec` are stated only on inputs `word'' x k`. On other inputs the operations are defined, but no law is stated.
   - Fix: "…exact computation laws (search and primitive recursion on inputs `word'' x k`)."
   - Also slight: "The low four bits select a scheme or a total arithmetic operation." Tags 9 and 15 select nothing; `tagStep`'s docstring says so ("Unrecognized tags give no output"). Add "or nothing (tags 9 and 15)".

8. **"No reflection primitive" is a fact about a definition, not a theorem, and is not marked as checked by inspection.** `SchemeFamily` title; `SchemeUniversal` header, line 12. Kind: other. Severity: low.
   - The sentence is true; finding 9 below gives my reading of `tagStep`.
   - No Lean statement carries it, and none could easily: it is a property of the definition's text.
   - Fix: say in the header that it is read off `tagStep`. In `tagStep`, `rest` is called only at the decoded children `a`, `b` and the member `e` itself, never at an index computed from the input `w`, and tag 9 gives `none`.

9. **`FirstZero`'s docstring does not say that the endpoint is the least zero.** `SchemeFamily.FirstZero`, line 270 (read 1, finding 10, taken except for this point). Kind: other. Severity: low.
   - Leastness follows from `scheme_mono` through `computes_unique`. That makes it the μ-operator from `k`, with defined nonzero values below the zero.
   - Fix: one clause.

10. **Two results are missing from the `SchemeUniversal` header.** Kind: other. Severity: low.
    - It lists universality, "Invalid tags yield no answer", the undecided halting and the divergence. It omits `scheme_universal_no_total_table` and `scheme_chaitin_limit`, a certifier sound under `universalIndex`.
    - Fix: one sentence.

11. **The receipt re-ran only `SchemeUniversal`** (read 1, finding 11, same kind). Kind: other (receipt provenance). Severity: low.
    - `build.json` lists `ran: ["Becoming.SchemeUniversal", "BecomingSchemeUniversalAxiomAudit"]`. `HaltingGap` and `SchemeFamily` are reused from an earlier run in the same overlay.
    - It shows `unclean: []` and `with_axioms: {}` for all three, with counts 9/13, 32/62 and 39/81.
    - I counted these declarations in the final files myself, and they match. The `SchemeUniversal` count includes every definition whose `returns` field is proved by tactic (`branch`, `foldProgram`).
    - The receipt carries no hashes. That it is about these bytes rests on `REPORT-1B.md`'s SHA-256 values, which match the files.

### The claim: a member built from the family's own indices is universal under `word''`, and the family has no reflection primitive

**My verdict: the claim holds.**

**No reflection.** I read `tagStep` tag by tag:
- Tags 0–4 and 10–14 return plain total functions of `w`: `0`, `w+1`, `w`, the two halves of `readWord'' w`, `w.pred`, `selectWord w`, the low and high blocks of `readBlock 4 w`, and truncated subtraction.
- Tag 5 calls `rest a w` and `rest b w`. Tag 6 calls `rest b w`, then `rest a v`.
- Tag 7 calls `rest a w`, then `searchNext`, which calls `rest e (word'' x (k+1))`. Here `e` is the member itself.
- Tag 8 calls `recAt`, which calls `rest a x`, `rest e (word'' x k)` and `rest b (…)`.
- Tag 9 and tags from 15 up give `none`.

`a` and `b` are decoded from the member index `e`, never from the input `w`. No tag calls `rest` at an index computed from `w`.

**`universalIndex` is an explicit index, built by `mk`.** It is `comp (chain Op.pred.program probe).idx (pairIndex idIndex firstTrial)`. I followed it down to indices:
- `firstTrial` is `comp (search miss.idx) (both input Op.zero.program).idx`.
- `miss` is `branch probe (chain succ zero) zero`.
- `probe` is `cellP width (tablesP width fuel) (leftP input)`.
- `cellP` is `branch (minusP …) zero (leftP (dropP …))`.
- `dropP` and `tablesP` are each a `foldProgram`, whose index is `comp (prec base.idx step.idx) (both param count).idx`.
- `tablesP` folds `blankP` and `roundP`. `roundP` is a `foldProgram` over `appendCell`. `appendCell` is `both (layer.compile query (cellP …)) previous`.
- `Term.compile` is structural recursion over the finite `layer` term. It maps `unary` to `chain`, `pair` to `both`, `test` to `branch` and `ask` to `cellP`, a read of a numeric table cell. None of these runs a member named by data.
- `branch c a b` is `chain select (both c (both a b))`. The leaves are `zeroIndex`, `succIndex`, `predIndex`, `leftIndex`, `rightIndex`, `lowIndex`, `highIndex`, `selectIndex`, `subIndex` and `idIndex`.

`Program` is a structure. Its `idx` field is definitional, and its `returns` proof is a separate field on which `idx` does not depend. Nothing takes a hypothesis or uses `Classical`, and no index is chosen from an existential.

**`scheme_universal` is right in both directions, for every `e`.**
- **`layer`** decodes the query as `readIdx` does: the tag is `low e`, and the children are `left`/`right` of `high e`. So it covers every number `e`, not only those built by `mk`.
- **`rules_oracle`** matches `tagStep` at every tag: 0–14, and from 15 up (`alternative` beyond the list is `0 = pack none`). Read 5–8 show the binds and the search and recursion branches written as in `tagStep`, including the recursion through `e` itself.
- **`answer_sound`** inducts on the fuel. At width overflow the answer is `0`. Below the width, the oracle `r := unpack ∘ answer width f` gives `schemeStep r e w = some y` through `layer_oracle`. Then `tagStep_keeps`, generic in the tag and so covering search, recursion and unrecognized tags, transfers the answer to `schemeRun f`, with the induction hypothesis as the keeping premise. No tag can turn a missing inner answer into an output, because `tagStep_keeps` proves that every tag is monotone in its inner calls.
- **`answer_settles`** is quantified correctly: for each fixed `f` and `q` there is a bound `b` such that every width `n ≥ b` gives the evaluator's code, a missing answer included at `f = 0`. Its step uses `term_settles`, which handles data-dependent queries correctly. For `.ask a` it first settles the query's value `a.val lim w`, then settles that cell, with bound `i + j`.
- **`probe_iff`, `first_of_hit`, `firstTrial_iff` and `universal_graph`** compose these steps through the iffs `computes_comp`, `computes_pair` and `computes_search`. `first_of_hit` is constructive: a scan by cases on a total program's value.
- **The two directions.** The forward one reads the output at the first successful trial. The backward one finds a first trial and identifies its output with `y` through `computes_unique scheme_mono`.

No step assumes what it proves. The only premise met anywhere is `FuelMonotone scheme`, which is proved.

**`unrecognized_diverges`** is correct. It is a corollary of `scheme_universal` together with `tagStep`'s `none` at tag 9 and from tag 15 up.

**"An interpreter for the family written in the family" is accurate.** `layer` is the family's one-step rule written as a term of the family's own operations. The universal member iterates it over finite tables built by primitive recursion, and searches for a successful width and fuel.

### Read and found sound as stated

**`HaltingGap`.** No statement changed from read 1; only docstrings were added, and the header's last sentence removed. All nine theorems are as in read 1: sound, and calls as stated.

**`SchemeFamily`.** Diffed against `variantA`, the changes are:
- the header;
- the body of `tagStep` (tag 9 now `none`; tags 10–14 added; `none` from 15 up);
- the case split in `tagStep_keeps`'s proof;
- `selfIndex`, the stage-1 `scheme_universal`, `succAfter` and `scheme_succ_after` removed;
- five index definitions, `chooseZero` and `selectWord` added;
- `computes_pred`, `computes_select`, `computes_low`, `computes_high` and `computes_sub` added, each sound;
- `index_examples` now covers the 14 recognized tags; I checked the five new values by hand;
- docstrings added.

Every kept theorem statement is byte-identical. They are now about the changed family, as the stage asked. The 32 theorems are sound as stated.

**`SchemeUniversal`.**
- Programs and compilation: `compile_val`, `pack_unpack`, `dispatch_val`, `oracle_word`, `rules_oracle`, `layer_oracle`.
- Tables: `drop_cons`, `tabulate_offset`, `cell_inside`, `cell_outside`, `answer_zero`, `answer_succ`, `fold_agrees`, `minus_val`, `previous_val`, `drop_val`, `cell_val`, `appendCell_val`, `round_val`, `blank_val`, `tables_val`.
- The two halves and the search: `pack_hit`, `answer_sound`, `term_settles`, `answer_settles`, `probe_val`, `probe_iff`, `program_iff`, `miss_iff`, `first_of_hit`, `firstTrial_iff`, `universal_graph`, `scheme_universal`, `unrecognized_diverges`.
- The instances: `scheme_succ_after`; `scheme_universal_halting_undecided`, a call of `no_universal_halting_decider` with no premise left; `scheme_universal_diverges`, a call of `universal_diverges_at`; `scheme_universal_no_total_table`, a call of `universal_no_total_table`; and `scheme_chaitin_limit`, a call of `chaitin_limit_word''` with `Sound scheme universalIndex s` its only premise.

**What is said, and what is not.**
- No file says "Kleene", "Turing", "normal form" or "computable function"; I checked with a grep.
- Both new headers say that equivalence with Mathlib's partial recursive functions (in either direction), Rice's theorem, the recursion theorem and running time are outside the results.
- The `HaltingGap` header is now true.
- The `REPORT-1B.md` accounts of targets A, B and C are accurate.

**Imports and the ring rule.** `HaltingGap` imports `DescriptionComplexity` and `Kernel.Diagonal`. `SchemeFamily` imports `HaltingGap` and `DescriptionPairing`. `SchemeUniversal` imports `SchemeFamily` only. Read 1 walked the closure: no `INSTANCES` or `APPLICATIONS` module. There is no Mathlib, no `private`, no `sorry` and no `axiom`.

### Read-1 findings: status

| Read 1 | Status in the final files |
|---|---|
| 1. Docstrings in `HaltingGap` | Taken: every definition and theorem has one. The `halts_gap` and wall details are still open (findings 3, 4). |
| 2. `halts_gap` is `claims_gap` with nothing added | Still unsaid (finding 3). |
| 3. The positive half | Open (finding 1). |
| 4. The table form as a corollary of divergence | Open (finding 5). |
| 5. The unmarked reading in `universal_diverges_at` | Open (finding 5). |
| 6. The gate premise used per member | Open. Low; optional. |
| 7. `gate_needed` as wall of target 3; walls for `FuelMonotone` and `lift` | Open (finding 4). |
| 8. The `HaltingGap` header | False sentence removed. Still incomplete (finding 6). |
| 9. The `SchemeFamily` header | (a) and (b) taken otherwise: the sentences moved to `SchemeUniversal`, and `scheme_chaitin_limit` now says "sound for the assembled interpreter". (c) still open (finding 7). |
| 10. Docstrings in `SchemeFamily` | Taken; leastness in `FirstZero` still open (finding 9). |
| 11. The receipt's provenance | Same kind (finding 11). |

### Verdict

**Ready after the listed fixes.** The claim holds as stated, by proof. No finding is a false or unproved statement. The one fix of substance is the positive half (finding 1); the rest are docstring and header sentences.

### Not read

- `build.err` and the `cx-run` logs.
- The overlay's other files, if any.
- The stock bodies beyond those read in read 1.

I did not run Lean. The axiom and compile claims rest on `build.json` (finding 11). My soundness reading of each proof follows its logic; the details of definitional unfolding (`change`, `rfl`) I take as confirmed by that build.

## Confirm of fix pass 1, and the Mathlib-side file

**Files read.** All four hashes match the ones sent:
- `HaltingGap.lean` (`7702554a…`), 180 lines, in full.
- `SchemeFamily.lean` (`38c065f8…`): the header, lines 115–200 (`tagStep_keeps_local`, `tagStep_local`, `tagStep_keeps`), `FirstZero`, and a declaration count. The rest of its body I took as unchanged from read 2 by line count and the receipt; I did not diff it.
- `SchemeUniversal.lean` (`050fb2bc…`): the header, lines 640–718, and the statements of `rules_oracle`, `answer_sound`, `term_settles`, `answer_settles`, `probe_iff` and `universalIndex`, which are unchanged.
- `mathlib/KolmogorovHalting.lean` (`42b4a7ca…`), 118 lines, in full.
- `FIX-1.md`, `STAGE-2.md`, the build section of `REPORT.md`, and `build.json`.
- The stock declarations called on the Mathlib side: `KolmogorovCodes.codeRun`, `codeRun_mono`, `computes_iff_eval`, `index_partrec`, `every_partrec_has_index`, and `KolmogorovPairing.primrec_word''` and `exists_universal_word''`.
- Mathlib's `Computability/Halting.lean`, lines 33–71.

### Read-2 findings: status

| Read 2 | Status |
|---|---|
| 1. Positive half | Taken. `halts_diagonal_precomp_iff`, `diagonal_halting_is_halting_set` and `diagonal_halting_boundary` (premises `Universal run U pair` and `DiagonalPrecomp run pair`; the second conjunct needs neither). This is the sharp boundary: the diagonal halting set is a member's halting set, and its complement is no member's. Instances: `SchemeUniversal.scheme_diagonal_halts` (member `comp universalIndex diagWord`) and `KolmogorovHalting.codeRun_diagonal_halts` (member `encode (onDiagonal U)`, for every `U` universal under `word''`). The joined form is not instantiated at either family (C1). |
| 2. `Decides` | Taken: "With persistent outputs (`FuelMonotone`), uniqueness makes this a function to `{0, 1}`." |
| 3. `halts_gap` docstring | Taken, as asked. |
| 4. Walls | Taken. `gate_needed` gains the conjunct `∀ x, Computes r 1 x 0 ↔ ¬ Halts r x x`; it is true, and it makes the family the wall of `no_zero_set_of_unhalted` too. Both walls name the premise and theorems they bear on. "Its necessity is not established" (persistence) and "No wall establishes the necessity of persistence or the lift" are said. |
| 5. Unmarked reading; table as corollary | Taken: "(a reading, not proved here)", and the one-step derivation from `universal_diverges_at` is stated. |
| 6. `HaltingGap` header | Taken: it covers the positive half, the per-member and gate forms, the decider forms, the table and divergence forms, the two walls, and the call of `claims_gap`. |
| 7. `SchemeFamily` header | Taken: "or nothing (tags 9 and 15)"; the search and recursion laws are scoped to `word'' x k`. |
| 8. No reflection as a theorem | Taken, as `tagStep_local` (see below). |
| 9. `FirstZero` leastness | Taken. |
| 10. `SchemeUniversal` header | Taken: no total table, the certifier sound under `universalIndex` with its threshold, and the positive witness. |
| 11. Receipt | Taken. `build.json`'s `ran` names `HaltingGap`, `SchemeFamily` and `SchemeUniversal` with their audits; `unclean: []`; `with_axioms: {}` for each; counts 13/17, 34/64, 40/82, matching my count. The receipt still carries no hashes; `REPORT.md` gives them, and they match. |

### The new statements

- **`no_zero_set_of_unhalted_at`** takes a gate for the one member `d` only, and is true. `no_zero_set_of_unhalted` kept its statement byte for byte and is now its one-line corollary.
- **`tagStep_keeps_local`**: if `r` keeps into `s` at `a`, `b` and `e` on every input, then every tag step keeps. It holds for every tag:
  - 0–4, 9, 10–14 and from 15 up need nothing;
  - 5 needs `a` and `b`;
  - 6 needs `b`, then `a`;
  - 7 needs `a`, then `e`;
  - 8 needs `a`, or `e` then `b`.

  `tagStep_keeps` is now its corollary, with an unchanged statement.
- **`tagStep_local`**: equality of `r` and `s` at `a`, `b` and `e` on all inputs gives equal tag steps for every `w` and `t`, missing answers included (through `Option.ext`, both directions of `tagStep_keeps_local`). This says what was asked: a step depends on the inner calls only at the member's two children and at the member itself.
  - A tag that ran the member named by its input would fail it. Stage 1's tag 9, `rest (readWord'' w).1 (readWord'' w).2`, fails at `w = word'' c v` with `c ∉ {a, b, e}` and `r`, `s` differing only at `c`.
  - The headers' "no reflection primitive (`tagStep_local`)" is a fair telling. It says no more than the theorem does: inner calls go to indices fixed by the member, never to an index read from the input.

### `KolmogorovHalting.lean`

- **`codeRun_gate`**: for every code `d`, a code halting exactly where `d` gives `0`. The proof composes `d`'s evaluation with the partial function `0 ↦ 0`, `n+1 ↦ none`, and takes an index through `every_partrec_has_index`. It is right.
- **`codeRun_diagonal`**: diagonal precomposition under `word''` through `onDiagonal d := comp (ofNat Code d) exists_diagonal_code.choose`. It is right.
- **`codeRun_succ_after`** holds for every `U`, with no premise. `succAfter U := encode (comp succ (onDiagonal U))`. The noncomputable choice is one code for `x ↦ word'' x x`, taken by `Classical.choose` from `Code.exists_code`. So `onDiagonal` and `succAfter` are `noncomputable def`s, and the "exhibited" word `word'' (succAfter U) (succAfter U)` is a named term, not a computed numeral (C2).
- **The instances** are each a call of the `HaltingGap` theorem with `codeRun_mono`, `codeRun_gate` and `codeRun_diagonal`, and `hU` where needed: `diagonal_halting_undecided` (`no_halting_decider`), `universal_halting_undecided` (`no_universal_halting_decider`), `universal_diverges` (`universal_diverges_at`), `universal_no_table` (`universal_no_total_table`), and `codeRun_diagonal_halts` (`halts_diagonal_precomp_iff`).
- **`diagonal_eval_undecided`** is in Mathlib's own terms: `¬ ∃ d : Code, ∀ x, (0 ∈ d.eval x ∨ 1 ∈ d.eval x) ∧ (1 ∈ d.eval x ↔ ((ofNat Code x).eval x).Dom)`. Since `Code.eval` gives a `Part`, which is single-valued, this is exactly "no code is a total `{0, 1}`-valued decider of diagonal definedness". Every premise is visible, and the proof translates through `computes_iff_eval`, `ofNat_encode` and `halts_iff_dom`. It is right.
- **The header on Mathlib's theorem.** I read Mathlib's file: `ComputablePred.halting_problem (n) : ¬ComputablePred fun c => (eval c n).Dom` is proved by `rice` (line 65), at a fixed input `n`. The header's sentence is accurate, and it claims no more than "We did not find this form in `Mathlib/Computability/Halting.lean` as read". I also saw nothing diagonal in that file.
- **Axioms and keywords.** There is no `private`. The axioms are the three standard ones (`Quot.sound`, `Classical.choice`, `propext`), with 12 theorems and 18 constants, per `REPORT.md` and the run log; I did not see the raw audit output.
- **Header.** The universal code is "supplied" by the stock's `exists_universal_word''`, as the header says; no theorem here uses it for an unconditional instance (C3).

### Confirm findings (all low)

- **C1. The joined boundary is not instantiated.** `SchemeUniversal` and `KolmogorovHalting` headers. Kind: other. Severity: low.
  - Both headers say that no member (no code) realizes the complement. That is `HaltingGap.halts_gap` at `scheme` and at `codeRun`, but no theorem in either file states it.
  - Fix: name `halts_gap` in each header, or add the one-line `diagonal_halting_boundary` instance in each.
- **C2. `KolmogorovHalting` does not say that its words come from a choice.** Header and `universal_diverges`. Kind: other. Severity: low.
  - "a word constructed from its own index and a fixed code for diagonal pairing". The fixed code is chosen by `Classical.choose`, so the word is not computed.
  - Fix: add "(a code chosen through `Code.exists_code`; `onDiagonal` and `succAfter` are noncomputable)".
- **C3. Two further forms are open on the Mathlib side.** Kind: stops-short. Severity: low; optional.
  - A Mathlib reader would look for `¬ ComputablePred fun c : Code => (c.eval (encode c)).Dom`. `diagonal_eval_undecided` has the same content in code form.
  - No unconditional instance is stated, such as `∃ U, Universal codeRun U word'' ∧ ¬ ∃ d, Decides codeRun d (Halts codeRun U)` through `exists_universal_word''`.
  - Either is a few lines; neither is needed for what is claimed.
- **C4. An argument in `tagStep_local`'s docstring is not marked.** Kind: other. Severity: low.
  - The sentence on the former tag 9 ("would violate this equality whenever…") is an argument, not a Lean statement. It is correct.
  - Fix: mark it "(argued, not stated in Lean)".

**Verdict: ready.** The four confirm findings are low, and none is a false or unproved statement. They can ride along with the landing, or be left with the record's `does_not_show` covering C3.

## Final confirm: the last additions, and the assembly's wordings (placed files)

**Files read.** All are the placed files in `W/experiments/integrated-correction/general-framework/generative-basis/lean/`, read at these sha256:

| File | sha256 |
|---|---|
| `becoming/Becoming/HaltingGap.lean` | `7702554aa5c76226616c947f8b1f8ca5450b0bba59ffecce1d0183ce420dba6d` (unchanged from the confirm read) |
| `becoming/Becoming/SchemeFamily.lean` | `8cc38ac2f5c14ad71e243ff7ab2513458af20b2ad2ee1eab94ee8883155b4cdf` |
| `becoming/Becoming/SchemeUniversal.lean` | `3263f88c23f897f53b0728875a4e37903e8fcb3d742bc88ff8d16d5f3697738a` |
| `becoming/Becoming/DescriptionComplexity.lean` | `c6a9183edbd06a7df1b34f6c78e3c91294ba41fa159d9397b6729f0794e67360` |
| `description-complexity/KolmogorovHalting.lean` | `3618c7d4915be2f3e8cc9f973e5fb350d6a8c9c2755fa63b916c56e5a532ebfd`, in full |
| `description-complexity/KolmogorovCodes.lean` | `fc55bb01a0b29a557354618df23777cf219808f92b32f4db4d3f0a32129f8bb8` |
| `description-complexity/KolmogorovPairing.lean` | `05ffd3708291ee3743c4ad9ec9760d892da34f1882c879d3ccefce2cf201c771` |

How I read the rest:
- For `SchemeFamily`, `SchemeUniversal` and `KolmogorovHalting`, I diffed each placed file against the lane's `overlay/` and `mathlib/` copies:
  - `SchemeFamily` and `KolmogorovHalting` are identical.
  - `SchemeUniversal` differs only in header lines 17–18, the assembly's rewording.
- I read the new declarations and the changed docstrings in full.
- For the three stock files, I read the diffs from `41802deb36` to `1ea721a423`; they touch only docstrings and headers.

**(1) The two boundary instances.** Both say what is asked, and both are direct calls with the premises met by proof.
- `SchemeUniversal.scheme_diagonal_boundary : (∃ g, ∀ x, Halts scheme g x ↔ Halts scheme x x) ∧ ¬ ∃ g, ∀ x, Halts scheme g x ↔ ¬ Halts scheme x x` is `diagonal_halting_boundary scheme_universal scheme_diagonal`, so no premise is left.
- `KolmogorovHalting.codeRun_diagonal_boundary (hU : Universal codeRun U word'')` states the same at `codeRun`, and is `diagonal_halting_boundary hU codeRun_diagonal`. Its only premise is universality.

**(2) `diagonal_not_computablePred : ¬ ComputablePred (fun c : Code => (c.eval (encode c)).Dom)`.** The proof's logic is right:
- From `h`, `x ↦ encode (decide (p (ofNat Code x)))` is computable, and `Code.exists_code` gives a code `d` with `d.eval x = Part.some` of that value.
- `encode` of a `Bool` is `0` or `1`, so `d` puts `0` or `1` in `d.eval x`.
- Through `encode_ofNat`, `p (ofNat Code x)` is `((ofNat Code x).eval x).Dom`, so the value is `1` exactly there.
- That contradicts `diagonal_eval_undecided`.

The `classical` and `by_cases` steps only choose the instance and split the case; standard axioms are allowed here. "Definedness of a code on its own number is not a computable predicate of the code" is a fair telling of the statement.

**(3) `exists_universal_halting_gap`.** It states `∃ U, Universal codeRun U word'' ∧ ¬ Halts codeRun U (word'' (succAfter U) (succAfter U)) ∧ (no total table) ∧ (no decider of Halts codeRun U)`. The proof takes `U` from `KolmogorovPairing.exists_universal_word''`, then calls `universal_diverges`, `universal_no_table` and `universal_halting_undecided` at it. This is the unconditional instance, as asked.

**(4) Taken.**
- The `KolmogorovHalting` header now says: "diverges on a word named using one code for x ↦ word'' x x chosen through `Code.exists_code`. The definitions `onDiagonal` and `succAfter` are noncomputable." This is C2, taken.
- The `tagStep_local` docstring marks the remark on tag 9 "As an argument about the earlier design". This is C4, taken.
- One cosmetic point: that docstring line now runs past the file's usual wrap width.

**(5) The assembly's sentences, each against the Lean it names.**
- **`SchemeUniversal` header**, "`scheme_chaitin_limit` shows that s gives no output on any input n ≥ h + size h + 1, where h is the index overhead size s + 2 * size (size s) + 1". It matches the statement: `Sound scheme universalIndex s → ∀ n, h + size h + 1 ≤ n → ∀ y, ¬ Computes scheme s n y`. The premise, soundness under `universalIndex`, is named in the same sentence.
- **`DescriptionComplexity`, "Two pairings" bullet**, "The proofs of `word'_overhead` and of `DescriptionPairing.word''_overhead` call one lemma … (`size_pack_le`)". True: line 234 for `word'_overhead`, and `DescriptionPairing` line 42 for `word''_overhead`.
- **`DescriptionComplexity`, "Scope" paragraph.**
  - "Its toy family has member 0 universal under `word`" is `toy_universal : Universal toy 0 word`.
  - The sentence naming `scheme_universal` and `SchemeUniversal.scheme_chaitin_limit` with threshold `n ≥ h + size h + 1`, `h = size s + 2 * size (size s) + 1`, for a certifier sound under that member, matches both statements.
  - "Neither direction of equality … is proved" is true.
  - Nothing in the paragraph says more than the Lean.
- **`KolmogorovCodes`**, "Universal members for two of the core's pairings, `word` and `word'`". True (`exists_universal_word`, `exists_universal_word'`). The added sentence on `KolmogorovHalting`, "no total binary-valued code decides whether the input code halts on itself", matches `diagonal_halting_undecided` and `diagonal_eval_undecided`.
- **`KolmogorovPairing`**, "This module's `exists_universal_word''` supplies the universal code used by `KolmogorovHalting.exists_universal_halting_gap` …". True by the proof in (3). Its summary of that theorem matches all three conjuncts: no output on the word pairing its chosen successor-after number with itself, no total table, no decider.

**Notes for landing (not findings on the Lean).**
- The core receipt the implementer reports names `SchemeUniversal` at `b9877730…`, the lane copy. The placed `3263f88c…` differs from it only in a header comment.
- The three stock files changed only in docstrings since the last receipts.
- The core and periphery receipts at landing must therefore be the ones that bind these placed bytes.
- The record drafts still pin the older hashes of `SchemeFamily`, `SchemeUniversal`, `KolmogorovHalting`, `DescriptionComplexity`, `KolmogorovCodes` and `KolmogorovPairing`; the train re-pins them to the placed bytes. The implementer has since revised the drafts. They include the four new declarations, and I did not re-read them.

**Verdict: ready.** The four new declarations are sound as stated and say what they are asked to. Every assembly sentence matches the Lean it names. I have no finding.

## Read of the whole-claim statements of the two landed records

**What I read.**
- The implementer's account, `lanes/halt/FULL-CLAIMS.md`.
- In `lanes/halt/landed-record-edits.json`, every edit on the two records: edits 5–29 except 1–4.
- The two records as they stand in the worktree.
- Against the worktree's `DescriptionComplexity.lean` (`c6a9183e…`) and `DescriptionPairing.lean`, the Lean statement of every declaration the records' laws name.
- The receipts named in the scopes: `assembly/INSTALL.md` "Checked", `payload-scratch-build.json`, `fold-scratch-build.json`, `audit/env-audit.log` and `payload-mathlib-run.txt`.
- A grep of the Lean, to see whether the next steps are still open.

**Mechanics.**
- Each `old` equals the record's current value in the worktree; I checked all 21 replace edits by script.
- No field of either record is replaced twice. Each record has one `related` append and one `history` append.
- No edit touches a `sha256` pin.

### `sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead` (edits 5–9, 15–23)

**The statement and its laws, edits 15–20.** Every clause matches its Lean statement, with the premise it takes and no other:
- **Descriptions and invariance.**
  - `Described` is "some input w with size w ≤ k computes x at some fuel".
  - `invariance` takes `Universal run U pair`, an iff for every e, w and x, and `Overhead pair o`, which bounds every e and w. Both are written out.
  - `Described.mono` takes k ≤ k′.
- **Uniqueness and counting.**
  - `computes_unique` takes `FuelMonotone`; `few_described` and `not_all_described` take it too, with one fixed e and k, a list without repetition, and every entry described within k. The statement ties them to persistence by "then".
  - The bounds are as in the Lean: length ≤ 2^k, and ¬ ∀ x < 2^k + 1.
- **Silence.**
  - `silent_where_room` takes universality, the overhead, `Sound` (written out) and size n + o s ≤ n.
  - `chaitin_limit` gives n ≥ 2·o s + 1, and `room_of_ge` gives 2m + 1 ≤ n → size n + m ≤ n.
  - `certifies_only_below` gives n < 2·o s + 1, and `no_certifier_without_bound` gives ¬ ∀ c, ∃ n x, c ≤ n ∧ … .
  - The pairing-specific bounds are 2s + 3 under `word` and 4·size s + 3 under `word'`. Each takes universality for its own pairing and soundness, and the statement says "for the respective pairing".
- **Sizes, pairings and the toy family.**
  - "Exactly" is used only for `size_le_iff`, an iff.
  - `size_bounds` gives w < 2^(size w) ≤ 2w + 1, and `size_mono` takes v ≤ w.
  - `size_word` is an equation, `size_pack_le` a bound, and `ones_succ` and `word'_succ` are identities.
  - `split_word` takes e < f, said as "fuel f > e".
  - The toy members match `toyStep` (0 decodes and runs, 1 is the identity, e + 2 gives e), and `toy_describes` is (1, 3, 5) and (0, 5, 5).

**Hypotheses, edit 21.** It gives each premise to the results that use it. It is true, including that the toy conclusions take no family premise.

**Validation scope, edit 22.**
- History shows TR-30E bound the proofs to core receipt `20261130T092030.410040Z`; the scope says so and claims nothing owed that is done.
- 47 theorems and 70 declarations is as "Checked" states.
- `env-audit.log` lists no axiom-dependent constant in `DescriptionComplexity` or `DescriptionPairing`. It lists only `SchemeUniversal`'s and `TreeThreshold`'s generated `injEq`.
- The Mathlib-side sentence matches "Checked".
- One mismatch: in the working folder the file is `assembly/payload-mathlib-run.txt`, while the scope names `payload-mathlib.txt`, the name `FULL-CLAIMS.md` gives for the study folder. The batch should copy it under that name (the same note applies to my drafts).

**Next step, edit 23.** Both steps are still open.
- No prefix-free description length or certifier bound is in the Lean; the only prefix-free statement is the finite word-list Kraft result in `DescriptionPairing`.
- The enumerated-theory form is named as absent in the headers of `KolmogorovCodes` (lines 37–38) and `DescriptionComplexity` (line 71). `LobDerivability` has derivability conditions, not an enumeration of description lower bounds.

**Edits 5–9** (scope item, the `size_pack_le` declarations, related, history) are as in my earlier read. The history entry covers the whole-claim pass.

### `sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms` (edits 10–14, 24–29)

**The statement and law 1, edits 24–25.** Every clause matches its Lean statement:
- **The pairing and its decoders.**
  - `word''` is defined as `word' (size e) (w * 2^size e + e)`, and `word''_overhead` gives H(e) = size e + 2·size(size e) + 1.
  - `readBlock_pack` takes e < 2^b.
  - `readWord'_word'` and `readWord''_word''` hold for every e and w, and `word''_inj` gives both components from equal words.
- **Silence.**
  - `silent_where_room_word''` takes `Universal run U word''`, an iff, `Sound`, written out, and size n + size s + 2·size(size s) + 1 ≤ n, which is size n + H(s) ≤ n.
  - `chaitin_limit_word''` takes H + size H + 1 ≤ n, and `_double` takes 2·H + 1 ≤ n.
- **Size inequalities.** `threshold_lt_pow`, `size_add_le` and `room_of_ge_size` are as in the Lean.
- **Counting.**
  - `kraft_of_injective_overhead` takes joint injectivity, `Overhead pair o`, a list without repetition and o e ≤ N for each listed e, and gives a sum ≤ 2^N.
  - `index_size_weight` takes k ≤ D + 1 and gives an equation, so "equals" is right.
  - `no_constant_index_allowance` takes only joint injectivity and any c. It concludes ¬ `Overhead pair (size e + c)`, said as "the bound … fails".

**Hypotheses, edits 26–27.** They give the premises to their results and are true.

**Validation scope, edit 28.**
- History shows TR-30H bound the proofs to `20261130T122854.873128Z`, and the scope says so.
- The 20/26 count is unchanged, as "Checked" states.
- That `word''_overhead` calls `size_pack_le` is true (`DescriptionPairing` line 42).
- The env-audit sentence is true.
- The file-name note of the other record applies here too.

**Next step, edit 29.** Both questions are still open: no least threshold of silence and no slowest overhead growth is stated in the Lean (grep).

**Edits 10–14** are as in my earlier read.

### Findings

- **None on the two landed records.**
- **One on my own draft (`record-draft-2.json`, `validation_scope`).**
  - My sentence: "five generated constants of SchemeUniversal on propext, the injEq lemmas of the constructors of its inductive Term".
  - `env-audit.log` lists four for `Term` (`test`, `ask`, `unary`, `pair`) and one for `Program.mk`.
  - Replacement: "five generated constants of SchemeUniversal on propext, the injEq lemmas of four constructors of its inductive Term and of the structure Program's constructor".
  - I have not changed the draft (this read writes only here). The implementer, who checks my lengthened statements next, or the batch should take it.

**Verdict: ready.** The whole-claim statements, laws, hypotheses, validation scopes and next steps of both landed records say what the Lean states, with every premise and no extra one. The edits' old values match the worktree, and no pin is touched.
