# Lane halt, stage 1 (the variantA copy): independent read 1
*AI-written, 30 November 2026. The reader is an Opus agent that did not write the Lean (a GPT Astra implementer did). It built nothing and changed no repository file.*

## Reader 1 findings: lane `halt` (row MP6), `variantA` copies

**What I read.** The brief's "### halt" section and the scout's report `piece1-universal-member.md`, both in full where they bear on this lane. Both lane files in full, `variantA/REPORT.md`, and `variantA/build.json`. The stock declarations the lane calls, all in `W/.../lean/becoming/Becoming/`:
- `Kernel/Diagonal.lean`: `Says`, `gap`, `Moves`, `gap_unsaid`, `moves_not`, `claims_gap`.
- `DescriptionComplexity.lean` lines 230–330: `Family`, `FuelMonotone`, `Computes`, `Universal`, `none_ne_some`, `more_fuel`, `computes_unique`, `Sound`, `silent_where_room`, plus the `toy` names.
- `DescriptionPairing.lean`: `word''`, `readBlock`, `readBlock_pack`, `readWord''`, `readWord''_word''`, `chaitin_limit_word''`.
- `Prelude.lean`: `succ_ne_self`, `le_dest`, `bind_eq_some`.

I also walked the transitive imports of the three imported modules (101 modules) against `INSTANCES` and `APPLICATIONS` in `check_becoming.py`: none is a ring module. The SHA-256 of both `variantA` files matches the hashes in `REPORT.md`.

### Findings

1. **Missing docstrings in `HaltingGap`.** Kind: other (docstring missing). Severity: medium.
   - Only `universal_diverges_at` has a docstring. None of the four definitions has one: `Halts`, `ZeroGate`, `Decides`, `DiagonalPrecomp`. Nor do eight of the nine theorems: `halts_gap`, `no_zero_set_of_unhalted`, `no_halting_decider`, `no_universal_halting_decider`, `succ_moves`, `universal_no_total_table`, `gate_needed`, `succ_after_needed`.
   - `Decides` needs words most of all. It reads as "a 0/1 decider" only together with `FuelMonotone`, which every theorem using it does take as a premise.
   - Fix: one docstring each, with its premises.
     - For `halts_gap`: "the kernel's `claims_gap` at `ψ := Halts run`; it uses no property of halting, and holds for any `Nat → Nat → Prop`."
     - For `ZeroGate`: "every member's zero set is some member's halting set."
     - For each wall: which premise it drops and which target it is the wall of.

2. **`halts_gap` is the kernel's `claims_gap` with nothing added.** Kind: trivial-or-repacking. Severity: low.
   - `Says Iff (Halts run) (fun x => ¬ Halts run x x)` unfolds to the stated `¬ ∃ g, ∀ x, Halts run g x ↔ ¬ Halts run x x`. The proof is the single call `Kernel.Diagonal.claims_gap (Halts run)`.
   - The brief asked for exactly this, so it meets target 2 as frozen.
   - The page must not present it as a new obstruction: it is the kernel read at one predicate. Say so in its docstring (finding 1).

3. **The positive half of the halting boundary is missing.** Kind: stops-short. Severity: medium.
   - The lane proves that the unhalted diagonal is the halting set of no member.
   - It does not prove the other side: under `Universal run U pair` and `DiagonalPrecomp run pair`, the diagonal halting set *is* a halting set (`∃ g, ∀ x, Halts run g x ↔ Halts run x x`, with `g` the diagonal precomposition of `U`).
   - In `scheme` that member is `comp selfIndex diagWord`, through `computes_on_diagonal` and `scheme_universal`.
   - End form: a general theorem `diagonal_halting_is_halting_set (univ) (diag)`, its `scheme` instance, and a joined statement "a halting set whose complement is not one". About five lines from the stock already in the lane.

4. **`universal_no_total_table` is a one-step corollary of `universal_diverges_at`.** Kind: other (relation unstated). Severity: low.
   - From a table `T`, `table g g` gives `Halts run U (pair g g)`, which `universal_diverges_at` refutes.
   - The frozen target asked for a proof through `gap_unsaid succ_moves`, and the lane does that by proof term, so the target is met.
   - Fix: the docstrings should say that the divergence form implies the table form, and that the table form is kept as the `gap_unsaid` case.

5. **One sentence in the `universal_diverges_at` docstring is a reading, not marked as one.** Kind: docstring-overclaims. Severity: low.
   - The sentence: "assembling such witnesses into a table requires choice in general". Nothing in Lean states it.
   - Fix: mark it as a reading, or write "no table is formed from `∀ v, ∃ y, …` without a choice principle (not proved here)".
   - The rest of the docstring is accurate: "`Moves Eq Nat.succ` applies at one point through `succ_moves`", and "refutes even pointwise existence of outputs on all words".

6. **The gate premise is used at one member only.** Kind: stops-short. Severity: low.
   - `no_zero_set_of_unhalted` uses `gate d` only at the `d` in question. `no_halting_decider` uses it at that same `d`, and `no_universal_halting_decider` at the precomposed `a`.
   - End form, per member: "if some member's halting set is `d`'s zero set, then `d`'s zero set is not the unhalted diagonal". `ZeroGate` then gives the current forms in one line.
   - Optional; the frozen forms are met.

7. **No wall for `FuelMonotone` or `lift`.** Kind: other (missing wall). Severity: low.
   - `FuelMonotone` is used in `no_halting_decider` (0/1 uniqueness) and in targets 7 and 8. `lift` is used in targets 7 and 8. Neither has a wall.
   - The brief asked only for walls on the gate and on `g`, so nothing frozen is missed.
   - The page should say that these premises are not shown to be needed.
   - `gate_needed` also serves, without saying so, as the wall for target 3. In its family, member `1` never outputs `0` and every diagonal halts, so `Computes 1 x 0 ↔ ¬ Halts x x` holds without a gate. One added conjunct would make that explicit.

8. **The `HaltingGap` header covers only targets 2–5.** Kind: other (header incomplete). Severity: low.
   - It is silent on `universal_no_total_table` and `universal_diverges_at` (divergence at an exhibited word under `lift` and `after`), and on the two walls.
   - It also does not say that `halts_gap` is a call of `Kernel.Diagonal.claims_gap`.
   - Fix: add one sentence each.

9. **Two loose sentences in the `SchemeFamily` header.** Kind: docstring-overclaims. Severity: low.
   - (a) "The indexed operations realize pairing, composition, search … and primitive recursion. Together they supply the zero gate, diagonal precomposition and successor after the diagonal call." Successor after the diagonal call is `succAfter := comp succIndex (comp selfIndex diagWord)`, which uses the primitive `selfIndex`. Primitive recursion supplies none of the three premises. Fix: "pairing, composition, search, zero and identity supply the zero gate and diagonal precomposition; successor after the diagonal call also uses the primitive `selfIndex`."
   - (b) "Every sound certifier is silent from …". The Lean premise is `Sound scheme selfIndex s`, sound under `selfIndex`. Fix: "every certifier sound under `selfIndex`".
   - (c) Also say that `computes_search` and `computes_prec` describe inputs of the form `word'' x k` only.

10. **Missing docstrings in `SchemeFamily`.** Kind: other (docstring missing). Severity: medium.
    - None of `mk`, `readIdx`, the ten index definitions, `tagStep`, `searchNext`, `recAt`, `schemeRun`, `scheme`, `FirstZero`, `RecValue`, `gate`, `diagWord`, `succAfter` has a docstring, and no theorem has one.
    - The brief requires that "every docstring … say that plainly". At least `selfIndex` and `scheme_universal` need: "a primitive (tag 9) that reads its input by `readWord''` and runs the member named there; it is not built from the other indices."
    - `FirstZero` should say that it is the μ-operator from `k` with defined nonzero values below, and that leastness follows from `scheme_mono`.

11. **The build receipt is tied to `variantA` only through the report's hashes.** Kind: other (receipt provenance). Severity: low.
    - `variantA/build.json` records `"tree": ".../lanes/halt/overlay"`. Its `ran` list holds only `Becoming.SchemeFamily` and its audit; `HaltingGap` was reused from an earlier build.
    - It shows `unclean: []` and `with_axioms: {}` for both modules, with counts 9/13 and 32/57. These match my count of the `variantA` files.
    - The receipt carries no hashes, so the link to these copies rests on the report's SHA-256 values, which match the files.
    - The audit counts include `index_examples` and every theorem whose `t < 16` side condition is closed `by decide`, so on this receipt they stay axiom-free.

### Read and found sound as stated

**`HaltingGap`**
- `halts_gap`: exact instance of `claims_gap`, no premise.
- `no_zero_set_of_unhalted`: calls `halts_gap`; uses only the gate.
- `no_halting_decider`: calls `no_zero_set_of_unhalted`; `FuelMonotone` is used only through `computes_unique` for the 0/1 clash.
- `no_universal_halting_decider`: calls `no_halting_decider`. Both halves of `Universal` are needed, because the decider's spec is an iff.
- `succ_moves`: from `Naturals.succ_ne_self`.
- `universal_no_total_table`: calls `Kernel.Diagonal.gap_unsaid succ_moves` by proof term; its premises are exactly the halves used (`mono`, `lift`, `after`).
- `universal_diverges_at`: pointwise use of `succ_moves`; true as stated.
- `gate_needed`: meets `FuelMonotone`, member 1 decides diagonal halting, the gate fails.
- `succ_after_needed`: meets `FuelMonotone`, universality under every pairing, a total table and halting everywhere; no successor-after member. Every premise of targets 7 and 8 except `g` is met, and the conclusions fail.

No premise is hidden in a definition: `ZeroGate`, `Decides` and `DiagonalPrecomp` are exactly the frozen premise texts.

**`SchemeFamily`**
- Index decoding and runs: `readIdx_mk`, `bind_keeps`, `tagStep_keeps`, `scheme_mono`, `run_mk`, `computes_mk`, `common_fuel`.
- `scheme_universal`: tag 9 on `word'' e w` runs `e` on `w` at the previous fuel. A primitive, as stated.
- `constant_iff`, `computes_zero`, `computes_succ`, `computes_id`, `computes_left` and `computes_right` (on any input), `computes_pair`, `computes_comp` (`comp a b` is `a` after `b`).
- `run_search`, `firstZero_of_run`, `computes_search`. I read these against `searchNext`: the child runs on `word'' x k`, a zero returns `k`, and a nonzero result recurses through `e` itself at `word'' x (k+1)`.
- `RecValue` and `computes_prec`, read against `recAt`: the base runs on `x`, and the step runs on `word'' x (word'' k z)`.
- `computes_gate` (exactly `x = 0 ∧ y = 0`), `gate_halts_iff`, `scheme_gate`, `computes_diagWord`, `computes_on_diagonal`, `scheme_diagonal`, `scheme_succ_after`.
- `scheme_halting_undecided`, `scheme_universal_halting_undecided`, `scheme_universal_diverges`, `scheme_chaitin_limit`. Each is a call with no premise left. The last re-packs the stock's `chaitin_limit_word''` at one universality witness, as frozen.
- `index_examples`: each of the ten index kinds gets one computed value by `rfl`. The search example exercises only the immediate-zero branch; the recursive branch is covered by the `computes_search` proof.

The closure iffs say what the tags do.

**Frozen targets.** Targets 1–14 are met as frozen. Target 12 includes primitive recursion, and its search clause uses the interval form `k ≤ i < y`, which the report names. The report's account of each target is accurate. No sentence calls the universal member a universal program, an interpreter written in the model, Turing's universal machine or Kleene's normal form. Core imports are clean, and there is no Mathlib and no `private`.

### Verdict

**Ready after the listed fixes.** The fixes that matter are docstrings (findings 1, 5, 8, 9 and 10) and the positive half in finding 3. None of the findings is a false or unproved statement.

### Not read

- The files under `overlay/`, as instructed.
- `build.err`, `STAGE-1B.md`, the `cx-run` logs and the lane-level `REPORT.md`.
- The stock's `toy` family bodies, beyond their names.
- The records under `results/records/`.
- The scout report's design-B section, beyond its summary.
- `LobDerivability.diagonal_unrepresentable`.

I did not run Lean, so the build and axiom claims rest on `variantA/build.json` as described in finding 11.
