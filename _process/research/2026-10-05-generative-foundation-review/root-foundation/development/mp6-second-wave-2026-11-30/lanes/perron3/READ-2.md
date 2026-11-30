# Lane perron3: independent read 2 (stage 2, and the fixes of read 1)
*AI-written, 30 November 2026. The same Opus reader as read 1; it did not write the Lean. It built nothing and changed no repository file.*

**Read of the final file `lanes/perron3/Representation/PerronIrreducible.lean` (834 lines plus a final newline, sha256 `2b627033…c28379`, matching the hash given)**

Nothing in the file is false, and no statement claims more than its Lean. All six findings of read 1 were taken, and each is sound. Stage 2 meets targets A to G. What is left is five low-severity points: two docstrings that should name the Mathlib results they wrap, one unstated finiteness, one header sentence, and two lines in the reports.

## Part 1: the fixes of read 1

1. **`primitive_only_one`, its docstring.** Taken as meant.
   - It now names `ω = 1` and states both equivalences.
   - It says the corollary "supplies no strict bound with a computable gap".
   - It cites `PerronGap.primitive_dominance` with its premises: a nonzero complex eigenvector at `lam ≠ ρ`, under the same matrix premises (nonnegative, with an entrywise positive power at a positive exponent, which is `IsPrimitive`).
   - The optional remark that the second conjunct also follows from `primitive_dominance` was not added. It was optional.
2. **`rotated_generalized` without `ω ≠ 0`.** Taken as meant.
   - The inner derivation (lines 383–387) is right. It takes a vertex `i`, and `positive_incoming h i` gives `j` with `0 < M j i`. Then `p.edge j i` gives `φ i = ω * φ j`. At `ω = 0` this makes `φ i = 0`, against `hφ i`.
   - The theorem stays in the `[Nonempty ι]` section, which the vertex choice needs.
   - The one caller, `peripheral_line` (line 417), passes no `hω` and fits.
   - The docstring no longer says "nonzero advance".
3. **`fixed_vertex_wall`, reducibility.** Taken as meant.
   - `unreachable` proves `(swapFixed ^ k) 2 0 = 0` by induction. `pow_succ'` writes the next power as `swapFixed * swapFixed ^ k`, and row 2 of `swapFixed` is `(0,0,1)`, so the entry stays `(swapFixed ^ k) 2 0`.
   - Irreducibility would give a positive entry `(swapFixed ^ k) 2 0`, which contradicts this.
   - The wall no longer calls `peripheral_iff_closed`. Its docstring names the dropped premise and the direction it walls.
4. **Imports.** Taken, and done further than asked.
   - `Analysis.Complex.Arg` and `Data.Int.GCD` are gone. `Analysis.Complex.Order` was dropped too; everything it gave is reached through the other imports, since the file compiles.
   - `Mathlib.NumberTheory.FrobeniusNumber` is new, and it is used:
     - `Nat.setGcd` in `period`;
     - `Nat.setGcd_dvd_of_mem` and `Nat.dvd_setGcd_iff`;
     - `Nat.exists_mem_closure_of_ge`;
     - `frobeniusNumber_pair` and `frobeniusNumber_iff`.
   - Its `.olean` exists at `experiments/integrated-correction/general-framework/generative-basis/lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/FrobeniusNumber.olean`, dated 30 Nov 18:58.
5. **`cycle_peripheral`, the row RS sentence.** Taken as meant. It says the agreement is a recognition, that `ResidueSpectrum.lean.txt` is stored text outside the build, and that the proof makes no call to it.
6. **Docstrings.** Taken. Every declaration now has a docstring. I read each one against its statement:
   - None says more than its Lean.
   - None drops a premise of a theorem it names. `peripheral_spectrum` cites `Perron.eigen_abs_le_rate`, whose only premise is `z ≠ 0`, and states it as "every eigenvalue with a nonzero complex eigenvector".
   - None uses a classical name for less than that result.
   - The wall docstrings name which premise each drops and which theorem it walls.
   - `primitive_iff_positive_power` and `two_return_gcd` name their Mathlib sources.

## Part 2: findings on stage 2

1. **`peripheral_ncard`: finiteness is not stated.** Kind: stops-short. Severity: low.
   - The statement is `Set.ncard {lam | ‖lam‖ = ρ ∧ ∃ u ≠ 0, A u = lam • u} = period M i`.
   - The proof shows that the set is the image of the finite `nthRootsFinset (period M i) 1` under the injective map `ω ↦ ρω`. That makes the count real.
   - Finiteness also follows from the statement: `ncard` of an infinite set is `0`, and `period_pos` gives `period M i > 0`. But a reader has to work that out.
   - End form: add `Set.Finite {…}` as a conjunct, or say in the docstring "a finite set, of `ncard` the period".

2. **`mem_of_consecutive_of_square_le`.** Kind: other (unused, and its source is unnamed). Severity: low.
   - It is true as stated, small cases included:
     - `s = 0`: `0 ∈ S` covers `n = 0`, and `1 ∈ S` covers every `n ≥ 1`.
     - `s = 1`: `1 ∈ S`, and `n ≥ 1` is forced by `n ≥ s * s`.
     - `s ≥ 2`: it is a case of Mathlib's `frobeniusNumber_pair`, since the Frobenius number `s(s+1) − s − (s+1) = s² − s − 1` is below `n`.
   - Nothing in the file calls it. `eventually_positive_power` goes through `eventual_return_iff_period_dvd`, that is, through `Nat.exists_mem_closure_of_ge`.
   - The docstring does not say that it is `frobeniusNumber_pair` read on an additively closed set.
   - For `s ≥ 2` the proof already gives every `n ≥ s² − s`, so `s * s` is not the sharp bound. The brief froze `s * s`, so this is optional.
   - Fix: in the docstring, name `frobeniusNumber_pair` and say that the lemma stands on its own and is not on the route to primitivity.

3. **`eventual_mem_iff_gcd_dvd`: its source is unnamed.** Kind: trivial-or-repacking. Severity: low.
   - It is true as stated, including `S = ∅`: there `setGcd ∅ = 0`, `0 ∣ n` means `n = 0`, and every `n ≥ N + 1` is positive.
   - It is a thin corollary: Mathlib's `Nat.exists_mem_closure_of_ge` plus `zero_or_mem_of_mem_closure`.
   - The docstring does not say so; only REPORT-2 does.
   - Fix: name `Nat.exists_mem_closure_of_ge` in the docstring.
   - I did not search Mathlib for a lemma that is `zero_or_mem_of_mem_closure` itself. It is true, by closure induction.

4. **The header.** Kind: other. Severity: low.
   - Stage 1's not-proved line "the converse from a sole peripheral phase to a positive power" was rightly removed: `positive_power_iff_only_perron` now proves it.
   - But the header's list of what is proved does not name that result. It says only "Period one is equivalent to primitivity under irreducibility".
   - Fix: add "and an irreducible matrix has a positive power exactly when the rate is its only peripheral eigenvalue."
   - Every other header sentence matches the Lean:
     - "gcd … positive … independent of the vertex": `period_dvd_return`, `dvd_period_iff`, `period_pos`, `period_eq`.
     - "rate times the roots of unity of that order, so their number is the period": `peripheral_spectrum_period`, `peripheral_ncard`.
     - "surjective labelling … advances the label by one": `cyclic_classes`.
     - The not-proved list (characteristic-polynomial simplicity, block form after a permutation, the reducible case, Gelfand's formula for a matrix without a positive eigenvector) is accurate.
   - No sentence calls anything "the Perron–Frobenius theorem". The only "Frobenius" in the file is the Mathlib import.

5. **The reports.** Kind: other (report accuracy). Severity: low.
   - REPORT-2's target E says the proof "includes the standalone additive-set results". `mem_of_consecutive_of_square_le` is not on that path (see finding 2).
   - REPORT-2 says "All stage-1 statements and proofs are byte-identical to the saved copy". That was true when it was written, but FIX-1 later changed `rotated_generalized` and `fixed_vertex_wall`. FIX-1-REPORT says so, so this is a record point only.

## Read and found sound as stated

- **`period` and its two pinning properties.**
  - The definition is `Nat.setGcd {k | 0 < (M ^ k) i i}`. Length `0` is in the set (`M ^ 0 = 1`), which does not change the gcd.
  - `period_dvd_return` (it divides every return length) and `dvd_period_iff` (every common divisor of the return lengths divides it) together say that it is the greatest common divisor in the divisibility order.
  - `period_pos` assumes irreducibility. Without it, a vertex with no positive-length return has period `0`, by `Nat.setGcd_eq_zero_iff`.
- **`closed_iff_period_root`.** True for every complex `ω`, with no irreducibility:
  - `ω ^ l = 1 ↔ orderOf ω ∣ l` holds for any `ω`, including those of infinite order, where `orderOf ω = 0`.
  - `∀ l ∈ S, orderOf ω ∣ l ↔ orderOf ω ∣ setGcd S`.
  - At period `0` both sides hold: every return then has length `0`, and `ω ^ 0 = 1`.
- **`peripheral_iff_period_root` and `peripheral_spectrum_period`.** Exact compositions with the stage-1 criteria, under irreducibility.
- **`period_eq`.** Put a return at `b` between a walk `a → b` and a walk `b → a`. Then `period M a` divides both `p+q` and `p+q+k`, so it divides `k`, and so it divides `period M b`. The same argument in reverse gives equality.
- **`peripheral_ncard`.** Exactly the set of distinct `lam` with `‖lam‖ = ρ` and a nonzero complex eigenvector. It is shown equal to `ρ` times the `period`-th roots of unity in `ℂ`, and counted by `Set.ncard_image_of_injective` and `IsPrimitiveRoot.card_nthRootsFinset` at `Complex.isPrimitiveRoot_exp`. Only the unstated finiteness of finding 1 remains.
- **`zero_or_mem_of_mem_closure`.** True: the closure of an additively closed set is the set plus `0`.
- **`eventual_return_iff_period_dvd`.** True for any nonnegative matrix, without irreducibility. The return set is closed under addition by `walk_append`, and if there are no positive returns, both sides are false for large `k`.
- **`period_attained_by_returns`.** `k = d(N + bound + 1)`. Both `k` and `k + d` are returns past the threshold, and `gcd(k, k + d) = d` is checked in both divisibility directions.
- **`eventually_positive_power`.** Under irreducibility, with period `1` at one vertex `i₀`, every power from `N + max a + max b` on is entrywise positive. The route is a walk `i → i₀`, a return of length `r ≥ N`, then a walk `i₀ → j`. The bound arithmetic checks.
- **`primitive_iff_irreducible_period_one`.** Both directions hold at any chosen vertex `i`. Forward: returns at `k` and `k + 1` at `i` force the period to divide `1`. Backward: `eventually_positive_power`, then the primitivity bridge.
- **`positive_power_iff_only_perron`.**
  - Under irreducibility, the left side is "some power at a positive exponent is entrywise positive".
  - The right side is "every `lam` with `‖lam‖ = ρ` and a nonzero eigenvector equals `ρ`", which is the right side of the classical statement.
  - Forward: `primitive_only_one`. Backward: the peripheral set is `{ρ}` (`ρ` is in it at `ω = 1`), so `ncard = 1 = period`.
- **`cyclic_classes`.**
  - The labels lie in `ZMod (period M i₀)`, from chosen walk lengths out of `i₀`.
  - Every walk length from `i₀` to `j` has the residue of `j`. This holds because closing it with a walk `j → i₀` gives a return.
  - Every positive entry adds one.
  - The map is onto: following an outgoing edge (from `positive_incoming` on the transpose) adds one each step.
  - The docstring says that block form after a permutation is left open, as asked.
- **`period_one_of_diagonal`, `cycle_period`, `swap_period`, `golden_period`.**
  - `swap_period` identifies `swap2` with `cycle 1` entrywise.
  - `golden_period` calls the stock `Perron.golden_rate` by proof term, whose statement is the same matrix `!![(2:ℝ),1;1,1]`. Its period comes from `period_one_of_diagonal`, and its primitivity from a positive first power.
- **Counts and axioms.**
  - There are 55 written theorems: 34 from stage 1 and 21 from stage 2. With 7 generated declarations this makes 62, as the axiom log reports.
  - The generated declarations are the two `EdgePhases` projections, `ClosedAt.congr_simp`, `ClosedAt.eq_1`, `period.congr_simp`, `swapFixed.eq_1` and `cycle.eq_1`.
  - `axioms-fix-1.log` gives `[Quot.sound, Classical.choice, propext]`, the three standard axioms. There is no `private`. The build log is `exit 0`.
- **REPORT-2's per-target account (A–G)** is accurate, apart from finding 5.

## Verdict

Ready after the listed fixes. All five are low: docstring and header wording and one optional `Set.Finite` conjunct. None changes what is proved.

## What I did not read

- I did not build or run anything. The build and axiom results are the implementer's logs; I checked the proofs by reading.
- I did not search Mathlib for an existing lemma equal to `zero_or_mem_of_mem_closure`.
- I did not read the Mathlib proofs of the lemmas called (`Nat.exists_mem_closure_of_ge`, `frobeniusNumber_pair`, `IsPrimitiveRoot.card_nthRootsFinset`). I read only their statements, and only those in `FrobeniusNumber.lean`; the others I took by name.
- I did not open FIX-1.md beyond what FIX-1-REPORT.md says of it. I did not read the `cx-run-*.out` transcripts.
- I did not check the lane-local symlinks used by the axiom check.

## Confirm of fix pass 2

Read the file as it stands: `lanes/perron3/Representation/PerronIrreducible.lean`, 810 lines, sha256 `551284d2…6ebd3`, which matches the given hash. I also read `FIX-2.md`, `file-fix-2.log` (`exit 0`), `axioms-fix-2.log` (112 constants and 61 theorems, `[Quot.sound, Classical.choice, propext]`), the corrected `REPORT-2.md`, and the consolidated `REPORT.md`.

1. **`peripheral_ncard`.** Taken.
   - The statement is now `Set.Finite {lam | ‖lam‖ = ρ ∧ ∃ u ≠ 0, A u = lam • u} ∧ Set.ncard {…} = period M i`.
   - Finiteness is proved by `roots.finite_toSet.image _`, after the set is rewritten as the image of `nthRootsFinset`.
   - The docstring says "is finite and has cardinality equal to the period".
   - The one caller, `positive_power_iff_only_perron`, now takes `(peripheral_ncard h i).2`, so it fits.
2. **`mem_of_consecutive_of_square_le`.** Removed. Nothing names it in the file.
   - The `frobeniusNumber_*` calls went with it.
   - `Mathlib.NumberTheory.FrobeniusNumber` is still needed, for `Nat.setGcd`, `Nat.setGcd_dvd_of_mem`, `Nat.dvd_setGcd_iff` and `Nat.exists_mem_closure_of_ge`.
   - Theorem counts: 54 written plus 7 generated makes 61, matching the log.
3. **`eventual_mem_iff_gcd_dvd`.** Taken. The docstring now says it "follows from Mathlib's `Nat.exists_mem_closure_of_ge` and `zero_or_mem_of_mem_closure`".
4. **Header.** Taken. It adds: "An irreducible matrix has an entrywise positive power at a positive exponent exactly when its rate is its only peripheral eigenvalue." That is `positive_power_iff_only_perron` with its premises. The rest of the header is unchanged and still matches the Lean.
5. **Reports.** `REPORT-2.md` corrects both sentences: line 35 on byte-identity and fix pass 1, and the target E row.
   - The consolidated `REPORT.md` matches the Lean theorem by theorem. Its accounts of targets 1–10 and A–G are accurate, with one exception.
   - **The exception.** Kind: other (report accuracy). Severity: low. Target E says the consecutive-length bound "was proved in stage 2 and retired **at Ren's direction** in fix pass 2".
     - The retirement was asked for in `FIX-2.md`, the coordinator's fix brief, which follows read 2. Nothing I read shows that Ren directed it.
     - Fix: "…and retired in fix pass 2 (the coordinator's brief, after read 2: it was uncalled and is Mathlib's `frobeniusNumber_pair` on an additively closed set)."
   - Calling target E "proved as revised" is fair: the frozen standalone lemma is not in the landed file, and the report says so.

**Verdict: ready.** The one remaining point is in the report, not in the Lean: correct the attribution sentence before the record history copies it.

## Read of the whole-claim statements of the two landed records

*Read by the lane's reader, who did not write these edits.*

**What I read:**
- The implementer's `FULL-CLAIMS.md`.
- Every edit in `landed-record-edits.json` on `every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root` (MP2) and `every-kind-breeding-into-every-kind-in-k-steps-settles-at-every-step` (MP4).
- Each statement against the signatures, section `variable`s and `omit`s of every declaration that the records' laws name in the worktree's `PerronGap.lean` and `PerronPrimitive.lean`, with `Perron.lean` where those call it.
- A diff of the worktree's three Perron files against the main checkout's copies: `PerronGap.lean` and `PerronPrimitive.lean` differ only in a header paragraph; `Perron.lean` is unchanged.

**Mechanical checks, all met:**
- Every `old` value equals the record's current value in the worktree. I compared them by a script.
- Each field of each record is edited once. History entries are appends.
- No edit touches a `sha256` pin.
- The three edits on the rate record are unchanged from my draft.

**Statements against the Lean:**
- **MP2.** The seven paragraphs match the 39 declarations of its laws, premise by premise:
  - the finite type (Fintype); nonemptiness where the Lean has `[Nonempty ι]`; decidable equality for powers and for `exists_left_eigen`;
  - δ as any real lower bound for `spread_step`, `eigen_gap` and `primitive_gap`; `δ ≥ 0` for `stoch_settles` and `settling`; `δ > 0` for `settling_tendsto`, `root_eigenvectors` and `root_generalized*`;
  - `limit_is_left_ratio` without the right equation, as its Lean states;
  - `primitive_strict` at any natural k, while `primitive_dominance` needs `M ≥ 0`, k > 0 and a nonempty type;
  - the kernel lemmas on any source type and a finite target.
  - "Exactly" appears once, at `exists_gap_iff_pos`, which is an iff.
- **MP4.** The three paragraphs match:
  - `primitive_left_eigen`, `primitive_settles` and `exists_primitive_settling`: finite nonempty type with decidable equality, `M ≥ 0`, `k > 0`, `M^k > 0`. `primitive_settles` takes v, w at the same real ρ with no sign on ρ; the attained minimum δ > 0 comes before the quantifier over x, lo, hi; the bound is `(1−nδ)^(t/k)(hi−lo)` with natural division.
  - `primitive_generalized`: any real M with `M^k > 0` at a natural k, v > 0, real ρ, every natural m. Its type premises come from the section `variable`.
  - `range_preserved` and `spread_nonincreasing`: a finite type only.
- The changes to `laws` and `hypotheses` in both records are true of the Lean. `hypotheses[2]` of MP2 says the rate uses the sup norm, which is the norm of `ι → ℝ` under `step`.
- **`next_delta` in both records:** characteristic-polynomial simplicity, the optimal decay rate and the exact second-largest modulus are all still open. I found no `charpoly` anywhere in the Lean tree outside `.lake`, and `PerronIrreducible`'s header lists simplicity as not proved. The steps dropped are done: the primitivity premise as `Matrix.IsPrimitive`, by `primitive_iff_positive_power`, and the irreducible web without a positive power.
- **The two `does_not_show` items** that point at the new record state its laws with their premises. "Exactly the values ρω with ω^h = 1" and "iff h = 1" are iffs in the Lean.

### Findings

1. **Both `validation_scope`s: this row's change to the file is not said.** Kind: other (scope not true of the final state). Severity: medium.
   - Both scopes say that `payload-mathlib.txt` "records exit 0 with warnings as errors for the placed Perron, PerronGap, PerronPrimitive and PerronIrreducible modules".
   - The placed `PerronGap.lean` (`9162f9d3…`) and `PerronPrimitive.lean` (`0e9f1a86…`) are not the bytes these records pin (`ffd698dd…`, `1e0c7bdc…`). This row changed one header paragraph of each, a pointer to `Representation.PerronIrreducible`. No statement or proof changed (diff against the main checkout).
   - A reader of the scope cannot tell that the compile is of different bytes from the pin, or why the train must repin.
   - Fix: add to each "Row MP6 changed only a header paragraph of `PerronGap.lean` [`PerronPrimitive.lean`], a pointer to `Representation.PerronIrreducible`; no statement or proof changed. The row's compile is of those bytes, and the train that lands the row repins this record's reference and binds it to the refreshed periphery receipt." For MP4, also say that `Perron.lean` is unchanged.

2. **Both `validation_scope`s: evidence about other modules.** Kind: other. Severity: low.
   - "The separate payload-scratch-build.json and fold-scratch-build.json each audit nine core modules, with an empty unclean list and no audited theorem reporting axioms. At the fold, env-audit.log identifies six generated constructor injEq declarations depending on propext."
   - None of those nine core modules is a module of these records. The sentence reads as evidence for them.
   - "Its audit of PerronIrreducible lists only…" is likewise about another module.
   - Fix: drop the two sentences, or prefix them with "For the row's other modules, none of which this record's proofs use, …".

3. **MP2 statement, the `positive_gap` sentence.** Kind: stops-short. Severity: low.
   - The sentence is "On a nonempty index type, if M is entrywise positive and Mv = ρv with v > 0, then ρ > 0 and there is a choice of δ > 0 with 1−nδ < 1."
   - `positive_gap` gives a δ > 0 that bounds every `Bᵢⱼ`, with `1 − nδ < 1`, and for that δ the alternative for every complex eigenpair.
   - Fix: "…then ρ > 0, and some δ > 0 bounds every Bᵢⱼ from below with 1 − nδ < 1, so that every complex eigenvalue other than ρ has modulus at most (1 − nδ)ρ < ρ, and an eigenvector at ρ is a complex multiple of v."

4. **MP2 statement, "all three conclusions".** Kind: other (wording). Severity: low.
   - The sentence is "For entrywise positive M on a nonempty finite type with decidable equality, a given v > 0 with Mv = ρv suffices for all three conclusions."
   - `positive_simple` states four: eigenvectors at ρ on ℂv; no real chain; no complex chain; generalized vectors on ℂv. The paragraph before lists them in three sentences.
   - Fix: "…suffices for all of these conclusions: …" (or "four").

**Verdict: ready after the listed fixes.** Only finding 1 is of substance: the scope should say what this row changed and that the pins are refreshed at landing. The statements themselves match the Lean, with every premise present and "exactly" only at iffs.

## Confirm of the fixes to the whole-claim edits

*Read by the lane's reader. I built nothing and changed no file other than this one.*

1. **Finding 1: taken, and each sentence is true.**
   - **MP2's scope** now says:
     - "MP6 changed only one header paragraph of PerronGap.lean to point to Representation.PerronIrreducible. No theorem statement or proof changed."
     - `payload-mathlib.txt` records exit 0 with warnings as errors for the placed `PerronGap.lean`, and "these bytes differ from the source currently pinned by this record".
     - The train repins the reference and binds it to the refreshed `perron-gap-verification.json`.
   - **MP4's scope** says the same of `PerronPrimitive.lean`. It adds that its dependency `PerronGap.lean` likewise gained only a header pointer and that `Perron.lean` is unchanged. It names both refreshed receipts.
   - All of this matches my diff against the main checkout: one header paragraph in each of the two files, and `Perron.lean` at the same `89f802…`.
2. **Finding 2: taken.** The sentences on the nine core modules, `env-audit.log` and the audit of `PerronIrreducible` are gone from both landed records' scopes.
3. **Finding 3: taken, and the sentence is true of the Lean.**
   - The new sentence: "On a nonempty index type, if M is entrywise positive and Mv = ρv with v > 0, then ρ > 0 and there exists δ > 0 with δ ≤ Bᵢⱼ for every i,j and 1−nδ < 1. For this same δ, every complex λ and every nonzero complex u with Au = λu satisfy the alternative: either λ = ρ and u is a complex multiple of v, or |λ| ≤ (1−nδ)ρ."
   - `PerronGap.positive_gap` takes `[Nonempty ι]`, `∀ i j, 0 < M i j`, `∀ i, 0 < v i` and `M *ᵥ v = ρ • v`, with the finite type from the section, and no sign on ρ. It gives `∃ δ, 0 < δ ∧ (∀ i j, δ ≤ divided M v ρ i j) ∧ 1 - n δ < 1 ∧ ∀ lam u, u ≠ 0 → A u = lam • u → (lam = ρ ∧ ∃ c, u = c • v) ∨ ‖lam‖ ≤ (1 - n δ) ρ`.
   - `ρ > 0` is `root_pos_of_pos`, under the same premises.
   - Every premise, the δ and both alternatives match.
4. **Finding 4: taken.** The paragraph now names four conclusions before "suffices for all of these conclusions":
   - eigenvectors at ρ on ℂv;
   - generalized vectors on ℂv;
   - no real solution of Mu − ρu = v;
   - no complex solution of Au − ρu = v.
   These are the four conjuncts of `positive_simple`.
5. **Everything else in the edits.**
   - Every `old` value in `landed-record-edits.json` still equals the record's current value in the worktree. I compared them by a script, all 24 replaces including the rate record's.
   - Each field is edited once, and no path touches a `sha256`.
   - I kept no byte copy from my first read. The other new values of the two records open with the same sentences and carry the same content as when I read them; I found no change beyond the four fixes.
6. **The implementer's check of my draft.**
   - I read `RECORDS-RETURN.md` ("Check of the whole-claim statement") and `record-draft.json` as it now stands.
   - The rewritten statement is true of the placed Lean:
     - `ω^(hᵢ) = 1` in place of "a root of unity of the period's order" is exact, and also covers `hᵢ = 0`.
     - The eventual-return clause, period positivity and equality, and the surjective labelling into the residues modulo h with walk residues and +1 on edges are as stated.
     - Under irreducibility on a nonempty type: ρ > 0 with a positive eigenvector, the outer eigenvalues as ρω with `ω^h = 1`, a finite set of cardinality h, and the positive-power criterion at k > 0. "Exactly" appears only at iffs.
     - The primitivity criterion on a nonempty type at a chosen kind is as stated.
   - The laws keep the premises the Lean has. Laws 0, 4 and 9 correctly use no nonempty type where the Lean omits `[Nonempty ι]` (`irreducible_iff_walks`, `primitive_iff_positive_power`, `phases_of_closed`, `rotation_iff`, `cyclic_classes`). The last history line is restored verbatim.
   - **Two low points remain in my draft.** Neither changes a claim.
     - (a) Its `validation_scope` again carries the sentences on the nine core modules and `env-audit.log`, which concern modules this record's proofs do not use. That is finding 2 again, here in the new record; drop them or prefix them as said there.
     - (b) Its references still pin `PerronPrimitive.lean` and `PerronGap.lean` at `1e0c7bdc…` and `ffd698dd…`, the bytes before this row's header pointers. The placed bytes are `0e9f1a86…` and `9162f9d3…`. The batch repins at install (INSTALL step 3); the scope could say so in the words the two landed records now use.

**Verdict: ready.** All four findings are taken, each corrected sentence matches the Lean, and no `old` value or pin has drifted. The two low points in my own draft can be applied at install without another read.
