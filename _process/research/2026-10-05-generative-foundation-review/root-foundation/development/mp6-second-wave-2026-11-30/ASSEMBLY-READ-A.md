# Row MP6: read of the assembly, part A (the Lean-side text, the fold as placed, the registration)
*AI-written, 30 November 2026. An Opus reader that wrote none of the Lean and none of the assembly. It built nothing and changed no repository file.*

W = `.claude/worktrees/mp6-second-wave-20261130`; L = `$W/experiments/integrated-correction/general-framework/generative-basis/lean`; BASE = `1f98e8cbd6`, PAYLOAD = `70f079ef1d`, overhead = `41802deb36`; the fold is the uncommitted working-tree diff. Helper outputs (statement lists and README versions at BASE, PAYLOAD and working tree) are in `tmp/mp-wave2-2026-11-30/assembly/read-A/`.

## Summary

I found no false statement about a theorem that changes what the Lean gives, no changed statement or proof where none should change, no orphaned caller, and no ring breach. The fold meets every owner condition that can be checked on the placed files. One condition is still pending: the fold is not yet a separate last commit. There are 13 findings, all low: 1 FALSE (a wording slip about whose pairings these are), 2 OVERSTATED, 8 UNCLEAR and 2 STALE. Two of the STALE are in files the payload did not edit (`Representation/Perron.lean`, and the generated core receipt).

One fact the assembler should know. The placed `WebSubcritical.lean` (sha256 `45ec6100…`) is **not** the file that the web lane's confirm read hashed (`0df3a5a4…fc7507`). It is the web lane's later overlay. The two differ only in the docstring of `connected_total_bound` (lines 717–722), which took read 2's optional point. I read the new docstring against the theorem: it is true (finding list, item "checked"). The tree lane's overlay still holds the older copy of `WebSubcritical.lean`. Every other placed Lean file is byte-identical to its lane's overlay: `HaltingGap`, `SchemeFamily`, `SchemeUniversal`, `TreeWeb`, `TreeThreshold`, `TreeSubcritical` (fold state), `PerronIrreducible` and `KolmogorovHalting` (`cmp`).

## A1. The fold, as placed

**Lister, `TreeThreshold.lean`, BASE → working tree.** Four declarations are gone: `lines_pos`, `entry_le`, `reached_le_moment` and `share_le_first_moment`. Nothing else changed and nothing was reordered (`diff` of the two lister outputs shows only those removals: 355 → 341 lines).
**Lister, `TreeSubcritical.lean`, BASE → working tree:** identical. The file diff is the one import line (`Becoming.TreeThreshold` → `Becoming.TreeWeb`).
**At PAYLOAD:** both listers are identical to BASE. `git diff BASE PAYLOAD` on `TreeThreshold.lean` is one docstring paragraph (lines 66–77, "Joins attempted (target 6)"); no statement or proof line changed. `TreeSubcritical.lean` is unchanged at PAYLOAD.

**`Becoming.TreeThreshold.share_le_first_moment` in the working `TreeWeb.lean` (lines 683–696).** Its two statement lines are byte-identical to BASE's:
`theorem share_le_first_moment (p q n : Nat) :` / `    reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n`.
They sit in a reopened `namespace Becoming.TreeThreshold` with `open TreeWeb`, so `reached` and `whole` resolve to `TreeThreshold`'s.
The proof is `rw [reached_web, whole_closed, ← WebSubcritical.event_mass_congr p q (len n) (exactly_root n)]` followed by `exact WebSubcritical.target_bound p q (len n) n 2 (root n) (treeUps_degree n) (treeUps_oneLink n) (leaves n)`. It calls `target_bound` at `Δ = 2`. The premise `one : OneLink ups` is discharged by `treeUps_oneLink n`, so the tree's law has no premise beyond `p q n : Nat`.

**Removed helpers.** `git grep`-equivalent over every `.lean` under L (excluding `.lake`) finds no `reached_le_moment` or `lines_pos`. `entry_le` appears only as `Becoming.entry_le` in `Weighted.lean` (another declaration), and `fill_entry_le` and `abs_entry_le` are unrelated. `share_le_first_moment` appears only at its new home and at its one caller, `TreeSubcritical.lean:136`, which is unqualified under `open TreeThreshold` and resolves to the reopened name. The old names survive only in the generated `becoming/becoming-verification.json` (the core receipt, which is the train's to regenerate; see S2).

**`moment_closed`, `moment_succ` and what they call** (`moment`, `lines`, `branchLines`, `branch_moment`, `moment_step`, `twice_form`, …) are all still in the statement list. `moment_closed` occurs only at its declaration (l. 460), in its own recursive call (l. 465) and in the header (l. 28). The header's clause "no other proof calls this equality" is true (see U7 on its wording).

**Places the owner named in `TreeThreshold.lean`:**
- The header bullet "Below: a first-moment count" (l. 27–35) now states `moment_closed` exactly as proved: `moment p q n · (p+q)^n = (2p)^n · whole p q n` for all `p, q, n`. It carries the pointer "The joined-mass bound `share_le_first_moment` now lives in `Becoming.TreeWeb` as the in-degree-two case of `Becoming.WebSubcritical.target_bound`". The bound is told for all `p, q, n`, and the geometric fall where `p < q` (equivalent to `2p < p+q`) is told as a consequence. The lower bound is attributed to `subcritical_rate` under `c + p = q`, with `p < q` from "There": this matches `subcritical_rate {p q c} (below : p < q) (gap : c + p = q) (n)`.
- Line 68 (the target-6 paragraph): "Target 2 is a first-moment count by proof term through `mass_le_of_entries`…" is removed in the working tree.
- Lines 423 and 495 (the docstrings of `reached_le_moment` and `share_le_first_moment`) went with the declarations.
- No other mention of the bound's old route remains (grep `mass_le_of_entries`, `reached_le_moment`, `first-moment`).

**`TreeWeb.lean` at PAYLOAD.** The file ends at `end Becoming.TreeWeb`. The PAYLOAD lister equals the working one minus `share_le_first_moment` and nothing else, so the script's cut removed only the reopened namespace. The hand-written sentence reads: "The first-arrival event of `WebSubcritical` at the root at distance n is root reach at step n (`exactly_root`), so `WebSubcritical.target_bound` applies to the root with in-degree two; `TreeThreshold`'s own first-moment bound is not derived from it here." This is true of the module at PAYLOAD:
- `exactly_root (n) (w) : WebSubcritical.exactly (treeUps n) w (leaves n) n (root n) = reach n w n (root n)`.
- `target_bound`'s premises are proved for the tree in the same file (`treeUps_degree`, `treeUps_oneLink`).
- No theorem at PAYLOAD derives the tree's bound from it.

Nothing else in the PAYLOAD file tells the fold as done (grep `share_le_first_moment`, `fold`, `derive`, `first-moment`, `target_bound`: only lines 17–19). See U5 for a wording point.

**Package table, `becoming/README.md`.**
- `TreeWeb` row at PAYLOAD: every sentence checks (see A5).
- Working-tree `TreeWeb` row: the added sentence is "For all natural `p,q,n` the joined mass times `(p+q)^n` is at most `(2p)^n` times the whole mass (`TreeThreshold.share_le_first_moment` in this module, through `WebSubcritical.target_bound`)". It is exact.
- Working-tree `TreeThreshold` row:
  - `moment_closed` is stated as proved.
  - The pointer to `TreeWeb` is correct.
  - `share_floor` / `floor_limit` are told under `c+q=p`: floor `c(p+q)/p²`, excess at most `(q/p)²·(2q/(p+q))^n`. This is correct from `floor_limit`'s `p·p·reached·(p+q)^n ≤ (c(p+q)(p+q)^n + (2q)^n·q·q)·whole`.
  - `at_threshold` is told as `3·whole ≤ (n+3)·reached` and `(n+4)·reached ≤ 4·whole` at `p=q`, which is exact.
  - `share_nonrising` is right.
  - `floor_iff` and `persists_iff_mean_above_one` are told under `0 < p+q`, which is exact.
- Working-tree `TreeSubcritical` row: the import ("L1 through `Becoming.TreeWeb`") and "using `TreeThreshold.share_le_first_moment` from `Becoming.TreeWeb`" are correct. The rest is unchanged from BASE and agrees with `subcritical_rate`, `first_moment_lower` and `lower_with_remainder`.

## A2. Lane overhead (`41802deb36`)

`DescriptionComplexity.size_pack_le (e w : Nat) : size (w * 2 ^ size e + e) ≤ size w + size e`. Its proof is the former `have inner` of `word'_overhead` moved out verbatim. Its two callers now call it: `word'_overhead` (`Nat.add_le_add_right (Nat.add_le_add_right (size_pack_le e w) 1) (size e)`) and `DescriptionPairing.word''_overhead` (`Nat.add_le_add_right (size_pack_le e w) _`). The lister on both modules shows one addition (`size_pack_le`) and no other change from `41802deb36^` to the working tree. The new docstring of `size_pack_le` and the updated one of `word'_overhead` ("Through `size_pack_le`, `word'_succ`, `size_word` and `size_mono`") are true. The hand-added clause in the "Two pairings" bullet is true in substance; see U1 for its pronoun.

## A3. Pointer paragraphs in rows MP2 and MP4's modules

The lister shows no statement change at BASE → PAYLOAD in `DescriptionComplexity`, `DescriptionPairing` and `TreeThreshold` (core, above). The other four files' diffs touch only lines inside the `/-! … -/` header: `PerronGap`, `PerronPrimitive`, `KolmogorovCodes` and `KolmogorovPairing` (each hunk is within the module docstring; checked by eye on `git diff BASE PAYLOAD`).

- **`DescriptionComplexity` "Scope" paragraph (replaces "What is not here").** Checked sentence by sentence:
  - "Its toy family has member 0 universal under `word`": `toy_universal : Universal toy 0 word`. True.
  - "a member built from the indices of `SchemeFamily.scheme` is universal under `word''` (`scheme_universal`)": `scheme_universal : Universal scheme universalIndex word''`. True.
  - "Neither direction of equality … is proved": true (grep finds no such theorem).
  - "the length-first silence bound applies": true (`scheme_chaitin_limit`), unnamed; see U2.
  - The old clause "least description length is not computable" was dropped. It was never a theorem, so dropping it is right.
- **`DescriptionPairing`**: "In `Becoming.SchemeUniversal` the family `scheme` has such a universal member built from its own indices. There `scheme_chaitin_limit` gives silence on every n ≥ H(s) + size(H(s)) + 1 for a certifier s sound under `universalIndex`." Here `scheme_chaitin_limit {s} (sound : Sound scheme universalIndex s) : let h := size s + 2 * size (size s) + 1; ∀ n, h + size h + 1 ≤ n → ∀ y, ¬ Computes scheme s n y`, and `H(e)` is defined in this header as `size e + 2·size(size e) + 1`. True.
- **`TreeThreshold`** (PAYLOAD paragraph, target 6; kept in the fold):
  - Each course occurs once: `code_count_once (n) (w) (mem : w ∈ courses (len n)) : ((confs n).map code).count w = 1`.
  - Joined test equals root reach from the leaves at `n` on a full configuration: `joined_root : ∀ n t, Full n t → joined t = reach n (code t) n (root n)`, with `reach` the orbit from `leaves n`.
  - Mass preserved under common natural weights: `code_mass (p q n) (E)`.
  - Share nondecreasing when `p*q' ≤ p'*q`: `reached_share_mono {p q p' q'} (order : p * q' ≤ p' * q) (n) : reached p q n * whole p' q' n ≤ reached p' q' n * whole p q n`, whose proof calls `kept_share_mono`.
  - Root paths positively correlated, as are their complements: `keptPaths_correlate`, which is proved via `forward_reach_correlate`, which calls `ensemble_correlate`.

  All true.
- **`PerronGap`**: "For a finite nonempty irreducible nonnegative real matrix with rate `ρ` and return period `h`, `PerronIrreducible` identifies the eigenvalues of modulus `ρ` as the `h` distinct values `ρ ω` with `ω ^ h = 1`, and labels the kinds onto the residues modulo `h`, advancing by one on every positive entry." This matches `peripheral_spectrum_period`, `peripheral_ncard` (the set is finite with `ncard = period M i`) and `cyclic_classes` (surjective `cls`, `cls j = cls i + 1` on `0 < M i j`). In Mathlib, `IsIrreducible` includes nonnegativity (`irreducible_iff_walks`). True.
  - The two remaining not-proved items are still unproved: the exact second modulus, and simplicity as a characteristic-polynomial root (grep `charpoly`/`characteristic` in `PerronIrreducible`: only its "Outside this module" sentence). The dropped item, the imprimitive cyclic structure, is now proved. Right.
- **`PerronPrimitive`**:
  - "The swap has period two": `swap_period`.
  - "the period is one exactly when some positive exponent gives an entrywise positive power": `primitive_iff_irreducible_period_one` with `primitive_iff_positive_power`.
  - "the eigenvalues of modulus `ρ` are exactly the `h` values `ρ ω`": `peripheral_spectrum_period`, `peripheral_ncard`.
  - "Given a positive right eigenvector at `ρ`, the complex generalized eigenspace at each such value is a line": `peripheral_line` with `hv`, `he`, `ClosedAt`; `EdgePhases.unit` makes the spanning vector nonzero.

  All true.
- **`KolmogorovCodes`**: "For this same numbered family, `KolmogorovHalting` proves that no total binary-valued code decides whether the input code halts on itself" is `diagonal_eval_undecided`. True. The bullet's new title is not; see F1.
- **`KolmogorovPairing`**: the first sentence is true: `exists_universal_word''` is here and is used by `exists_universal_halting_gap`. The second sentence is told as this module's; see U3.

## A4. Headers of the new modules

- **`HaltingGap`**: each sentence checked:
  - `diagonal_halting_is_halting_set` and `halts_gap`: the latter is `Kernel.Diagonal.claims_gap (Halts run)` for every family.
  - `no_zero_set_of_unhalted_at` (gate for one member) and `no_zero_set_of_unhalted` (`ZeroGate`).
  - `no_halting_decider` (mono, gate) and `no_universal_halting_decider` (mono, gate, univ, diag).
  - `universal_diverges_at` and `universal_no_total_table`. Their premise `lift` is one-way, and the header says "reproduces", which is one-way. Right.
  - The walls `gate_needed` (gate fails, decider exists) and `succ_after_needed` (no successor-after member).

  All true.
- **`SchemeFamily`**:
  - "no reflection primitive (`tagStep_local`): inner calls at one step use the preceding fuel and depend only on the two child indices and the member itself". `tagStep_local` gives equality of `tagStep r e a b w t` and `tagStep s e a b w t` when `r` and `s` agree at `a`, `b`, `e`. I read `tagStep`: rest-calls occur only at `a`, `b`, `e` (tags 5–8). `schemeRun (f+1) = schemeStep (schemeRun f)` gives "preceding fuel". True.
  - Composition and pairing laws are iff on every input (`computes_comp`, `computes_pair`). Search and primitive recursion are iff on `word'' x k` (`computes_search` ↔ `FirstZero`, `computes_prec` ↔ `RecValue`).
  - The gate, diagonal precomposition and undecidability are `scheme_gate`, `scheme_diagonal` and `scheme_halting_undecided`. The pointer to the interpreter is `scheme_diagonal_halts`.
  - No sentence claims equivalence with partial recursive functions, and none names Kleene or Turing (grep). "the recursion theorem" appears only as outside the results.
- **`SchemeUniversal`**:
  - "the assembled index returns exactly the values that member computes" is `scheme_universal`, and `Universal` is an iff (`DescriptionComplexity.Universal`). `universalIndex` is an explicit `def` built by `comp`/`pairIndex`/`chain`.
  - "Invalid tags yield no answer": `unrecognized_diverges` for tag 9 or ≥ 15.
  - Diagonal, boundary, undecided, diverges and no table are the `scheme_*` theorems as named.
  - `scheme_chaitin_limit` is correct in content; see U4.
- **`WebSubcritical`**:
  - All three bullets carry `OneLink ups` and match `target_bound` (`deg : ∀ a, (ups a).length ≤ Δ`, `one`), `shell_mass_le` (covers, deg on downs, one, starts, once) and `reached_total_bound` (adds `gap : c + Δ*p = p+q`; bound `srcs.length*(p+q)*(p+q)^N = srcs.length*D*D^N`).
  - Nothing claims a giant component, a critical value or a lattice share; they are listed as open.
  - Wording of `OneLink` in the header: see U6.
  - The changed `connected_total_bound` docstring (the one byte difference from the read copy) is true: the proof's first component is `WebEnsembles.kept_connected ups w s₀ every b`, so completeness alone suffices for the characterization. The second component is `reached_total_bound` under the listed premises.
- **`TreeWeb`** (working tree): every named theorem checks (above). See U5 for the fold sentence.
- **`PerronIrreducible`**:
  - "adding the identity gives a positive power": `shift_positive_power`.
  - "phase advances by the same unit complex number": `wielandt_phase`, `lam/ρ`, with `ρ > 0` from `irreducible_perron`.
  - "characterized by the lengths of the closed walks": `peripheral_iff_closed`, `ClosedAt`.
  - "gcd of return lengths … positive … independent of the vertex": `dvd_period_iff`, `period_pos`, `period_eq`.
  - "rate times the roots of unity of that order, so their number is the period": `peripheral_spectrum_period`, `peripheral_ncard`.
  - "Period one is equivalent to primitivity under irreducibility": `primitive_iff_irreducible_period_one`.
  - "entrywise positive power at a positive exponent exactly when its rate is its only peripheral eigenvalue": `positive_power_iff_only_perron`.
  - Surjective labelling: `cyclic_classes`.
  - No sentence says "Perron–Frobenius theorem" (grep: none), and block form and the characteristic polynomial are listed as outside.

  All true.
- **`KolmogorovHalting`**:
  - "A code's zero set is a code's halting set": `codeRun_gate : ZeroGate codeRun`.
  - Diagonal pairing computable: `exists_diagonal_code`.
  - "No code decides whether the code numbered by its input halts on that input": `diagonal_halting_undecided`, `diagonal_eval_undecided`.
  - Precomposition and complement: `codeRun_diagonal_halts`, `codeRun_diagonal_boundary`.
  - Divergence on a word built from a chosen code: `universal_diverges`, with `succAfter` built through `exists_diagonal_code` / `Code.exists_code`.
  - `exists_universal_word''` is in `KolmogorovPairing`.

  The sentence on Mathlib's `halting_problem` describes Mathlib and is marked as found "as read". True as far as the Lean here goes.

## A5. Registration

- **`becoming/README.md`, five new rows.**
  - `HaltingGap`, `SchemeFamily`, `SchemeUniversal` and `TreeWeb`: every sentence checks against the theorems named. Each row's "L1 through …" matches the module's `import` lines.
  - `WebSubcritical`: `shortest_chain` (Distinct `vs`, `OneLink → Distinct js`, lengths `n` and `n+1`), `target_bound`, `source_bound` / `shell_mass_le`, `reached_total_bound` and `connected_total_bound` all check. So do the walls: `shared_wall` is `μ = 1` at `N = 1`, `1·2² = 4 > 2 = 1·2¹`, `¬ OneLink`. `degree_wall` is `μ = 7`, `7·2 = 14 > 8`, at `Δ = 1` against a hub of in-degree 3. See U8 for one phrase.
- **`regions.json`** (valid JSON): the seven module entries and six record entries checked. Five of the record notes are right. The web record's note is not; see O1. The record ids match the six `record-draft*.json` ids and the two `periphery-manifest.json` `record` fields.
- **`lean-architecture.json`**: the two modules were added to the Mathlib bridge layer's list. Its description now names "the outer eigenvalues of an irreducible web" and "the halting forms at those codes", both true. Core counts are left to the batch, as INSTALL says.
- **`periphery-manifest.json`**: two entries, field for field the same shape as their siblings (`PerronPrimitive`, `KolmogorovPairing`): region, layer `bridges-domain`, package, role, axiom policy, toolchain, and source / receipt / checker paths that match the files.
- **`lakefile.toml`**: `Representation.PerronIrreducible` was added to the `Representation` lib's roots and `KolmogorovHalting` to the `KolmogorovCodes` lib's roots. Real imports:
  - `PerronIrreducible`: `Representation.PerronPrimitive`, `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`, `Mathlib.NumberTheory.FrobeniusNumber`.
  - `KolmogorovHalting`: `Mathlib.Computability.RE`, `KolmogorovPairing`, `Becoming.HaltingGap`.

  Both match the checkers' import sentences and INSTALL.
- **Checkers.** `check_perron_irreducible.py` and `check_kolmogorov_halting.py` differ from their siblings only in the docstring's first line, the import sentence, `TARGET`, `RECEIPT`, `RETAINED` and `SCOPE`. The `main()` call, layer, package, axioms and Mathlib flag are identical, and the paths are consistent with the manifest. I read each SCOPE sentence against the statements and found every one true (for Perron: `irreducible_iff_walks` … `golden_period`, `identity_irreducibility_wall`, `fixed_vertex_wall`; for Kolmogorov: `halts_iff_dom` … `exists_universal_halting_gap`). Nothing a sibling does is missing.
- **`Becoming.lean` / `check_becoming.py`.** Five imports. `CORE` grew from 537 to 542 by exactly the five names, once each. `INSTANCES` (12) and `APPLICATIONS` (7) are unchanged. No direct import of any of the five new modules, of `TreeSubcritical` (now `Becoming.TreeWeb`) or of `TreeThreshold` is in `INSTANCES` or `APPLICATIONS`, and every `Becoming.*` import is in `CORE` (checked by a read-only script).

## A6. Anything else

`git diff --stat BASE PAYLOAD` lists 23 files and the working-tree diff lists four. All are accounted for above. The untracked study folder is outside part A. Two items outside the diff are under S1 and S2.

## Findings by grade

### FALSE

**F1.** `description-complexity/KolmogorovCodes.lean`, header bullet (PAYLOAD, from the halt lane's REGISTRY):
- **As written:** "**Universal members for the two pairings of this module** (`exists_universal_of`)".
- **What the Lean says:** the pairings `word` and `word'` are defined in the core (`DescriptionComplexity.lean:156`, `:204`), not in this module. This module proves `exists_universal_word : ∃ U, Universal codeRun U word` and `exists_universal_word'`. The core now has a third pairing, `word''`, whose instance is in `KolmogorovPairing`.
- **Replacement:** "**Universal members for two of the core's pairings, `word` and `word'`** (`exists_universal_of`)". The bullet's later sentence already points to `KolmogorovPairing` for the third.
- Low stakes.

### OVERSTATED

**O1.** `theories/becoming/results/data/regions.json`, the record entry `reach-on-a-web-of-bounded-degree-falls-geometrically-below-one-over-the-degree`:
- **As written:** the note "WebSubcritical: reach on a web of bounded degree, below the kept share one over the degree (row MP6 web, 05)", composed from the record draft's title.
- **What the Lean says:** every bound of `WebSubcritical` needs `one : OneLink ups` (`target_bound`, `source_bound`, `shell_mass_le`, `reached_total_bound`, `connected_total_bound`), and `Walls.shared_wall` shows the bound failing without it. What falls geometrically is first-arrival mass at distance `n` (`target_bound`). Reached mass has only a uniform total bound (`reached_total_bound`).
- **Replacement:** "WebSubcritical: first arrival on a web of bounded in-degree where each position names at most one link, below the kept share one over the degree (row MP6 web, 05)".
- The same holds for the draft's `title` and, in its "falls geometrically" for reach, for the record id. The id is the lane's and is pinned in the manifest, so I only flag it to the web lane and the integrator.

**O2.** `becoming/README.md`, `WebSubcritical` row (PAYLOAD):
- **As written:** "the mass of some first arrival at n and the sum of first-arrival masses over any repetition-free formation list each satisfy the scaled bound `S (Δp)^n D^N`".
- **What the Lean says:** `source_bound` and `shell_mass_le` bound the mass **times `(p+q)^n`**: `… * (p + q) ^ n ≤ srcs.length * (Δ * p) ^ n * (p + q) ^ N`. "Scaled" leaves the factor `D^n` for the reader to supply, and read literally it drops it. Also, "the mass of some first arrival at n" is `sourceEvent`'s mass. It equals the mass of `∃ b, exactly … n b` only under `covers` and `starts` (`sourceEvent_iff`), which the row does state.
- **Replacement:** "… each, multiplied by `D^n`, is at most `S (Δp)^n D^N` (`source_bound`, `shell_mass_le`)".

### UNCLEAR

**U1.** `becoming/Becoming/DescriptionComplexity.lean`, "Two pairings" bullet (the clause added by hand at PAYLOAD):
- **As written:** "Both it and `DescriptionPairing.word''_overhead` call one lemma for the index packed under the input (`size_pack_le`)."
- **Problem:** "it" is grammatically `word'`, a pairing, which calls nothing. The callers are `word'_overhead` and `word''_overhead`.
- **Replacement:** "`word'_overhead` and `DescriptionPairing.word''_overhead` both call one lemma for the index packed under the input (`size_pack_le`)."

**U2.** `DescriptionComplexity.lean`, Scope paragraph:
- **As written:** "so for a certifier sound under that member the length-first silence bound applies."
- **Problem:** this is true, but unnamed and unquantified.
- **Replacement:** "so a certifier sound under that member is silent on every input from `H + size H + 1` on, where `H = size s + 2·size (size s) + 1` (`SchemeUniversal.scheme_chaitin_limit`)."

**U3.** `description-complexity/KolmogorovPairing.lean`, header:
- **As written:** "Some code is universal under `word''`, diverges on the word formed by pairing its chosen successor-after code number with itself, admits no total output table on paired words, and has no code deciding its halting."
- **Problem:** in this module's header, the sentence reads as this module's result. It is `KolmogorovHalting.exists_universal_halting_gap`, proved in a module that imports this one. This module proves only `exists_universal_word''`.
- **Replacement:** "This module proves that some code is universal under `word''` (`exists_universal_word''`). `KolmogorovHalting.exists_universal_halting_gap` shows that such a code diverges on the word …, admits no total output table on paired words, and has no code deciding its halting."

**U4.** `becoming/Becoming/SchemeUniversal.lean`, header:
- **As written:** "`scheme_chaitin_limit` gives silence at every threshold at least h + size h + 1".
- **What the Lean says:** the statement is `∀ n, h + size h + 1 ≤ n → ∀ y, ¬ Computes scheme s n y`, which is silence on every **input** `n` at least that number.
- **Replacement:** "`scheme_chaitin_limit` shows that s gives no output on any input n ≥ h + size h + 1".

**U5.** `becoming/Becoming/TreeWeb.lean`, header:
- **Working tree, as written:** "Thus for all natural p, q and n, the tree's first-moment bound is the in-degree-two case of `WebSubcritical.target_bound`: its first-arrival event at distance n is root reach at step n."
  - **Problem:** this is true, but the header never says that this module declares `Becoming.TreeThreshold.share_le_first_moment` in a reopened namespace at its end. Nor does it say which theorems discharge `target_bound`'s premises. A reader looking for the theorem by name finds it only by grep.
  - **Replacement:** "… is the in-degree-two case of `WebSubcritical.target_bound`, with its premises given by `treeUps_degree` and `treeUps_oneLink`; this module ends by declaring it under its old name, `Becoming.TreeThreshold.share_le_first_moment` (the namespace is reopened)."
- **PAYLOAD sentence ("… so `WebSubcritical.target_bound` applies to the root with in-degree two …"):** this is true, since the premises are proved in the file. It would be clearer as "its premises hold on the tree (`treeUps_degree`, `treeUps_oneLink`), but no theorem here states that instance."

**U6.** `becoming/Becoming/WebSubcritical.lean`, header first bullet:
- **As written:** "If `OneLink ups` holds (each position names one link up to reversal)".
- **What the Lean says:** `OneLink` is "at most one": `∀ a b a' b' i, (a,i) ∈ ups b → (a',i) ∈ ups b' → …`, which holds vacuously for an unused position. The README row says "at most one link".
- **Replacement:** "(each position names at most one link up to reversal)".

**U7.** `becoming/Becoming/TreeThreshold.lean`, header (fold):
- **As written:** "no other proof calls this equality."
- **Problem:** "other" has no antecedent. The only call of `moment_closed` is its own recursive step. The owner asked for "no proof calls it now".
- **Replacement:** "no proof outside its own induction calls this equality now."

**U8.** `becoming/README.md`, `TreeWeb` row: an optional point for the owner's item 5, not a condition. The row does not say that the web is `WebEnsembles`'s kept-links web. `reach` is `Law.orbit (keptThreshold (fun _ => 1) (treeUps n) w) (leaves n)` with `WebEnsembles.keptThreshold`, and `WebSubcritical.Web` is an `abbrev` of the same shape, so the join to `WebEnsembles` is proved. `TreeThreshold`'s header says so; the row could add "(the kept-links web of `WebEnsembles`, by `keptThreshold`)".

### STALE

**S1.** `representation/Representation/Perron.lean`, header lines 19–21 and 83–86. This file was not edited by the payload; it is offered to its owner in perron3's REGISTRY.
- **As written:**
  - "Mathlib's own `Matrix.linftyOpNormedRing` and `Matrix.IsPrimitive` are not compiled at this pin".
  - "once … `LinearAlgebra.Matrix.Irreducible.Defs` are compiled at the pin, two bridges are owed: … and `Matrix.IsPrimitive M` is the premise spelled out here".
- **What now holds:** `PerronIrreducible` imports `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs` and compiles at the pin (`payload-mathlib.txt`: exit 0). `PerronIrreducible.primitive_iff_positive_power : M.IsPrimitive ↔ (∀ i j, 0 ≤ M i j) ∧ ∃ k > 0, ∀ i j, 0 < (M ^ k) i j` is the second of the two owed bridges. Line 81's "the irreducible but imprimitive case … not proved there either" is literally still true of `PerronGap`, but it is now proved in `PerronIrreducible`.
- **Replacement (for the owner):** "`Matrix.IsPrimitive` now compiles at the pin, and `Representation.PerronIrreducible.primitive_iff_positive_power` identifies it with the premise spelled out here; the bridge to `Matrix.linftyOpNormedRing` is still owed."
- INSTALL's "none is false as it stands" should except this file, and its "Later pieces" item should say that one of the two bridges is taken.

**S2.** `becoming/becoming-verification.json`, the generated core receipt:
- **As written:** it still names `Becoming.TreeThreshold.share_le_first_moment` (with an empty use list, l. 198073 and 198280) and the removed `reached_le_moment` as `TreeThreshold`'s.
- This is the train's to regenerate, as INSTALL item 1 says (the receipt must find the theorem elaborated in `Becoming.TreeWeb`). It is not a hand edit to make.

### Pending

**P1.** The fold is not yet a commit: `git status` shows the four files modified and uncommitted. The owner's condition "keep the fold as a separate last commit" is therefore not yet met. INSTALL's "the last commit of the branch is the fold" is not yet true. The commit structure is ready, since PAYLOAD (`70f079ef1d`) is the without-fold state and the fold touches only the four files.

## The owner's conditions (`lanes/tree/OWNER-YES.md`) on the placed files

1. **`WebSubcritical`'s independent read is ready first: met, with a note.** `lanes/web/READ-2.md` says "Ready". The placed file differs from the hashed copy only in `connected_total_bound`'s docstring, which I checked true.
2. **The fold is read by someone who did not write it: met.** The tree lane's READ-2 read the overlay. This read covers the placed files: `TreeWeb`, `TreeThreshold` and `TreeSubcritical` are byte-identical to the tree overlay.
3. **Statements byte for byte, shown by the lister: met.**
   - `share_le_first_moment`'s two lines are identical to BASE.
   - `TreeThreshold` loses exactly the four declarations and keeps everything else in order.
   - `TreeSubcritical`'s lister is identical, and only its import changed.
   - At PAYLOAD both are unchanged except one `TreeThreshold` docstring paragraph.
4. **The single-link premise is discharged inside `TreeWeb`, not a premise of the tree's law: met** (`treeUps_oneLink n` is passed to `target_bound`).
5. **A separate last commit: not yet met** (P1).
6. **What stays in `TreeThreshold` (§2): met.**
   - `moment_closed`, `moment_succ` and their callees stay. The header clause that no proof calls `moment_closed` is true; see U7 on its wording.
   - The three helpers are gone with no caller left anywhere in the Lean tree.
   - `ConditionalWeights.mass_le_of_entries` is untouched.
7. **Places in `TreeThreshold.lean` and `becoming/README.md` (§3): met.**
   - The header bullet now tells what stands and has the pointer sentence.
   - The line-68 sentence is removed.
   - The docstrings at 423 and 495 went with their declarations.
   - README rows 515 and 520 are rewritten and checked true.
   - Records, the chapter line and generated pages are outside part A.

## Coverage

- **Read in full:** the fold diff (`TreeThreshold`, `TreeSubcritical`, `TreeWeb`, README); `TreeWeb.lean` header at PAYLOAD and in the working tree, and its tail; the `TreeThreshold` header (l. 1–90) and its moment section; the `TreeSubcritical` header and `subcritical_rate`.
- **Lister run on:** `TreeThreshold` and `TreeSubcritical` at BASE, PAYLOAD and the working tree; `DescriptionComplexity` and `DescriptionPairing` before and after the overhead commit and in the working tree; the seven new files.
- **Headers read in full, and checked against every statement they name:** `HaltingGap`, `SchemeFamily`, `SchemeUniversal`, `WebSubcritical`, `PerronIrreducible`, `KolmogorovHalting`. For these I also read the definitions behind the claims: `tagStep`/`schemeRun`, `FirstZero`, `RecValue`, `universalIndex`, `succAfter`, `OneLink`, `Covers`, `ClosedAt`, `EdgePhases`, `Universal`, `Sound`, `ZeroGate`, `Decides`, `DiagonalPrecomp`, `Listing`.
- **Pointer diffs read sentence by sentence:** the seven files of A3. I also grepped the Perron headers for not-proved lists, which led to S1.
- **Registration:** the full diffs of `Becoming.lean`, `check_becoming.py` (lists compared by script), `lakefile.toml`, `lean-architecture.json`, `periphery-manifest.json` (compared with siblings), `regions.json` and both checkers (diffed against their siblings, SCOPE read sentence by sentence).
- **Hashes and `cmp`:** placed files against lane overlays.
- **Not read:** proofs beyond the fold's and the overhead lemma's. Records, chapters, crosswalk, INSTALL's batch steps and the study folder's own pages belong to part B. I read INSTALL only where it bears on S1 and P1.
- **Not run:** no `lake`, build, checker, gate or test. The build evidence is the receipts in SF (`payload-scratch-build.json`, `fold-scratch-build.json`, `payload-mathlib.txt`), which I did not re-derive.

## Confirm of the corrections

*Same reader, 30 November 2026. Read only: no build, no repository file changed. The states read: `70f079ef1d` (PAYLOAD), `1ea721a423` (the follow-up with the wordings) and the uncommitted fold on top of it. The lister outputs are in `read-A/confirm/`.*

**Verdict: the Lean-side text can go to the integrator.** Every finding was taken. Each new sentence is true of the Lean. No statement changed beyond the fold's own removals and its one addition. One optional wording point, in a registration note, is in (4).

### (1) The findings, one by one

- **F1: taken as meant.** `KolmogorovCodes`: "**Universal members for two of the core's pairings, `word` and `word'`** (`exists_universal_of`)". True: both pairings are defined in `DescriptionComplexity`, and their instances here are `exists_universal_word` and `exists_universal_word'`.
- **O1: taken otherwise; sound.** The record id is kept, as the coordinator said. The `regions.json` note is now: "WebSubcritical: where a step keeps one link and at most Δ links enter a formation, first arrival at distance n weighs at most (Δp/(p+q))^n of the courses (row MP6 web, 05)".
  - It now carries both premises of `target_bound`: `OneLink ups`, and `deg : ∀ a, (ups a).length ≤ Δ`.
  - It now speaks of first arrival, not reach.
  - It is true: `μ · (p+q)^n ≤ (Δp)^n · (p+q)^N` says the first-arrival mass is at most `(Δp/(p+q))^n` of the total course mass `(p+q)^N`.
  - The JSON still parses. For one optional point on "keeps", see (4).
- **O2: taken as meant.** README `WebSubcritical` row: "…each, multiplied by `D^n`, is at most `S (Δp)^n D^N` (`source_bound`, `shell_mass_le`)". True to both statements.
- **U1: taken as meant.** `DescriptionComplexity`: "The proofs of `word'_overhead` and of `DescriptionPairing.word''_overhead` call one lemma for the index packed under the input (`size_pack_le`)". True: both proofs call it.
- **U2: taken as meant.** `DescriptionComplexity` Scope: "…so a certifier `s` sound under that member gives no output on any input `n ≥ h + size h + 1`, where `h = size s + 2 * size (size s) + 1` (`SchemeUniversal.scheme_chaitin_limit`)". True to `scheme_chaitin_limit`.
- **U3: taken as meant.** `KolmogorovPairing`: "This module's `exists_universal_word''` supplies the universal code used by `KolmogorovHalting.exists_universal_halting_gap`. That theorem, in `KolmogorovHalting`, proves that some code universal under `word''` gives no output on the word formed by pairing its chosen successor-after code number with itself, admits no total output table on paired words, and has no code deciding its halting."
  - True: the proof begins `obtain ⟨U, hU⟩ := exists_universal_word''`.
  - Each clause matches a conjunct of the statement: `¬ Halts … (word'' (succAfter U) (succAfter U))`, `¬ ∃ T …`, and `¬ ∃ d, Decides …`.
- **U4: taken as meant.** `SchemeUniversal`: "`scheme_chaitin_limit` shows that s gives no output on any input n ≥ h + size h + 1". True.
- **U5: taken, in both states.**
  - At `1ea721a423`, without the fold, it reads: "…and the premises of `WebSubcritical.target_bound` hold on the tree (`treeUps_degree`, `treeUps_oneLink`); no theorem here states that instance, and `TreeThreshold`'s own first-moment bound is not derived from it here." True of that state: nothing in the file applies `target_bound`.
  - With the fold, it reads: "…its first-arrival event at distance n is root reach at step n (`exactly_root`), and `treeUps_degree` and `treeUps_oneLink` give its two premises. The module ends by declaring that bound as `Becoming.TreeThreshold.share_le_first_moment`, in that namespace, reopened." True: the proof passes those two terms as `deg` and `one`, and the reopened namespace is at lines 686–699.
- **U6: taken as meant.** `WebSubcritical`: "(each position names at most one link up to reversal)". True to `OneLink`.
- **U7: taken as meant, in the fold.** `TreeThreshold`: "no proof outside its own induction calls it now". True: the only call of `moment_closed` is its own recursive step at line 465.
- **U8: taken as meant.** README `TreeWeb` row: "binary-tree configurations as courses on `WebEnsembles`' web of kept links". True: `reach` is the orbit of `WebEnsembles.keptThreshold` on `treeUps n`.
- **Not taken, as agreed:** the web record's id, S2 (the generated receipt, which is the train's) and S1 (told in INSTALL.md, which is reader B's to check).

### (2) Text only

- **The follow-up commit.** `git diff 70f079ef1d 1ea721a423` touches six `.lean` files (18+/16− lines), plus the README and `regions.json`. The changed `.lean` files are `DescriptionComplexity`, `SchemeUniversal`, `TreeWeb`, `WebSubcritical`, `KolmogorovCodes` and `KolmogorovPairing`.
  - Every changed `.lean` line lies inside a module docstring; I read all 34 changed lines.
  - For each of these six files, and for `TreeThreshold` and `TreeSubcritical`, the lister output at `70f079ef1d` equals the one at `1ea721a423` exactly.
- **The fold, against `1ea721a423`.**
  - The lister on the working tree differs only in these ways: `TreeThreshold` loses `lines_pos`, `entry_le`, `reached_le_moment` and `share_le_first_moment` (14 diff lines, all removals); `TreeWeb` gains `share_le_first_moment`; `TreeSubcritical` is unchanged.
  - Each of the three lister outputs is identical to the corresponding one I read in part A.
  - The fold's two new wordings, in the `TreeThreshold` header (U7) and the `TreeWeb` header (U5), are the only differences from the tree lane's overlay files (`diff`). So `share_le_first_moment`'s proof is byte-identical to the one the lane reader checked.

### (3) The owner's conditions on the working tree as it stands

- **Four removals from `TreeThreshold`, nothing else: met.** The lister, BASE → working tree, shows only the four removals.
- **`share_le_first_moment`'s two statement lines byte for byte: met.** `TreeWeb.lean` lines 692–693 are `theorem share_le_first_moment (p q n : Nat) :` and `    reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n`, the same as BASE.
  - They sit in `namespace Becoming.TreeThreshold`.
  - The proof calls `target_bound … 2 … (treeUps_degree n) (treeUps_oneLink n) (leaves n)`, so the single-link premise is discharged inside.
- **`TreeSubcritical` changes only its import: met.** The file diff is `import Becoming.TreeThreshold` → `import Becoming.TreeWeb`, and its lister is identical.
- **No caller of a removed helper: met.**
  - A grep over every `.lean` file under L (excluding `.lake`) finds no `reached_le_moment`, `lines_pos` or `TreeThreshold.entry_le`.
  - `share_le_first_moment` appears only at its declaration in `TreeWeb`, its caller in `TreeSubcritical` (line 136, under `open TreeThreshold`) and two header sentences.
- **A separate last commit: still pending.** The fold is uncommitted on top of `1ea721a423`, which is the without-fold state.

### (4) Newly wrong

Nothing false was introduced.

One optional point, graded UNCLEAR and low, in `regions.json`: in the web record's note, "where a step keeps one link" can be read as "a step keeps (retains) a link". In this module, "kept" means a link the course retains.
- **What the Lean says:** `OneLink` states that each course position names at most one link, up to reversal.
- **Suggested wording:** "where each step names at most one link and at most Δ links enter a formation, …".
- **Origin:** the owner used the same phrase ("a step keeps one link") in OWNER-YES.md, so the note follows the owner's wording; a reader who knows the module will not be misled.
