# Lane perron3, stage 1: independent read 1
*AI-written, 30 November 2026. The reader is an Opus agent that did not write the Lean (a GPT Astra implementer did). It built nothing and changed no repository file.*

**perron3 stage-1 statement read (`stage1/Representation/PerronIrreducible.lean`, sha `f8a2fd47…`, the same hash the report gives)**

The Lean is sound as stated. All ten frozen targets are met. The findings below are docstring and tidiness points; none is a false statement.

### Findings

1. **`primitive_only_one`, its docstring.** Kind: docstring-overclaims (it says too little and is garbled). Severity: medium.
   - "only one satisfies all return equations at a vertex" does not say *which* value. It should say "only `ω = 1`".
   - The docstring never mentions the second conjunct, `(‖ω‖ = 1 ∧ ∃ u ≠ 0, A u = (ρω) u) ↔ ω = 1`.
   - Target 7 asked the docstring to say that this corollary does *not* give the strict dominance with a computable gap. The docstring only says what the stock gives: "PerronGap.primitive_dominance gives strict dominance through the computable gap of PerronGap.primitive_strict". It never says what this theorem lacks.
   - The second conjunct also follows in one line from the stock `primitive_dominance`: `‖ρω‖ = ρ` rules out `ρω ≠ ρ`. The docstring could say so.
   - The proof itself is not a reproof and not a re-routing. It uses returns at `k` and `k+1` (`hc k`, `hc (k+1)` via `positive_incoming` and `walk_append`), then `peripheral_iff_closed`. That is fine.
   - Fix: "…only `ω = 1` meets the return equations, and so `ρω` is a peripheral eigenvalue only at `ω = 1`. Unlike the stock `PerronGap.primitive_dominance` (via `primitive_strict`), this gives no strict bound `‖λ‖ < ρ` and no gap."

2. **`rotated_generalized`, the premise `hω : ω ≠ 0`.** Kind: stops-short (a premise that can be dropped). Severity: low.
   - The theorem already takes `h : M.IsIrreducible` and `p : EdgePhases M ω φ`.
   - `positive_incoming` gives an edge `j → i`. Then `p.edge` gives `φ i = ω * φ j`, and `‖φ i‖ = 1` forces `ω ≠ 0`.
   - End form: drop `hω` and derive it inside the proof. The docstring's "with nonzero advance" then goes away too.

3. **`fixed_vertex_wall`, the clause `¬ swapFixed.IsIrreducible`.** Kind: other (the wall leans on the theorem it walls). Severity: low.
   - The clause is proved by contradiction through `peripheral_iff_closed` itself (lines 480–482). This is valid logic: the failing conclusion is shown directly, by the eigenvector `![1,-1,0]` and the return `(swapFixed^1) 2 2 > 0` with `(-1)^1 ≠ 1`. Every other premise is met: nonnegative, nonempty, the ones at rate 1, `‖-1‖ = rate`.
   - But the wall's "reducible" clause is then not independent evidence.
   - Optional fix: prove reducibility directly. No power has a positive entry from kind `2` to kind `0` (`swapFixed ^ k` keeps block form).

4. **Imports.** Kind: other. Severity: low.
   - `Mathlib.Analysis.Complex.Arg` is imported, but nothing from it is used. `weighted_sum_phase` goes through `sameRay_iff_norm_add`, not `Complex.norm_add_eq_iff`.
   - The brief allowed only `PerronPrimitive`, `Irreducible.Defs`, `Complex.Order`, and `Int.GCD` "only if you use it". `pow_gcd_eq_one` and `Nat.gcd` probably do not need `Mathlib.Data.Int.GCD`.
   - Fix: remove both imports, or check that each is needed.

5. **`cycle_peripheral`, the row RS sentence in its docstring.** Kind: docstring (incomplete, not overclaiming). Severity: low.
   - It is marked as a recognition, and nothing in the proof calls RS. That is correct.
   - The brief also asked it to say that the RS file is stored text outside the build, so nothing calls it. "stored" only half says this.
   - Fix: "…a recognition, not a proof term: `ResidueSpectrum.lean.txt` is stored text outside the build."
   - The recognition itself is consistent. `cycle` is in composition form (`(A u) i = u (i+1)`, one 1 per row), as RS's `f ∘ T` is. RS's `c ≠ 0 ∧ CompEigen ↔ c^(n+1) = 1` at a single cycle matches `‖ω‖ = 1 ∧ eigen ↔ ω^(n+1) = 1`.

6. **Missing docstrings.** Kind: other. Severity: low.
   - The core theorems have no docstring: `irreducible_perron`, `irreducible_unique`, `irreducible_left`, `irreducible_generalized`, `peripheral_iff_closed`, `peripheral_spectrum`, `two_return_gcd`, and all the walls (`swap_return_wall`, `identity_irreducibility_wall`, `fixed_vertex_wall`).
   - A generated page will show bare signatures for the module's main results.
   - Fix: one line each. For the walls, say which premise each drops and which theorem it walls: `swap_return_wall` walls `primitive_only_one`'s positive power; `identity_irreducibility_wall` walls `irreducible_unique` and `irreducible_generalized`; `fixed_vertex_wall` walls the forward direction of `peripheral_iff_closed`.

7. **Two restatements asked for by the brief.** Kind: trivial-or-repacking. Severity: low, no action needed.
   - `primitive_iff_positive_power` is literally `Matrix.isPrimitive_iff M` (target 10).
   - `two_return_gcd` is `pow_gcd_eq_one.mpr ⟨hc _ ha, hc _ hb⟩` (the two-length corollary of target 5).
   - Both are fine as bridges, but they are re-packings, not new content.

8. **Report's call table.** Kind: join-not-by-proof-term (in the report only). Severity: low.
   - The report lists `Fin.natCast_eq_zero` as a call of `cycle_return_iff`, but it is not in the proof text (`simp [hd]` may use it inside).
   - The table is headed "principal proof calls", so this is a nit. Every other call I checked is in the proof text.

### Read and found sound as stated

- **`weighted_sum_phase`.** True as stated, including at `s = 0`: then `∑ aⱼ‖zⱼ‖ = 0`, so `zⱼ = 0` where `aⱼ > 0`, and both sides are 0. The proof splits off `j` and uses the two-term `SameRay` equality, then cancels `aⱼ ≠ 0`. I found no finite-sum form in Mathlib at the pin: the only near lemma is the two-term `Complex.norm_add_eq_iff`, and greps for `norm_sum_eq*`, `sum_norm_eq*` and `SameRay` with sums found nothing.
- **`irreducible_iff_walks`, `shift_nonneg`, `pow_le_shift_pow`, `shift_positive_power`, `shift_eigen_iff`, `positive_incoming`.** Target 1 is met as frozen: no binomial theorem; the maximum of the pairwise witness lengths.
- **The four calls at `1 + M` (target 2).** Each is a genuine proof-term call of the named stock theorem, with no new compactness argument:
  - `irreducible_perron` calls `exists_pos_eigen_of_primitive` at `1 + M`. `rate_eq_of_eigen` at `M` identifies the rate. `0 < ρ` comes from a new short argument (a positive incoming edge times a positive `v`), which is needed because `s - 1` could otherwise be `≤ 0`.
  - `irreducible_unique` calls `pos_eigen_unique_of_primitive`.
  - `irreducible_left` calls `primitive_left_eigen`, then a transpose of `1 + M`.
  - `irreducible_generalized` calls `primitive_generalized` with a correct matrix identity, `(1+M)↑ − (1+ρ)•1 = A − ρ•1`.
- **`wielandt_phase`.** Every premise is visible: `M.IsIrreducible`, positive `v` with `M v = ρ v`, `u ≠ 0`, `A u = λ u`, `‖λ‖ = ρ`. The conclusion is moduli `= c·vᵢ` with `c > 0`, no zero coordinate, and phase `u_j/‖u_j‖ = (λ/ρ)(u_i/‖u_i‖)` on each edge `i → j` (`M i j > 0`). That direction matches the row equation `λuᵢ = ∑ M_ij u_j`. Route: `ρ|u| ≤ M|u|`, paired with the positive left eigenvector to force equality, then `irreducible_unique`, then `weighted_sum_phase`. Correct.
- **`ClosedAt`, `EdgePhases`, `walk_append`, `phase_along_walk`, `phases_of_closed`, `phase_mulVec`, `rotate_eigen`.** `phases_of_closed` derives `‖ω‖ = 1` from a positive-length return. `ClosedAt` at length `0` is harmless.
- **`peripheral_iff_closed`.** The exact iff at one kind. The left side asks for a nonzero eigenvector and `‖ω‖ = 1`. The right side contains no modulus; unit modulus is derived in the backward direction. Both directions check.
- **`peripheral_spectrum`.** Arbitrary `λ` with `‖λ‖ = ρ` and a nonzero eigenvector, iff `λ = ρω` with `ClosedAt`. Unit modulus is derived, not assumed. "Peripheral" is justified by the stock `eigen_abs_le_rate` (`‖μ‖ ≤ rate` for every eigenvalue), though the file does not cite it.
- **`rotation_iff`.** Exact for every `μ`, in both directions, via `ClosedAt M i₀ ω⁻¹`. Claims nothing beyond the statement.
- **`rotated_generalized` and `peripheral_line`.** The conjugation `D(ωB) = CD` checks on the diagonal and off it, and pushes through `^m` by `SemiconjBy.pow_right`. `peripheral_line` gives the exact iff with the line through `φ·v` for the constructed `φ`; the reverse direction holds already at `m = 1`.
- **`swap_parity` and `swap_return_wall`.** Irreducible, no positive power, `ClosedAt swap2 0 (-1)`, and the eigenvector at `-1` obtained *through* `peripheral_iff_closed`. This makes the stock `swap_wall`'s eigenvalue a case of the theorem.
- **`identity_irreducibility_wall`.** Meets every premise of `irreducible_unique` except irreducibility: positive `v` at rate 1, and a nonnegative nonzero `(1,0)` at the rate, linearly independent of `v`. It calls the stock `identity_wall`.
- **`cycle`, `cycle_power`, `cycle_irreducible`** (including `n = 0`), **`cycle_rate`, `cycle_return_iff`, `cycle_peripheral`.** `cycle_peripheral` is a genuine call of `peripheral_iff_closed`.
- **The five generated theorems** (`EdgePhases.unit`, `EdgePhases.edge`, `ClosedAt.congr_simp`, `swapFixed.eq_1`, `cycle.eq_1`) are what the report says. 34 written theorems plus these 5 makes 39, matching the axiom log.
- **The header's not-proved list** matches the brief: period as the gcd, the eigenvalue count, cyclic block form, characteristic-polynomial simplicity, the reducible case, Gelfand's formula, and the converse to a positive power. The header's positive sentences say no more than the Lean.
- **Axioms and `private`.** The axiom log is `[Quot.sound, Classical.choice, propext]`, the three standard axioms. There is no `private`. The build log is just `exit 0`.
- **The report's per-target account** (targets 1–10) is accurate, apart from the docstring wording in finding 1.

### Verdict

Ready after the listed fixes. Finding 1 is the only one of substance; findings 2–6 are small, and 7–8 need no action in the Lean.

### What I did not read

- I did not build or run anything. The build and axiom results are the implementer's logs; I checked the proofs by reading.
- I did not read the stage-2 file under `Representation/`. Its hash, `c91863f7…`, differs from the stage-1 copy I read, and the lane's runner compiles that file, not the stage-1 copy.
- I read the stock only at the declarations called. I did not read the scout's report beyond its Mathlib and RS sections.
- I did not open `ResidueSpectrum.lean.txt`. Its statement is taken from the scout's quotation.
- I did not check the lane-local symlinks the report says the axiom check needed.
