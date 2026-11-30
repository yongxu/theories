Stage 2 for lane `perron3`: push the peripheral spectrum to its classical end.

Your stage 1 is built and kept: a copy is in `R/lanes/perron3/stage1/` (R = tmp/mp-wave2-2026-11-30). An independent reader is reading that copy now; its findings will come to you as a fix pass after this stage. Keep working in `R/lanes/perron3/Representation/PerronIrreducible.lean` (add; change an earlier statement only if you find it wrong, and say so).

What this stage is for. Stage 1 gives the exact condition in the form "`ω ^ ℓ = 1` for every return length `ℓ` at `i₀`". The classical theorem says more: the return lengths have a greatest common divisor `h` (the period), the peripheral eigenvalues are exactly `ρ` times the `h`-th roots of unity, the web is primitive exactly when `h = 1`, and the kinds fall into `h` classes that the web permutes in a cycle. The scout left these out as costly; your stage 1 took fourteen minutes, so they are asked now. All rules of the brief hold (write only inside `R/lanes/perron3/`; Lean only through `R/mpq.sh R/lanes/perron3/run.sh file` and `… axioms`, one run at a time; standard axioms only; no `private`; warnings are errors; before importing a Mathlib module check that its `.olean` exists under `ML/.lake/packages/mathlib/.lake/build/lib/lean/`). Do not spawn subagents.

## Targets

A. **The period.** For an irreducible `M` and a kind `i₀`, a natural number `period M i₀` (define it as you find cleanest; for example the least positive number that is the gcd of finitely many return lengths, or a `Nat.find`) with: it is positive; it divides every `ℓ > 0` with `0 < (M ^ ℓ) i₀ i₀`; and it is attained (it is the gcd of finitely many return lengths, or: every common divisor of all return lengths divides it). State the two properties that pin it down, so that a reader sees it is the greatest common divisor of the return lengths.
B. **The peripheral eigenvalues are `ρ` times the `h`-th roots of unity.** For irreducible `M` and `ω : ℂ`: `(‖ω‖ = 1 ∧ ∃ u, u ≠ 0 ∧ M.map ↑ *ᵥ u = ((ρ : ℂ) * ω) • u) ↔ ω ^ period M i₀ = 1`, by `peripheral_iff_closed`. And for `lam : ℂ`: `lam` is an eigenvalue of modulus `ρ` iff `lam = ρ * ω` with `ω ^ period M i₀ = 1`.
C. **The period does not depend on the kind**: `period M i = period M j` for irreducible `M`.
D. **There are exactly `h` of them.** In the form you can state cleanly with what is compiled at the pin: for example a bijection between the peripheral eigenvalues and `rootsOfUnity (period M i₀) ℂ` with Mathlib's count of the complex roots of unity, or `Set.ncard {lam | peripheral} = period M i₀`. Say exactly what you state.
E. **Primitive exactly when the period is one.** `M.IsPrimitive ↔ M.IsIrreducible ∧ period M i₀ = 1`. The direction from period one needs that a set of positive lengths closed under addition whose gcd is one contains every large enough length (prove that lemma on its own, in naturals; from two consecutive members `s`, `s + 1` every `n ≥ s * s` is a member), and then walks through `i₀`. With stage 1's `primitive_only_one` this gives: an irreducible web has `ρ` as its only peripheral eigenvalue exactly when some power of it is entrywise positive.
F. **The cyclic classes.** For irreducible `M` with period `h`: a map `cls : ι → ZMod h` (or into `Fin h`, as is cleaner) with `0 < M i j → cls j = cls i + 1`, onto, so every edge goes from a class to the next. Say in the docstring that this is the cyclic structure in the form of a labelling; the block form of the matrix after a permutation of the kinds is not stated.
G. The walls and instances brought to the new form: the swap has period `2`; the cyclic shift on `Fin (n + 1)` has period `n + 1`; a primitive example has period `1` (for instance the stock `Perron` golden step `!![2, 1; 1, 1]` or any with a positive entry on the diagonal: a web with `0 < M i i` for one kind has period one, which is worth stating as a lemma).

If a target resists, finish the others and report it with the obstacle. B, C and E matter most; D and F are the first to drop.

Header: bring it to what is now proved; what stays not proved is simplicity as a root of the characteristic polynomial, the block form after a permutation, the reducible case, Gelfand's formula for a matrix without a positive eigenvector.

## Report

Write `R/lanes/perron3/REPORT-2.md` in the brief's report form for the stage-2 additions (and name any stage-1 statement you changed), give its text as your final answer, with the file's sha256, the last build's verdict and the axioms.
