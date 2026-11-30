# Lane perron3: the record at its whole claim

*AI-written, 30 November 2026, by the lane's reader (Opus), who wrote none of the Lean. For the implementer to check against the placed Lean. Only `record-draft.json` in this folder changed; the copy before this pass is `reader/record-draft.before-full-claims.json`.*

Record `irreducible-web-outer-eigenvalues-are-rate-times-period-roots-positive-power-iff-period-one`. Placed Lean: `experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation/PerronIrreducible.lean`, sha256 `551284d2…6ebd3`, the bytes all three reads covered.

## Statement, old

For a finite nonempty irreducible nonnegative real matrix, the return lengths at every vertex have the same positive gcd h. Its eigenvalues of modulus the rate ρ are exactly ρ times the h-th roots of unity, h distinct values. Some positive exponent gives an entrywise positive power iff h = 1.

## Statement, new

Let M be a real square matrix on a finite index type with decidable equality. Write ρ for its rate (the stock rate of the step M acting on real profiles), call a complex λ an eigenvalue when some nonzero complex vector u has A u = λ u, A being M with its entries read as complex numbers, and call the period at a kind i the greatest common divisor of all k ≥ 0 with (M^k)_ii > 0. For every such M the period at i divides every such k, every common divisor of them divides it, and a complex ω has ω^k = 1 for every such k exactly when ω raised to the period is 1. If M is entrywise nonnegative, then from some length on, the k with (M^k)_ii > 0 are exactly the multiples of the period at i. If M is irreducible in Mathlib's sense (entrywise nonnegative, and every ordered pair of kinds i, j has (M^k)_ij > 0 for some k > 0), the period is positive and the same at every kind, and, with h the period at a chosen kind i₀, some map from the kinds onto the residues modulo h gives each kind j the residue of every k with (M^k)_{i₀ j} > 0 and adds one along every positive entry M_ij. If M is irreducible and the index type is nonempty, then ρ > 0 and M has an entrywise positive eigenvector at ρ; at any chosen kind i, a complex λ is an eigenvalue with modulus ρ exactly when λ = ρω for some ω with ω raised to the period at i equal to 1, and these λ form a finite set with exactly as many members as that period; and some power M^k with k > 0 is entrywise positive exactly when every eigenvalue of modulus ρ equals ρ. On a nonempty index type, M is primitive in Mathlib's sense (entrywise nonnegative with an entrywise positive power at a positive exponent) exactly when it is irreducible with period one at any chosen kind. The stock bound puts every eigenvalue at modulus at most ρ, so the eigenvalues of modulus ρ are the outermost.

## What was added to the statement

- **The setting:** a real square matrix on a finite index type with decidable equality, ρ as the stock rate of the step, an eigenvalue as a complex λ with a nonzero complex eigenvector, and the period defined as the gcd of all k ≥ 0 with a positive diagonal entry of M^k.
- **The premise of each theorem told**, with the theorems that need less said apart:
  - For every real matrix: the period's two divisibility laws (`period_dvd_return`, `dvd_period_iff`) and the closed-walk condition as a root of unity of the period's order (`closed_iff_period_root`).
  - For a nonnegative matrix: the eventual closed-walk lengths (`eventual_return_iff_period_dvd`).
  - Under irreducibility: the period's positivity and its independence of the kind (`period_pos`, `period_eq`), and the onto labelling into the residues modulo h, which gives each walk length's residue and adds one along every positive entry (`cyclic_classes`).
  - Under irreducibility on a nonempty index type: ρ > 0 and a positive eigenvector (`irreducible_perron`); the outer eigenvalues as ρ times the period's roots at any chosen kind (`peripheral_spectrum_period`); a finite set with exactly period-many members (`peripheral_ncard`); a positive power at k > 0 exactly when every eigenvalue of modulus ρ equals ρ (`positive_power_iff_only_perron`).
  - On a nonempty index type: primitivity exactly when irreducible with period one at any chosen kind (`primitive_iff_irreducible_period_one`).
- **Irreducibility and primitivity in Mathlib's sense, spelled out** (`irreducible_iff_walks`, `primitive_iff_positive_power`).
- **"Exactly" only at an iff in the Lean.** The old "h distinct values" is now a finite set with exactly period-many members, and the old "iff h = 1" is now two separate equivalences with their own premises.
- **The stock bound** `Perron.eigen_abs_le_rate`, said as what makes the eigenvalues of modulus ρ the outermost.

## Other fields

- **`validation_scope`:**
  - Now names the row's Mathlib-side compile (`payload-mathlib.txt`) with its figures from `assembly/INSTALL.md` "Checked": warnings as errors, the three standard axioms, 112 constants, 61 theorems (54 stated, 7 generated).
  - Now names the three reads, with the confirm of fix pass 2 (verdict ready), the implementer's check of the record, and the assembly readers.
  - Says that the train runs the periphery checker and binds the proof to `representation/perron-irreducible-verification.json`.
  - The old "One reader … checked stage 1, stage 2 …" and "pending at landing" sentences are replaced.
- **`laws`:** missing premises added in law 4 (finite nonempty index type with decidable equality), law 7 (for any real matrix on a finite type; the outer-eigenvalue part needs a nonempty type) and law 10 (finite type with decidable equality). No law's declarations changed.
- **`hypotheses`:** the first item now says which result needs which premise, and spells out Mathlib's two predicates.
- **`history`:** one sentence added to the first entry.
- **Unchanged:** id, dependencies, declaration lists, `does_not_show`, `next_delta` and `correspondence`.

## Found, not changed (for the implementer or the batch)

- The `sha256` pins of the references to `PerronGap.lean` (`ffd698…`) and `PerronPrimitive.lean` (`1e0c7b…`) are the bytes before the row's header pointers. The placed bytes in the worktree are `9162f9d3…` and `0e9f1a86…`.
  - INSTALL.md lists both files as stale for the periphery, and FULL-CLAIMS forbids a reader's edit to a pin.
  - The batch should repin them to the installed bytes at install, as its step 3 says.
  - `Perron.lean`'s pin (`89f802…`) matches the worktree.
- The second history entry reads "Draft pending the periphery receipt at landing." The workflow's last line is "draft; status set to recorded-checked with the periphery receipt at landing". The implementer may restore that wording.
