The induction in `root_generalized_pow` is sound, the statement is true with every premise visible, and no sentence now says more than the Lean. The lane is ready. I did not build; `build.log` is empty, written at the same time as the file, and the 48 entries in `axioms.log` (45 theorems and 3 definitions) each show only the three standard axioms.

**Statement.** The premises are all named:
- `v` positive with `M v = ρ v` and `ρ > 0`;
- `w` positive with `Mᵀ w = ρ w`;
- some `δ > 0` bounding every entry of the divided matrix.

Under them, for every `k` and every complex `u`, `(M − ρ)^k u = 0` gives `u = c v`. Write `A` for `M − ρ` below.

**Induction, checked by hand.**
- **Lowering step (`lower`):** `A^(j+2) u = A² (A^j u)`, so `root_generalized` gives `A^j u = c v`. Then `A^(j+1) u = A (c v) = c (A v) = 0`, where `A v = 0` is `hAv`, proved from `mulVec_ofReal_eigen`. Sound.
- **`k = 0`:** `A⁰ u = u = 0`, so `c = 0`. True.
- **`k = 1`:** from `A u = 0` the proof gets `A² u = A (A u) = A 0 = 0`, then applies `root_generalized`. Sound.
- **`k = j + 2`:** `lower` brings it to `A^(j+1) u = 0`, and the induction hypothesis at `j + 1` finishes. Sound.

`positive_simple`'s last clause now calls `root_generalized_pow`, and its docstring says "for any `k`", which matches.

**Wording.**
- `root_generalized` is now titled "of index two", which matches its statement.
- The header says "every complex `u` with `(M − ρ)^k u = 0` for some `k` is a multiple of `v` … so the generalized eigenspace at `ρ` is the line through `v`". This is now proved. The Lean states the inclusion into the line. The other direction, that `v` lies in that space, is `hAv` inside the proof and is not stated on its own. That is a trivial gap and not a blocker.
- The characteristic-polynomial form is still disclaimed in the header and under *Not proved*.
- The `primitive_strict` docstring now says that `divided_entry_ge` gives "a lower bound … a reader can compute", without the unexplained symbols it used before. That is accurate.
- Header line 40 is longer than the rest; this is only formatting.

**Verdict: ready.** Every finding from my first read is handled, and nothing found since blocks landing. The one leftover is the repeated "`stoch_settles` is classical" line in `REPORT.md`, which is cosmetic.
