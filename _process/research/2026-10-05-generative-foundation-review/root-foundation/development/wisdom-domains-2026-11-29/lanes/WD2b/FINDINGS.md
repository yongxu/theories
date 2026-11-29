# WD2b reader findings (Opus reader, read-only; written down by the coordinating session because the reader could not write files)

Verdict: **ready after the listed fixes.** Nothing is wrong; 1–4 should be fixed before landing.

**Checks out:** `arrow` concludes the standard dictator: one voter, fixed before any profile or pair, whose strict preference always gives strict social preference. Pareto is the standard weak one. IIA is standard: `view` equality is agreement on {x,y}, ties included. Profiles are unrestricted (`V → WO A`). All five walls witness what they claim; Borda recomputed: a 6, b 8, then 8 and 6. No imports, no forbidden tokens, hash matches, caps fine, dependency ids exist.

1. **Imprecise** (Lean:17–20, REPORT:3): "siblings by recognition" mislabels. Recognition means one notion under two names; say "siblings, not a union".
2. **Imprecise** (record:86): the Borda item's witness should be `borda_wall`; `borda_reversal` has no Pareto.
3. **Imprecise** (record:107): the walls use the module's own majority, not the pool's. No proof term links them.
4. **Imprecise** (Lean:15–17, record:67–88): no wall for weak-order output or finite electorate, and the tellings don't say so. Cite `JudgingTogether.majority_cycle` for the first. Say the infinite-voter wall needs a free ultrafilter, so it can't be built in the 0-axiom core.
5. **Nits:**
   - Head comment and HOME omit nonempty voters and decidable equality; HOME omits decidable output, which `split_blocs:266` uses.
   - "Ties … left open" (Lean:8, HOME) has no witness. Add a lexicographic rule or reword.
   - Law 5 (record:42) has three sentences.
   - "Second above the third" (record:29) depends on the order of the given alternatives.
   - No 兼听则明 reading anywhere.
   - REPORT lacks the "differs" and "unsure" sections.
   - Status `open` must become `recorded-checked` at landing.
   - `WO` and `Place` duplicate kernel and sibling types; a later join.
