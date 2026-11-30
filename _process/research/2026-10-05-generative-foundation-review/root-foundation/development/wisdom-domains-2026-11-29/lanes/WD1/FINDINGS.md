# WD1 reader findings (Opus reader, read-only; written down by the coordinating session because the reader could not write files)

Ready after fixes 1–6; 7–12 optional.

**Checks out:** share tending to one told faithfully (`typical_order` bounds ties and reversals by C/n at every horizon; `bet_hedging` an eventual bound below 1/r for every r; no telling claims monotone decay; `above_start_rises` 8/27 then 48/81 recomputed). `kelly` is the even-money growth optimum of (p−q)/S with exact equality, docstring says "even money". Ruin used only where an all-in stake reaches zero. All claimed calls present; `typical` reached through `deviates_bound`. Record within caps (statement 299/300), dependency ids exist, hash matches.

1. **Wrong:** record.json:8 `"status": "open"` is for unmet targets; `recorded-checked` at landing.
2. **Imprecise:** "uniquely maximizes the mean" (head L13–14, docstring L70, HOME, record statement) claims more than `mean_max` (one-step mean). Say "one-step" or add the n-step corollary.
3. **Imprecise:** REPORT L7, L9 never define c and a or say "even money"; nor record law 5. "The growth bound" (HOME) and "the proportional stake" (record) undefined.
4. **Imprecise:** HOME's last sentence and record does_not_show[0] don't say they refute monotone decay; the wall tests a strict event, not `typical_order`'s own event.
5. **Imprecise:** REPORT L27 calls EV17 a recognition; it is a cited neighbour. Cite main's `ConditionalWeights.mass_meetsEach` beside PL's unlanded file.
6. **Imprecise:** 留有余地 and ergodicity appear in no telling. Add a Reading paragraph limited to what is proved: the all-in stake survives only on all-win courses (pⁿ of Sⁿ), any a < c survives every finite course, there is no floor, and the Kelly stake holds back 2q/S. "Ruined on almost every course" is not stated in the Lean.
7. **Nit:** `kelly` and `typical_order` not joined; a short theorem that the Kelly stake ends ahead on a share tending to one would make "growth" do work.
8. **Nit:** unused premises `0<c`, `0<q`, `0<r` (L71, L103, L333).
9. **Nit:** missing walls for `q<p` in `mean_max` and `q≤p` in `kelly`; the flat-mean conjunct of `boundaries` (L356) is bare arithmetic.
10. **Nit (HOME):** C unqualified; no "Lean:" list like neighbours; `survives`, `no_uniform_floor` left out.
11. **Nit:** "prevents immediate ruin" (record.json:129) understates `survives`.
12. **Nit:** head comment gives no reason for the leaf under board rule 9.
