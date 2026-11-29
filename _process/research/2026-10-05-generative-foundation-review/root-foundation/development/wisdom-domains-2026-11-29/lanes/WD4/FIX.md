# WD4 fix decisions
**The Admission union is withdrawn** (see the decision at the end of FINDINGS.md). Move `overlay/Becoming/Admission.lean` and `admission.diff` into `withdrawn/` in the lane folder, so the overlay holds only `Measure.lean`. Drop every Admission claim from `record.json` (finding 1). In `HOME.md`, tell the floor theorem as a case of the band theorem *by recognition*, in one sentence meant for the `#r-a-need-with-a-cap` paragraph (finding 4).

Apply findings 2–10 and 12–13 (11 lapses with the withdrawal).

**Add the hormesis law** from row WT's medicine reading (`FROM-WT.md`, last section; `/Users/ren/theories/tmp/whole-traditions-2026-11-29/reads/medicine.md`, section E) to `Measure.lean`:
- **Setting.** Whole-number exposure `d`, a bounded induced benefit `B` with nonnegative, nonincreasing increments (`B 0 = 0`, `B (d+1) = B d + b d`, `B ≤ K`), against a direct injury `c` per unit, with `b 0 > c`.
- **Statement.** The beneficial doses form exactly one initial interval `1..u` with `c*u < K`. Beyond `u` there is at most one tie, then strictly worse.
- **Walls.** `b 0 ≤ c` gives no beneficial dose; increasing increments can break the interval.
- **Telling.** This derives the band from two processes, where `a-need-with-a-cap` takes it as input. Say so.
- **Reading.** 过犹不及 and *On Ancient Medicine* §9 are readings. 知止 reads as the look-ahead stop of `peak_stop`. Neither result shows that "too much ends a formation" (finding 5).
