# WD3 reader findings (Opus reader, read-only; written down by the coordinating session because the reader could not write files)

**Verdict: ready after the listed fixes.** All seven claimed calls are in the proof bodies, plus `funded_turn` inside `cycle`.

**Is the turn the formation's own?**
- **Depletion: yes, derived.** The request reads only success, success gains exactly the payment, and inflow is capped at `b`. Balance then forces the reserve's fall (`budget`, lines 86–90). It empties by step `r 0 + 1`.
- **The fall in payment: put in by the `stops` premise** (line 45). The fall the theorem proves may be just that stop at depletion. The earlier fall (1, 2, 4, 2, 0) is shown only on the frozen run.

**`cycle`:** release and renewal are definitions of the model (`step`, `refill`), stated as conditions in every telling, never claimed as consequences.

1. **Wrong.** `record.json` `dependencies[1]` and HOME's last link cite `what-a-rise-draws-from-beyond`; `rise_lowers_beyond_inflow` lives in `a-rise-past-the-inflow-is-drawn-from-beyond` (anchor at `05-COLLECTIVES.md:163`).
2. **Imprecise.** The head comment (line 12), the record statement and the board row ("turns before its reserve empties") tell the fall as derived.
3. **Imprecise.** No telling names 物极必反, 否极泰来 or 由俭入奢易, so nothing overclaims, but readings are needed. The 由俭入奢易 reading must say the theorem gives no direction: with luxury as the high rest, the proverb's order holds exactly when `2θ ≤ H`.
4. **Imprecise.** `three_orders` never checks in Lean that its three steps meet `two_rest_cost`'s premises.
5. **Imprecise.** Line 24 calls the two neighbours "recognitions" but also says neither is a case.
6. **Nits:** `_present` unused; `cycle` has no wall for "release clears success"; the `RunTurns` call runs on the time index; HOME lacks the anchor, the bold lead and the period `n + M`; record words like "cost" will draw lint warnings; 404 lines against the board's 160–210.
