# WD3 fix decisions
The main finding (2) is that the fall in the paid take may be only the stop at depletion that the `stops` premise puts in. **Push it to the end rather than narrowing the words.**
- **(a) Wall.** In the same model, give a course on which the paid take rises at every step up to depletion, with no earlier fall, checked by `decide`. Example to check: a large reserve with a request that jumps.
- **(b) Exact condition.** Add a theorem stating exactly when the paid take falls strictly *before* depletion. At the first step `k` where the request exceeds reserve plus inflow, the payment is clipped to `r k + b`. Derive the exact condition on `r (k-1)`, `b` and `a (k-1)` under which `a k < a (k-1)`. The frozen run (`1,2,4,2,0`) must be its case.
- **(c) Tellings.** Correct every one (head comment, record, HOME, REPORT):
  - derived: depletion within `r 0 + 1` steps, and a rise followed by the stop at depletion;
  - an earlier fall: exactly under (b)'s condition.
- **Finding 1:** fix the dependency (`a-rise-past-the-inflow-is-drawn-from-beyond`).
- **Finding 3:** readings:
  - 物极必反: the formation's own rising take empties what it does not read;
  - 否极泰来: release and renewal are premises of `cycle`, not consequences;
  - 由俭入奢易，由奢入俭难: the theorem gives no direction, and with luxury as the high rest the proverb's order holds exactly when `2θ ≤ H`.
- **Finding 4:** check in Lean that `three_orders`' steps meet `two_rest_cost`'s premises.
- **5 and the nits:** apply all, including a wall for "release clears success" and lint-safe words (avoid "cost" in record public fields; use "push").
