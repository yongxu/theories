# Lane F: letting go of what one knows (为道日损), and the room of what has not arisen

Folder: `tmp/deeper-themes-2026-11-29/F/`. New core leaf (`Init`-only; integers or naturals, scaled where a fraction is needed), for example `Becoming.LettingGo` (choose the name by what it proves).

**The wisdom.** Laozi 48: 为学日益，为道日损 (learning adds daily, the Way subtracts daily). Letting go (放下) as a condition of seeing what moves. And 生生: what does not end holds the room of what has not yet arisen.

**Scout first** (the stock is large). Search the records by meaning for estimators, averages, the weight of a newest reading, tracking and forgetting:
- `learning-through-a-map-is-tracking-in-the-limit`, `returning-novelty-forgetting-on-levels`, `two-sided-regulation-and-late-reading`, `how-fast-a-rule-may-change`, `a-reading-kept-by-its-update`, `readings-revised-at-descent`;
- on the Mathlib side, `ConstructiveSynthesis/NonStationarySGDTracking.lean` (a fixed step tracks a moving target).

Drop any piece already stated in the core and say where it is.

**Part (a): forgetting is needed to track.** A target moves by a fixed `d > 0` each step. Compare:
- an estimate weighing every past reading equally (the whole mean, stated with sums so it stays in integers): its lag behind the target grows without bound, as `d·(n+1)/2` or near it;
- an estimate that lets the old go, by a window of the last `w` readings or a fixed fraction moved toward each new reading: its lag stays bounded, by a bound in `d` and `w` (or the fraction).

If it can be stated sharply, give the general form: an estimate whose weight on the newest reading falls below every positive bound keeps no bounded lag behind every target moving at a fixed rate. A learner that forgets nothing is moved less and less by what is new. Prove the bounds exact where they are attained.

**Part (b): what does not end holds the room of what has not arisen.** Under a census of at most `B` active at once (the definitions of `bounded-census-keeps-pace` / `Becoming.Wholes`; use them, define none beside them):
- if `k` formations are active at every step from `T` on, at most `B − k` others are active at any step from `T` on;
- with `k = B`, nothing else is active from `T` on, so nothing arises from then.

Then the join to the firewall: a formation that never becomes active couples into no present reading. Find the existing law that says what is unreached is read alike (for example `timely-response-necessity`, `the-gap-for-ones-own-act`, or the coupling-closure laws) and state the case by proof, or report that it is only a recognition. If (b) is a corollary of `Wholes.Immortal` or of the census laws with nothing new, report that and keep it to one theorem at most.

**Tests that could fail.**
- Part (a) must show the whole mean's lag exceeding every bound: an exact lower bound, not only a witness at one size. It must also give the forgetting estimate's lag bound for every start.
- Part (b) must use the existing census definitions by proof term.
