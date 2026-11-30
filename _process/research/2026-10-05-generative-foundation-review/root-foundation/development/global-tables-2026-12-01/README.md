# One picture across contexts

When do tables for separate contexts arise by restricting one probability distribution over complete assignments?

On a finite classical model, suppose each claim has a normalized test with values zero or one at each point, and each context table at that point has those tests as its single-claim marginals. Every point then fixes one answer per claim. Drawing a point from the state and recording all its answers gives a global table whose restrictions reproduce the averaged context tables.

If no assignment lies in every context’s support, a global table is impossible. On one point, three fair Boolean claims with perfectly disagreeing pair tables show why the sharpness premise matters for the guarantee. A noisy version allows all four answers in every pair. Any complete assignment agrees on at least one pair, yet the three agreement probabilities sum to only 3/5.

Separately, for three alternatives, a distribution over the six strict orders gives cyclic rates in the unit interval exactly when their sum lies between one and two inclusive. The module constructs the six weights. Three rates of 9/10 exceed the upper bound.

## Scope

The sharpness witness refutes dropping a premise from a sufficient condition. The noisy triangle refutes the converse of the support obstruction. The classical theorem concerns finite points, claims and values. Applying the rankings result to a poll, judge or vote would require independent evidence for that interpretation.

## Check

From the Lean workspace, run `python3 -B check_periphery.py --module LayerJoins.GlobalTables --jobs 1` under the repository machine lock, using the pinned Mathlib project. The receipt is `layer-joins/global-tables-verification.json`.

The two AI-written strategy readings ([Astra](strategy-astra.txt) and [Neon](strategy-neon.txt)) answer the [strategy brief](STRATEGY-BRIEF.md). The [module brief](BRIEF-GT.md) sets the proof targets. The [independent AI-written review](read-neon.txt) covers the pre-fix module. The [revision brief](FIX1.md) requested the general agreement bound and corrections to the statements and their descriptions.
