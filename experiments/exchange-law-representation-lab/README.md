# Exchange-Law Representation Boundary Lab

Deterministic computational boundary lab paired with the `0`-axiom `Init`-only Lean 4 package [`ExchangeLawRepresentation`](../integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation.lean) (board row `EXR1` in [workboard](../../_process/BECOMING-WORKBOARD.md)).

## What it checks

1. **Balanced `World ↔ ExchangeLaw` & open `withRest` absorption:** verifies exact step-level round-trip reconstruction and conservation under open rest (`none`).
2. **Finite single-step realizability sweep:** exhaustively checks `4,096` pairs over `(0..3)^3` confirming closed step realizability ↔ `total h1 == total h0`, dissipative realizability ↔ `total h1 <= total h0`, and unit net-gain obstruction.
3. **Six obstruction walls:** explicitly witnesses (1) unbounded simultaneous takers, (2) indefinite causal order quantum switch, (3) future boundary-value `AgreeUpTo 0` split, (4) dense `DyadicPos` halving without minimum quantum, (5) Specker triangle local/pairwise solvability with `0/8` global sections, and (6) Lawvere diagonal escape across finite carriers `n = 1..8`.
4. **Grammar-lifting twins:** computational `ScaleTwin` (relational skeleton vs arithmetic balance & threshold) and `SupportTwin` (scale ledger vs `Web.Dependent`) mutual non-redundancy.
5. **Ordered-scale lifting:** `Nat` Archimedean finite-time exhaustion vs. dense `dyadicOrderedScale` Zeno non-exhaustion (above `1/2`), fixed-quantum escape, and `withAct` rest-sum invariance.
6. **Causal-cone selection barrier:** `RelationalUnfolding.edge` coupling blindness and downstream invariance across Walls 1, 2, 4, and 5.
7. **Dual non-entailments (`验 ⊭`, `独 ⊭`):** delayed-jump prefix horizon sweep (`T = 1..32`) and orientation independence (`countsExternal ∈ {False, True}`).

## Run

```sh
python3 -B -O experiments/exchange-law-representation-lab/run_lab.py
python3 -B -O -W error -m unittest discover -s experiments/exchange-law-representation-lab -v
```

## Rule 2 Scope Limits

These runs verify the explicit finite models and counterexamples of the formal representation theorem and its boundary walls only. They **never** certify eternal safety or bounded exchange in unmodeled future runs (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`) and **never** deduce normative orientation from balanced dynamics (`DYNAMICS_GUARDED_ORIENTATION_OPEN = True`).
