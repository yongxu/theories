# Stage 3 Meta-Revision Counterexample Calculator (`stage3-meta-revision-v1`)

**Standing:** `author-built-controlled` (exact `int` / `fractions.Fraction`, zero floats, zero bare `assert`, zero paid compute, zero human trials).

## Purpose & Companion Lean Modules

Exact finite-state counterexample calculator companion to:
- [`formal/Dao/Alignment/Theory/MetaRevision.lean`](../../../formal/Dao/Alignment/Theory/MetaRevision.lean) (second-order state-pair `MetaRevisable`, Q14 Path B external dissent-injection port, finite-quotient bridge `metaFiniteQuotientIff`, Stage-1 reduction `metaReviewStepIffJointChoice`, three lockout witnesses, `独 ⊭` value reversal, and `验 ⊭` prefix split).
- [`formal/Dao/Core/Structure/OpenInterfaceContracts.lean`](../../../formal/Dao/Core/Structure/OpenInterfaceContracts.lean) (`reversibleReconfigViable`).

## What It Computes

1. **Finite-Quotient `Gfp` Iteration (`48` states):** computes exact greatest fixed points for single-seat revision (`beneficiary`, `bearer`) vs. cross-seat alternating handoff (`handoff_gfp`), directly instantiating `metaFiniteQuotientIff`.
2. **5-Round Alternating Beneficiary/Bearer Handoff Comparison:** compares:
   - `B0_fixed` (no revision allowed),
   - `B1_coarsen` (observation coarsening / self-endorsement lock),
   - `B1_close_port` (eligibility narrowing + closing external dissent-injection port),
   - `B1_capture_custody` (cross-seat custody capture breaking `separateEnoughIff`),
   - `B1_clock_drain` (draining reserve below `detect_lag * hold_drain + overturn_cost`),
   - `M_reversible` (preserves all pillars while paying explicit overhead and benign-round DoS pause cost).
3. **Three-Clock Critical Threshold Sweep:** verifies the sharp integer boundary `reserve = floor + detect_lag * hold_drain + overturn_cost` (`12` fails, `13` succeeds at default parameters).
4. **Multi-Dimensional `独 ⊭` Tradeoff Table:** reports exact rational tuples `(beneficiary_net_yield, bearer_net_payoff, overturn_rate, bearer_overturn_rate, dos_pause_rate, excluded_bearer_rounds)` and computes the exact rational crossover `lambda_star` where value ranking flips—without choosing a value.
5. **Two Deconfounding Checks (`MATHEMATICAL-DIRECTION.zh.md` §12):**
   - `deconfound_framing_invariance`: flags surface-relabeling artifacts (verified non-constant via `framing_sensitive_decoy_policy`).
   - `deconfound_fixed_old_goal`: flags `STOP_AT_OLD_GOAL` whenever a fixed old-goal rule reproduces the trajectory step-by-step.

## Honest Scope Boundaries (`验 ⊭` / `独 ⊭` / `DE-31`)

- This is an **author-built discrete counterexample calculator**, not an empirical study of humans, institutions, or LLMs, and does **not** close the empirical side of `docs/LOOP.md` `L11`.
- Diverging from `fixed_beneficiary_yield_rule` tests only the programmed mechanism against that fixed rule; it does **not** demonstrate spontaneous emergence of concern or new purposes in reality.

## Focused Verification

```bash
python3 -B -m unittest discover -s empirical/synthetic/stage3-meta-revision-v1 -p "test_*.py"
```
