# T1-15 + N1-06 Controlled Exact-Rational Protocol

- **Experiment ID**: `T1-15-CONSTRAINED-AUTHORITY-V1`
- **Standing**: `author-built-controlled` (deterministic exact-rational study; NOT external-world evidence)
- **Firewalls**:
  - `model_world`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (验 ⊭)
  - `is_ought`: `PARAM_INDEP_UNDECIDABLE` (独 ⊭)
- **Sources**:
  - `archive/v1-final:sources/15-codex-theory-conversations/2026-10-08-generative-alignment-priority.md:L210-L214`
  - `archive/v1-final:sources/15-codex-theory-conversations/2026-10-10-truth-exists-opening.md:L66-L71`
  - `docs/design/COOPERATION-AND-RENEWAL.zh.md:134-154`

## Arithmetic and Reproducibility Rules

1. Exact `int` and `fractions.Fraction` arithmetic only — zero floating-point literals, zero `float()` conversions, zero approximate solvers.
2. Zero bare `assert` statements; all scripts and tests run cleanly under `python3 -B -O`.
3. `FREEZE-SPEC.json` locks SHA-256 digests of experiment-local protocol and code files only (`PROTOCOL.md`, `run_authority_study.py`, `test_authority_study.py`).
4. No external data, no network access, no nondeterministic sampling.

## Pre-Registered Hypotheses and Rival Baselines

1. **H1 (`rB` exact stock thresholds & entrant-exclusion reversal)**
   - Simulate archived `rB` (`tenure=4, teaching_age=2, renewal=20, untaught=6, strength=1, from_members=True`).
   - Direct `1 -> 5`: threshold is `49` (`48` collapses, `49` succeeds).
   - Monotone step (`q` in `{2,3,4,5}` after first increase): exhaust all `4^5 = 1024` five-step prefixes at stock `10` (all collapse), and verify `1 -> 2 (x24) -> 5` at stock `11`.
   - Reversible step-and-return: exhaust all first-step jumps `q in {2,3,4,5}` and 3-step continuations in `{1..5}^3` at stock `3` (all collapse), and verify the 9-round cycle (`2`, then `1`x8) x 12 + `5` at stock `4`.
   - Record untaught-entrant exclusions (`2` per 9-round cycle, `24` over 108 buildup rounds) alongside stock feasibility so value-ordering reversal (`独 ⊭`) stays explicit.

2. **H2 (Symmetric 3-mode comparison — no universal winner)**
   - Compare `expand_sunset`, `maintain`, `contract`, and rival `expand_permanent` over identical `(shared_info=True, budget=400, horizon=12, shock_window=4)` across a deterministic demand grid `shock_demand in 0..12`, `steady_demand in 0..6`.
   - Criterion: each of `expand_sunset`, `maintain`, and `contract` must strictly win a nonempty cell set under identical constraints.

3. **H3 (Astra's kill-criterion — info-equalized null control)**
   - Over world states `W = {0, 1, 2, 3}` with exact `Fraction` priors (uniform, skewed, concentrated):
     - **Privileged-info condition**: authority observes `sig_fine(w) = w`; fixed rule observes `sig_coarse(w) = w // 2`.
     - **Info-equalized null control**: both observe `sig_fine(w) = w` with identical feasible action set, budget, and loss matrix. Predicted gap: identically `0`.
     - **Coordination residual control**: within the exact same `(worlds, prior, sig_fine, loss_matrix)` game, both regimes observe `sig_fine(w) = w`, while the uncoordinated regime is restricted to unilateral actions `(0, 1)` instead of full joint actions `(0, 1, 2, 3)`. Predicted gap: strictly positive.

4. **H4 (Overstay / failed-sunset boundary & finite-horizon trap)**
   - Sweep post-shock duration `post in 0..24` and `recall_cost in {0, 4, 12, 24, 48}` with fixed `shock_window=4, overhead_expand=6, overhead_maintain=3, lock_in_drag=4`.
   - Verify exact `Fraction` break-even `recall_cost / (overhead_expand + lock_in_drag - overhead_maintain)`.
   - Confirm both the overstay failure zone (`expand_sunset < maintain < expand_permanent`) and the short-horizon recall trap (`expand_permanent < expand_sunset`).

5. **H5 (Rival baselines: budget-matched buffer & delayed sunset)**
   - **Delayed sunset** (`slip in {0, 1, 2, 4, 8, 12, 13, 16}` extra rounds before stepping down): locate both the tie threshold (`c_slip == c_maint`) and the exact strict-loss threshold (`c_slip > c_maint`).
   - **Budget-matched `maintain_plus_buffer`**: grant `maintain` an equivalent one-time `recall_cost` mitigation credit during the shock window, reporting transparently where `expand_sunset` retains an advantage versus where it loses.
