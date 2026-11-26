# P1 Dual-Queue Endogenous Headroom Falsifier Protocol

AI-written protocol (`26 November 2026`), isolating the P1 falsifiable predictions from `P1-PAPER-ATTACK.md` and `Becoming.EndogenousHeadroomDP`.

## Questions Under Test

1. **Exact `2 vs 4` Correlated Minimax Separation & `H = 1` Exhaustive Lower Bound (`P1-1`)**:
   In the discrete correlated prior-debit witness `(w_A, w_B)` with prior debits `(2, 0)` and probe costs `(w_A -> o_L: 0, w_B -> o_R: 2)`, does exact finite-horizon DP achieve `V(k=1) = 2 < naive_additive = 4`, fail across all 4 depth-1 receipt strategies at `H = 1`, and collapse (`V(1) = inf`) under silent gate capture (`rem_B -> rem_A`)?
2. **Stochastic Dual-Queue Survival (`32` held-out seeds `8001..8032`, `H_0 = 4`, `P1-2`)**:
   With latent world `w in {w_A, w_B}` unknown to the controller, noisy per-step probe observation (`0.88` accuracy), quiet exploitation action `noop_watch` (emits uninformative `o_quiet`, drains queue debit `+1` w.p. `0.45`), and correlated probe debits (`w_A: +0` w.p. `0.85` / `+1` w.p. `0.15`; `w_B: +1` w.p. `0.65` / `+2` w.p. `0.35`):
   does the receipt-only Bayes/DP headroom controller (`dp_headroom_policy`) strictly outperform both passive alarm waiting (`first_return_watch_policy`) and over-probing (`always_probe_late_stop`) by `>= +0.25` survival rate?
3. **Naive Additive Veto Paralysis (`32` held-out seeds `8001..8032`, `H_0 = 3`, `P1-3`)**:
   When initial headroom starts at `H_0 = 3` (above exact minimax `2` on the correlated witness, below naive additive `4`), does `naive_additive_gate_policy` (vetoing probes unless `h >= 4`, falling back to passive watch/guess) suffer `>= +0.25` lower survival than `dp_headroom_policy`?
4. **Invariance (`F1` Observation & Latent-Name Symmetry, `P1-4`)**:
   Under swapping latent labels `(w_A <-> w_B)` and observation tokens `(o_L <-> o_R)`, `dp_headroom_policy` survival must remain identical (`|diff| == 0.0`).

## Anti-Cheating & Execution Rules

- `predict` writes `predictions.json` (sorted keys, trailing newline) and prints its SHA256 digest before evaluating held-out seeds `8001..8032`.
- `evaluate --prediction-sha <sha>` reads `predictions.json` once atomically, raises `ValueError` on mismatch, runs exact verification and the held-out `32`-seed rollouts, and writes `results.json` and `RESULTS.md` without modifying `predictions.json`.
- Unit tests run with `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s . -p "test_*.py"` (`-O`-safe, zero `__pycache__`).
