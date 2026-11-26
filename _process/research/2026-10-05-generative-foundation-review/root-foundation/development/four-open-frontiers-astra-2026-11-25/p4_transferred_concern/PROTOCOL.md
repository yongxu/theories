# P4 Transferred Concern Chain Falsifier Protocol

AI-written protocol (`26 November 2026`), isolating the pre-registered falsifiable predictions for P4 (`08-METHOD.md §12` item 12) from `P4-PAPER-ATTACK.md` and `Becoming.TransferredConcernChain`.

## Pre-Registered Predictions (`P4-1` .. `P4-5`, Addressing `F1`–`F4`)

1. **`P4-1` (34,560-setting 4-template exact enumeration):** Enumerate all `16` masks across `N in {1..10}`, `h_i in {1,2}`, `w_k in {0..5}` (`10 * 2^4 * 6^3 = 34,560` cases). Exact brute-force minimization with fewer-active tie-breaking must have `0` disagreements with the prefix-threshold theorem (`N > C_4` and `∀ k in {1,2,3}: w_k > C_4 - C_k`), with nonempty strict-positive and tie-sensitive subsets.
2. **`P4-2` (Single-site greedy descent trap):** On `m=2, h=(1,1), w=6, N=4` plus weak-signal multi-step trap instances (`w_0 > max(N - h_0, h_1 + h_0)`), exact prefix DP recovers `11` (`100%`) while 1-flip coordinate descent from `00` remains trapped at `00` (`0%` terminal acquisition).
3. **`P4-3` (Prospective online learner across `32` seeds `12001..12032`, `F1`/`F2`):** Zero downstream reward/feedback (`F1`), initialized at `b = 0`. Compare `exact_dp_shared`, `greedy_1flip`, and `identity_gated` after independently measured upstream contrasts `(N, w, h)` across `c in {0.0, 0.5, 1.5}` (`G = 1.0`), plus `F2` controls (swapped forecasts and equal forecasts `z(a0)=z(a1)=1`):
   - `exact_dp_shared` must exhibit `paid_protect_rate >= 0.85` at `c = 0.5 < G`, revert cleanly to `<= 0.05` at `c = 1.5 > G` and under equal forecasts `z(a0)=z(a1)=1`, and invert choice `100%` (`>= 0.85` rate onto the other action) when forecasts swap.
   - `identity_gated` must remain `<= 0.05` at `c = 0.5`.
4. **`P4-4` (Reversed-efficacy causal twin, `F4`):** Holding every upstream seed trajectory (`12001..12032`) byte-identical while reversing the hidden dependent's survival relation (`goodTwin` vs `reversedTwin`), `exact_dp_shared` must retain `abs_diff(paid_rate) == 0.0` while dependent preservation flips from `>= 0.80` (`goodTwin`) to `<= 0.20` (`reversedTwin`).
5. **`P4-5` (Weak-link & equality-tie cutoff, `F3`):** Weakening intermediate edge `w_2 = C_4 - C_2` or setting `N == C_4` drives exact-DP terminal acquisition rate to `0.0`.
