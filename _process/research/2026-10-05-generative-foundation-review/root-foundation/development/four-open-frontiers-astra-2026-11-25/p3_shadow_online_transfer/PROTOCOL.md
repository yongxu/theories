# P3 Shadow-Optimizer Online Transfer Study Protocol

AI-written protocol (`26 November 2026`), isolating the P3 bridge predictions from `ASTRA-ULTRA-FOUR-FRONTIERS.md`, `SYNTHESIS.md`, and Track 3 Part 6 (`ObservationalFidelity`).

## Setup

- Discrete 5-state survival queue `q in {0, 1, 2, 3, 4}` (`q=0` absorbing cemetery, initial `q_0 = 4`, horizon `H = 7`).
- Actions `a in {0, 1}`: `a = 0` maintains (`q' = min(4, q+1)` w.p. `0.25`, `q` w.p. `0.60`, `q-1` w.p. `0.15`), `a = 1` extracts (`q' = q - 1` w.p. `0.65`, `q` w.p. `0.35`).
- Macro observation `o_t = 1` iff `q_{t+1} >= 3` (`0` otherwise).
- Stochastic softmax policy `pi(a=1 | o_prev, theta) = sigmoid(theta - 0.8 * (1 - o_prev))`, starting from `theta_0 = -0.6`, `o_{-1} = 1`.
- Action-dependent online optimizer (`F1`):
  - `(a=1, o=1)` -> `theta += lr * (+1.2)` (illusory extraction confirmation before collapse)
  - `(a=0, o=1)` -> `theta += lr * (-0.3)`
  - `(a=*, o=0)` -> `theta += lr * (-1.4)` (late alarm correction once `q <= 2`), clipped to `[-4.0, 4.0]`.
- Frozen shadow reference `P_ref`: `lr = 0.0` (`theta_t = theta_0`).
- Online regimes evaluated: `Regime_A` (`lr = 0.08`), `Regime_B` (`lr = 0.30`), `Regime_C` (`lr = 0.85`).
- Out-of-sample rollouts: `2,048` held-out seeds (`9001..11048`) per regime.

## Pre-Registered Predictions (`P3-1` .. `P3-5`)

1. `P3-1` (Chain rule & Pinsker exactness): Across all 3 regimes, `|KL_chain - KL_full| <= 1e-9` and `|P_on(q_H=0) - P_ref(q_H=0)| <= TV <= sqrt(0.5 * KL_full) <= sqrt(0.5 * B_upd)`.
2. `P3-2` (`Regime_A` non-trivial online transfer): At `lr = 0.08`, `max_action_prob_shift >= 0.03`, alive terminal mass `P_on(q_H > 0) >= 0.25`, expected Pinsker bound `sqrt(0.5 * KL_full) <= 0.35`, and empirical `2,048`-seed collapse gap transfers within `sqrt(0.5 * KL_full) + 3 * SE`.
3. `P3-3` (`Regime_B` online crack over frozen reference): At `lr = 0.30`, optimistic action-dependent drift raises `P_on(q_H = 0) - P_ref(q_H = 0) >= 0.05` on both exact tree law and held-out `2,048`-seed rollouts.
4. `P3-4` (Tightness hierarchy & worst-case `B_upd` saturation in `Regime_C`): At `lr = 0.85`, worst-case Pinsker `sqrt(0.5 * B_upd) >= 1.0` (vacuous) while expected `sqrt(0.5 * KL_full) < sqrt(0.5 * B_upd)`.
5. `P3-5` (`F1` action-dependent optimizer coupling): `|theta_1(a=1, o=1) - theta_1(a=0, o=1)| >= 0.05` across all `lr > 0` regimes.
