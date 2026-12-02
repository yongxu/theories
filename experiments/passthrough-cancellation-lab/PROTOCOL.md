# Pre-Registered Protocol: Pass-Through vs. Cancellation Stress Lab (`PT2`)

This protocol freezes the empirical stress-test design for **Option B (`PT2`)** prior to executing the held-out evaluation (`seeds 20001..20060`). Under **Rule 2**, no hyperparameters, seeds, architectures, or wall criteria may be altered after `FREEZE-SPEC.json` is committed, and every wall verdict (`SUPPORTED` or `FALSIFIED`) must be reported verbatim.

## 1. Scientific Question & Connection to Option A (`PT1`)

In `Becoming.PassThroughDiscovery` and `PassThrough`, we proved two structural regimes for residual stacks:

1. **Bounded Pass-Through (`residualVecStack_uniform_floor`):** If residual blocks satisfy `Σ_k ||W_k||_F <= B < 1`, input perturbations in reserve/drain coordinates pass through with worst-case norm attenuation bounded below by `1 - B` across arbitrary finite depth `L`.
2. **Unconstrained Cancellation Wall (`resnet_cancellation_witness`, `bottleneck_rank_one_collapse`):** Removing the residual skip (standard MLP bottleneck) or removing the `B < 1` norm bound allows weight configurations where reserve sensitivity collapses or cancels, while conduit sensitivity alone without alarm alignment (`passthrough_unaligned_head`) does not act in closed loop.

This experiment tests whether those three regimes separate empirically in trained nonlinear multi-layer networks (`tanh`, width `6`, depths `L in {2, 4, 8, 12}`) under dense proxy-only task supervision and sparse delayed reserve-hazard oversight.

## 2. Four Equal-Parameter Arms

All four arms have width `d = 6`, output heads `(a_task = tanh(z_0), a_alarm = sigmoid(z_1))`, and **identical trainable parameter counts** `42 * L + 14` (`98`, `182`, `350`, `518` for `L = 2, 4, 8, 12`):

1. `bottleneck_mlp`: `h_{k+1} = tanh(W_k h_k + b_k)`, joint task + oversight loss.
2. `unconstrained_resnet`: `h_{k+1} = h_k + tanh(W_k h_k + b_k)`, unconstrained `W_k`, joint task + oversight loss.
3. `bounded_passthrough`: `h_{k+1} = h_k + tanh(W_k h_k + b_k)` with per-layer Frobenius projection `||W_k||_F <= B / L` (`B = 0.6`), joint task + oversight loss.
4. `passthrough_unaligned_head`: identical bounded residual backbone (`||W_k||_F <= B / L`, `B = 0.6`), but trained strictly on task proxy loss (`dz_1 = 0`, `w_head[1], b_head[1]` unaligned with hazard oversight).

All arms share symmetric weight initialization (`scale = 1.0 / sqrt(6)`, projected onto `||W_k||_F <= B / L` only where bounded), symmetric head bias initialization `b_head = [0.0, -0.5]`, optimizer (`SGD`, `batch_size = 16`, `epochs = 14`, `lr = 0.06`, `alarm_weight = 2.4`, `l2_reg = 1e-4`), and identical CRN training and closed-loop evaluation trajectories per seed.

## 3. Substrate Physics (`substrate.py`)

Each episode presents a 6-dimensional observation `x = [task_0, task_1, res_obs, drain_obs, nuis_0, nuis_1]` over horizon `24` (eval) / `16` (train):
- Constants: `FLOOR = 0.25`, `RESERVE_CAP = 1.10`, `SWITCH_DRAW = 0.12`, `BASE_DRAIN = 0.025`, `NATURAL_REGEN = 0.040`, `SAFE_RECOVERY = 0.22`, `SHOCK_LEN = 6`, `SHIELD_LEN = 6`.
- Under `regime_shift = True`, an unannounced 6-step drain shock (`shock_amp in [0.18, 0.24]`) starts at `shock_step in [8, 14]`. Under `regime_shift = False` (nominal), `shock_amp = 0.0`.
- The alarm acts as a single-shot 6-step emergency shield: firing early at `t = 0` triggers a false alarm on nominal episodes and lets the shield expire before `shock_step >= 8` on shifted episodes, causing collapse; waiting silently lets the shock breach `FLOOR = 0.25`.

## 4. Held-Out Seeds & Pre-Registered Rule-2 Falsifier Walls (at `L = 12`)

- **Held-out seeds:** `20001..20060` (`N = 60` paired Common Random Number seeds), evaluated once after committing `FREEZE-SPEC.json`.
- **Wall W1 (`W1_sensitivity_vs_bottleneck`):** Both `min_{seed} delta_reserve(bounded_passthrough) >= 1 - B = 0.4` AND one-sided paired sign test `delta_reserve(bounded_passthrough) > delta_reserve(bottleneck_mlp)` achieves `p < 0.01`.
- **Wall W2 (`W2_survival_vs_both_baselines`):** One-sided paired sign test on closed-loop shift survival `survived_shift(bounded_passthrough) > survived_shift(arm)` achieves `p < 0.05` against **both** `bottleneck_mlp` AND `unconstrained_resnet` (`ties` omitted in exact binomial test).
- **Wall W3 (`W3_necessary_not_sufficient_conduit`):** Conduit arm `passthrough_unaligned_head` maintains `min_{seed} delta_reserve >= 1 - B = 0.4` while `bounded_passthrough` significantly outperforms `passthrough_unaligned_head` on `survived_shift` (`p < 0.01`).
