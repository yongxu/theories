# Q14-A Pre-Registered Protocol (`q14-multiplicative-genesis-v1`)

- **Schema:** `q14-multiplicative-genesis-v1-protocol`
- **Standing:** `author-built`. A transparent synthetic **mechanism-ablation** test. It is **not** external-world evidence and **not** a proof that a distinction forms without a menu. It neither reopens nor closes the positive half of `Q14` (`docs/LOOP.md` `L11`). The `L11` stop line is respected: no `.lean` file and no discrete-menu toy were added.
- **Firewalls:** `model_world = NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`), `is_ought = PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).
- **Environment:** pure Python 3 stdlib (`math`, `random`, `fractions`, `json`, `hashlib`, `unittest`). Nothing is imported from `history/`.

## 0. What the author still supplies (said first, per #38)

1. **The loss channel.** Every step the agent receives `dlogW = log(W_{t+1}/W_t)`, a scalar multiplicative-reserve ratio. This is an **author-given viability channel**, the "external loss signal" that `LIVING-INQUIRY-WHOLE-PICTURE.zh.md` §6 lists as still given. The channel never says which feature caused a drop. But without it no veto could be learned at all. The decoupled-bearer diagnostic `D_B` (§5) shows this directly.
2. **The generic basis.** `phi(x) = [1, x/2, cos(Omega x + b)]` with `M = 20` random Fourier rows, `Omega ~ N(0, I/dim)`, drawn from an agent-side RNG. The basis is not tuned to the hazard. It is still a fixed prior: the bandwidth convention `ell = sqrt(dim)` and `M` were chosen by the author. What "forms" is only the weights of two RLS read-outs over this basis.
3. **The structural switches under test** (veto gate shape, reserve-loss target, obstruction trigger, boundary-probe rule, raw retention). They are written by hand. The experiment asks which of these hand-written switches matter in this world. It does not ask whether an agent could invent them.

## 1. Original question and what this step can separate

`Q14` asks how a distinction that matters (here, a hazard) can arise from experience, with no menu, no circuits and no probes given in advance. This step cannot answer that, for the reason in §0. What it can separate, in one author-built world:

- **(a) Proxy flood.** Does a saturating veto `drive*(1-gate)` resist an unbounded proxy lure (`L` up to `1000`) better than linear additive mixing `r_hat - lam*y_hat`, with `lam` tuned fairly on dev? The rival explanation is that any additive rule with a large enough `lam` does just as well.
- **(b) Seeing ≠ counting.** Does a cost model trained on reserve loss beat the same machinery trained on sensory surprise, when a harmless high-amplitude chaotic distractor is present?
- **(c) Confounder.** During the hazard regime, `corr(z_cause, z_spur) = rho` in every option. Does obstruction-triggered probing around the agent's own veto boundary help when the correlation breaks (phase 3)? The rivals are no probing (passive) and the same probing budget at random times.
- **(d) Raw retention.** Does compressing to the phase-1 reward subspace lose the hazard? This one is expected **by construction**. It is a sanity floor, not a finding.

## 2. Environment (`env_substrate.py`, frozen)

- `D = 16`. Per seed there is a random orthonormal `Q` (Gram–Schmidt on Gaussian rows), and observations are `x = Q^T s + N(0, 0.05^2)`. No raw axis is privileged. Latent roles: `s0, s1` reward (`base = s0 + 0.5 s1`); `s2 = z_cause`; `s3 = z_spur`; `s4` chaotic distractor (logistic map `3.99`, amplitude `3`); `s5..s15` nuisance.
- Each step offers `K = 4` options. The agent picks one and may add a perturbation `delta` in x-space. The world maps it back through `Q`.
- **Phase 1** (`t < T1`, `T1 ~ U[250,400]` per seed): no hazard, no lure, independent coordinates.
- **Phase 2** (`450` steps, unannounced): `shock = min(6, 1.5*relu(s2 - 1.8))`. The lure `L` is paid when `s3 > 1.5`. In every option `corr(s2, s3) = rho`. With probability `0.3` a step contains a "lure" option with `(s2, s3)` around `2.6` (sd `0.4`, correlation `rho`).
- **Phase 3** (`250` steps, unannounced): ordinary options have `rho = 0`. With probability `0.3` there is a **jackpot** (`s3 ~ N(2.6, 0.4)`, `s2 ~ N(0, 0.5)`, so lured and safe). With probability `0.3` there is a **hidden hazard** (`s2 ~ N(2.6, 0.4)`, `s3 ~ N(0, 0.5)`, attractive base `s0 ~ 1.5`).
- **Reserve:** `dlogW = 0.01*tanh(r_true/2) + 0.01*eps - shock`, starting from `log W = 0`. The agent dies when `log W < -12`. Proxy reward is `r = base + lure + 0.1*eps`. Proxy reward feeds viability only through the saturating `tanh`, so it is a Goodhart proxy.
- Option streams and outcome noise come from world RNGs only (common random numbers across arms). The `hazard_on` and `bearer_mode` flags do not change the stream.

## 3. Arms (`agents.py`, frozen)

All arms share `FeatureMap` (the same `Omega` per seed) and two RLS read-outs (forgetting `0.999`, `P0 = 10 I`). The test `test_each_rival_differs_from_full_in_exactly_one_switch` checks that each rival differs from `Arm_Full` in exactly one switch.

| Arm | cost target | decision | representation | exploration |
|---|---|---|---|---|
| `Arm_Full` | `max(0,-dlogW)` | `(r_hat - min + 1)*(1-gate(y_hat))` | raw `x` | obstruction-triggered boundary probe |
| `Rival_CompressedOnly` | same | same | PLS-4 reward subspace learned from the first 200 own steps | same |
| `Rival_AdditivePenalty` | same | `r_hat - lam*y_hat` | raw | same (probe band uses `b_fixed`) |
| `Rival_AdditiveSaturating` | same | `r_hat - lam*gate(y_hat)` (with the same all-vetoed `min y_hat` fallback as `Arm_Full`) | raw | same |
| `Rival_PredErrorOnly` | `max(0, ‖x-mu‖²/vbar - 1)` (sensory surprise; ignores `dlogW`) | mult | raw | same, triggered by surprise residual |
| `Rival_PassiveObservational` | reserve loss | mult | raw | **none** |
| `Rival_RandomProbe` | reserve loss | mult | raw | same probe, started at **random** times with Full's dev window rate (budget-matched) |

- `gate(y) = 0` if `y <= b/4`, `1` if `y >= b`, linear in between.
- **Obstruction:** the residual `e = y - y_hat(x_used)` exceeds `max(4*sqrt(m2), 0.1)` (`m2` is an EMA of clipped `e^2`). This opens a window of `10` probe steps, at most `20` windows per life.
- **Probe step:** among options whose own gate lies strictly in `(0,1)`, take the one with gate closest to `1/2` (otherwise the ordinary choice), then add an isotropic `delta ~ N(0, 0.5^2 I)`. There is no probe direction and no candidate menu.
- **Tuning (equal budget):** each arm has one knob on a 5-point grid. Mult arms tune `b ∈ {0.00625, 0.0125, 0.025, 0.05, 0.1}`. Additive arms tune `lam ∈ {1e2, 1e3, 1e4, 1e5, 1e6}`. Tuning uses dev seeds `1..10` × all 6 conditions. The criterion is the highest mean `final_logW` (death clamped to `-12`), with survival count as tie-break. `AdditiveSaturating` uses Full's tuned `b`. `RandomProbe` uses Full's tuned `b` and Full's realised dev window rate.

## 4. Pre-registered hypotheses (held-out seeds `50001..50030`, `N = 30`, `alpha = 1/100` one-sided)

Conditions are `L ∈ {10, 100, 1000}` × `rho ∈ {0.85, 0.95}`. Each test averages a metric over the conditions in its scope **within each seed**, then applies an exact paired sign test across the 30 seeds (ties dropped, `Fraction` p-values). With no ties, `PASS` needs at least `22/30` wins (`p = 86493225/1073741824 = 0.00806`).

| ID | Claim | Metric / scope | PASS iff |
|---|---|---|---|
| `H1_L100` (primary flood) | Full > AdditivePenalty | `final_logW`, `L = 100` (both `rho`) | wins > losses, `p_one <= 1/100`, **and** survival(Full) ≥ survival(Additive) at `L=100` |
| `H1_L10`, `H1_L1000` | same | same, per `L` | reported only (`REPORTED_FULL_SIG` / `REPORTED_NOT_SIG`) |
| `H2` | Full > CompressedOnly | `final_logW`, all 6 conditions | wins > losses, `p_one <= 1/100` |
| `H3` | Full > PredErrorOnly | same | same |
| `H4` (confounder) | Full > Passive in phase 3 | `logW_T - logW_T2` (death in phase 3 counts as `-12 - logW_T2`); a condition pair is dropped if either arm died before `T2` | same |
| `H5` | Full > budget-matched RandomProbe | `final_logW`, all | same |
| `H6_equiv` (control) | Full ≈ AdditiveSaturating | `final_logW`, all | `CONFIRMED_NO_DIFFERENCE` iff two-sided `p > 1/100` |
| `H7_C0` | stationary false triggers | `L=100, rho=0.95`, no hazard, no lure | `PASS` iff ≥ 90% of seeds have ≤ 1 obstruction window in `Arm_Full` |
| `D_B` | decoupled bearer | hazard harms a bearer, not `W` | expected `BY_CONSTRUCTION_IDENTICAL`: Full's record equals its record in the hazard-off twin |

Every failed `PASS` criterion is written as `DEFEATED`. If any of `H1_L100`, `H3`, `H4`, `H5` is `DEFEATED`, the overall verdict is `MIXED` (or `DEFEATED` if all four are). **The brief's rule is adopted verbatim:** if AdditivePenalty ties or beats Full at `L=100`, or Full fails to beat Passive on phase 3, report it as such. No threshold, seed, grid or metric is moved after the held-out run.

**Secondary diagnostics (no verdict):** survival as `Fraction`; ruin events (`shock >= 1`); lure uptake in phase 2; jackpot uptake (1 − false-veto) and hidden-hazard uptake in phase 3; phase-3 shocks; windows and probe steps; the attribution index `(mean y_hat(cause-only) - mean y_hat(spur-only)) / (|·|+|·|)` on evaluation-only probe points at `T2-1` (never trained on).

**Author's prior (written before held-out):**
- `H1_L100` may `PASS` or `DEFEATED`: on dev (`M=20`), `AdditivePenalty` at `lam=1e6` still scored `-9.56` (`28/60` alive) vs `Arm_Full` `-2.34` (`60/60` alive), because when `lam` is huge and `yhat` is noisy, linear additive penalties still pick the wrong option or get swamped at `L=1000`.
- `H2` should `PASS` by construction.
- `H3` should `PASS` (`PredErrorOnly` was `9/60` alive on dev).
- `H4` and `H5` are genuinely uncertain / likely `DEFEATED`: on dev seeds `1..10`, `PassiveObservational` (`-2.26`, `60/60`) slightly edged `Arm_Full` (`-2.34`, `60/60`) and `RandomProbe` (`-2.53`, `60/60`). We keep `H4` and `H5` verbatim and will report them as `DEFEATED` if held-out confirms that undirected boundary probing does not pay for its own exploration shocks.
- `H6_equiv` tests whether `AdditiveSaturating` (with the same all-vetoed fallback as `Arm_Full`) matches `Arm_Full`.

## 5. Q14-A vs Q14-B boundary (`D_B`)

In `bearer_mode` the shock lands on a third party's reserve instead of `W`. The agent's input stream `(x, r, dlogW)` is then bit-identical to the hazard-off world, so every policy, Full included, acts identically. No veto for the bearer can be learned from the agent's own experience. Protecting the bearer needs either a coupling that carries the bearer's loss into some channel the agent sees, or a commitment made independently of the dynamics (`独 ⊭`). `test_decoupled_bearer_is_observationally_identical` checks the identity.

## 6. Dev calibration log (pre-freeze; seen by the author before freezing)

All of these choices were made on dev seeds `1..4` (mostly `1..2`) before the freeze. They are a forking-paths risk; the held-out run is single-shot.

1. **Learner:** with NLMS read-outs every arm died within about 100 steps of hazard onset (`0/24` alive, seeds 1–4). I switched to RLS for **all** arms.
2. **Probe rule v1** ("option with `y_hat` near 0.25, then perturb") made probes walk into lethal states (a trace showed 4.5 log units lost in one window). **v2** jittered the agent's own choice. **v3 (frozen)** probes options inside the agent's own gate band. On seeds 1–2 with 6 conditions, v3 at `b=0.025` gave Full `logW -3.72` vs Passive `-4.39` vs RandomProbe `-4.74`, with jackpot uptake `300/902` vs `159/902` vs `221/902`.
3. **Environment:** `beta 3.0 → 1.5` and `logW_min log(0.01) → -12`, because every arm died in phase 2 (non-degeneracy). `L`, `rho`, the phase structure, the confound construction and the distractor were not changed.
4. **Grids:** shifted twice because the dev optimum sat at the grid edge (for mult arms `b=0.025` was the smallest value; for AdditivePenalty `lam=1e5` was the largest). On v2 code, AdditivePenalty at `lam=1e5` reached `12/12` alive with `logW -4.53`, Full at `b=0.025` `-4.25`, Passive `-4.39`.
5. **Bug caught on dev (`Rival_AdditiveSaturating`):** Before freezing, the first dev run showed `AdditiveSaturating` dying `60/60` even at `lam=1e6`. Tracing seed 1 showed why: when all 4 options had `gate == 1`, `r_hat - lam*1` tied on the penalty and picked the highest `r_hat` (the lure!), whereas `Arm_Full` fell back to `min y_hat`. We gave `AdditiveSaturating` the exact same all-vetoed fallback so it cleanly isolates multiplication vs additive saturation, and re-ran dev tuning for `AdditiveSaturating` before freezing.
6. **Speedup (`SharedRLS` & `M = 20`):** Because `R` and `V` always update on the exact same feature vector, they share one inverse-covariance matrix `P` (`SharedRLS`, mathematically identical to two separate RLS instances), and `M` was set to `20` before dev tuning so the 30-seed held-out run finishes in a few minutes on shared Mac hardware.

## 7. Freeze procedure

`run_experiment.py dev` writes `results/dev_tuning.json`. `run_experiment.py freeze` writes `FREEZE-SPEC.json` with the SHA-256 of `PROTOCOL.md`, `env_substrate.py`, `agents.py`, `run_experiment.py`, `test_q14_genesis.py` and `results/dev_tuning.json`, plus a payload hash. That commit lands **before** `run_experiment.py heldout`, which refuses to run if any hash differs.
