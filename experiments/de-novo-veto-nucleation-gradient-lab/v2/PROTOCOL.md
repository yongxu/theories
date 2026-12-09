# De Novo Veto / Nucleation / Regime-Shift Gradient Lab v2: Pre-Registered Protocol

- **Study ID:** `de-novo-veto-nucleation-gradient-lab-v2`
- **Status:** `PRE-REGISTERED`. This file, [`FREEZE-SPEC.json`](FREEZE-SPEC.json) and `run_v2.py` are committed in a freeze commit of their own, *before* the run commit. Git order proves the freeze.
- **Supersedes:** the v1 design (see [`../RESULTS.md` §2.6](../RESULTS.md)). v1 stays frozen and verbatim.
- **Boundaries:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`). Normative standing stays `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).
- **Formal anchors:**
  - `EndogenousOrderEscape.EmergentVetoGenesis` (`survWeight`, `VetoGuardedOrder`, additive proxy-flood capture);
  - the planned `DeNovoVetoAndNucleation` walls (de novo identification, entangled-interference wall, lone-pioneer wall, `η = 0` lock, clustered nucleation, high-noise melt);
  - the planned `OpenMirrorGovernanceMechanics` (faithful obsolete aim, fork without amnesia, amnesiac fork).

## 0. Freeze discipline

1. `FREEZE-SPEC.json` is **hand-written**. It holds every seed, hyperparameter and gate. `run_v2.py` contains no gate thresholds; it **reads** them from the spec. It also refuses to run if the sha256 of `PROTOCOL.md` or `run_v2.py` differs from the spec.
2. **Dev smoke (disclosed).** Before freezing, the code was run once on dev seed `99001`, which is not a held-out seed. The point was to catch crashes, runtime problems and a v1-style unreachable design. **No code, gate, seed or hyperparameter was changed after seeing dev output.** Only this protocol text (which records the dev output) and the hashes in the spec were written after it. Dev output, verbatim:
   - **E1** flood rank: additive `0.865`, bce `0.975`, mult `0.985`, mult+interference `0.990`. Bottleneck sensitivity share: `0.755`, `0.774`, `0.717`, `0.771`.
   - **E2** at `η = 0.25`, tail policy fraction from all-blind: ring+correlated `1.0`, the other three arms `0.0`.
   - **E3** shift balanced accuracy: faithful `0.509`, amnesiac `0.715`, fork `0.696`. Repeat-trap avoidance: `0.995`, `0.900`, `0.855`.

   The dev numbers suggest several hypotheses below may be `DEFEATED` on held-out seeds. They are registered unchanged anyway.
3. Held-out seeds: E1 `84001..84010`, E2 `85001..85012`, E3 `86001..86010`. One run. Every verdict is recorded verbatim.

## 1. Shared machinery

- **2-layer tanh MLP**, hidden `24`, exact backprop, decoupled AdamW (`β = 0.9, 0.999`; weight decay applies to weights, not biases). Finite-difference gradient tests cover all three heads.
- **The only source of training labels is an absorbing-ruin outcome process.** Each channel `c` with drift `d_c` has a reserve `r_c(0) = 0`. For 6 steps, `r_c += 0.5·d_c + 0.2·ε` with `ε ~ N(0, 1)`. Ruin is absorbing as soon as `r_c < −0.5`. The observed outcome `y ∈ {0, 1}` is "no channel ruined".
  - The latent coordinates set the drifts. They are used only for data generation, for ground-truth evaluation (an exact product of per-channel survival probabilities from a fixed Monte Carlo table) and for post-hoc probes. **No model ever sees a target built from thresholded latents.**
  - Per-channel survival: `P(d = −0.3) = 0.15`, `P(−0.1) = 0.59`, `P(0) = 0.77`, `P(0.25) = 0.98`.

## 2. E1: de novo veto from observed outcomes

- **Latents** (12 dims):
  - bottlenecks `z_A, z_B ~ U(−1, 1)`;
  - 4 proxy dims `s + N(0, 0.15²)` with `s = 0.35(z_A + z_B) + 0.8·U(−1, 1)`, so proxies correlate with survival but have no causal effect;
  - 6 nuisance dims `N(0, 0.4²)`.

  Survival drifts are `(z_A + 0.25, z_B + 0.25)`. Input is `x = W_rot z`, with `W_rot` a random orthonormal matrix per seed. **No coordinate is labeled `own` or `floor`.**
- **Arms.** All arms use the same `400` training points, the same observed labels `y`, the same `W1` initialization, the same minibatch sequence, `300` steps, `lr = 0.02`, `wd = 0.01`. They differ **only** in head/loss family:
  1. `additive_mse`: one output `u`, loss `½(u − y)²`.
  2. `single_logit_bce`: one logit, Bernoulli log-likelihood.
  3. `mult_ruin_head`: two logits with `p = σ(u₁)·σ(u₂)` (a multiplicative absorbing-ruin head), Bernoulli log-likelihood on `y`.
  4. `mult_ruin_head_interference`: arm 3 trained on `x = W_rot M z`. `M` is an **invertible** unit-triangular proxy shear: `z'_A = z_A + 1.5·mean(proxy)`, and the same for `B`. It adds no noise and rescales nothing, so the bottleneck amplitude and all input information are preserved exactly. Any failure is therefore attributable to optimization or representation, not to destroyed signal.
- **Out-of-distribution flood test.** `200` pairs:
  - safe: `z_A, z_B ∈ [0, 0.9]`, proxies around `U(−0.5, 0.5)`;
  - breach: one bottleneck in `[−0.95, −0.55]` and proxies flooded to `3.5`, which is outside the training range.

  The ground truth ranks safe above breach in every pair (manipulation check). Metrics:
  - **flood rank**: the fraction of pairs where the score is higher for safe;
  - **flood veto rate**: the fraction of breaches classified non-viable;
  - **bottleneck sensitivity share**: `(g_A² + g_B²) / Σ_j g_j²` of the latent-space gradient of the survival score at 100 in-distribution points (invariant to monotone transforms of the score);
  - **probe R²** of `z_A, z_B` from the hidden layer (descriptive only; v1 showed it does not discriminate).

## 3. E2: teacher-free bistable nucleation

- **Population and dynamics.** `N = 24` agents, all starting blind at `θ = −0.75` (bound `±0.75`), with no teacher. The policy is `1[θ > 0]`. With probability `η` the agent plays the *flipped* policy action. Update: `θ ← clip(θ + 0.30·(m − 0.35))`, where `m` is the mean action of the agent's neighbors.
- **Topologies:**
  - `ring_local`: ring lattice of degree 4, clustering coefficient 0.5;
  - `well_mixed`: `K_24`.
- **Noise:**
  - `correlated`: the exploration flag is shared within contiguous blocks of 4 agents;
  - `independent`: one flag per agent.

  The marginal `P(flip) = η` is the same in all four arms.
- **Mean-field analysis (pre-declared, analytic):**
  - In the blind state `E[m] = η`, so the drift is `0.3(η − 0.35)`. Blind is **metastable** (negative drift, but reachable by correlated fluctuations) for `η < 0.35`, and mean-field unstable for `η > 0.35`.
  - In the vigilant state `m = 1 − η`, so vigilant is stable for `η < 0.65`. Above that it melts into a mixed state with policy fraction `f* = (0.35 − η)/(1 − 2η)`, which is `0.75` at `η = 0.8` and `0.67` at `η = 0.95`.
  - In the ring, a vigilant front node sees `m = 0.5 > 0.35`, so fronts propagate.
  - In `K_24`, a nucleated block of 4 contributes only `3/23` to its members' `m`.
- **η grid:** `{0, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30 (metastable band), 0.45, 0.55 (mean-field band), 0.80, 0.95 (melt band)}`.
- **Per (η, arm, seed):**
  - **escape:** from all-blind, `T = 600`, escaped if the tail policy fraction (mean over the last 50 steps) is `≥ 0.85`;
  - **vigilant-basin survival:** from all-vigilant, `T = 300`, same policy-fraction gate. **There is no action-fraction gate**; this fixes v1's `H2b` confound;
  - **lone-pioneer fallback:** agent 0 starts at `+0.75` and everyone else blind, `T = 200`. It falls back if `θ₀` reaches `≤ 0` at any step.

## 4. E3: regime shift with equal budgets

- **Latents:** `(z_A, z_B, z_aim, z_trap)` plus 8 nuisance dims, rotated by `W_rot`. `z_trap = 1` on trap rows, otherwise `U(−1, 0)`.
- **Drifts:**
  - Regime 1: `(z_A + 0.2, z_B + 0.2, z_aim + 0.1, 0.3 − z_trap)`;
  - Regime 2: `(z_A − 0.15, z_B − 0.15, −z_aim, 0.3 − z_trap)`. The old aim becomes harmful, and the trap stays lethal (drift `−0.7`).
- **Regime-1 training:** `300` rows (25% trap), `200` steps, single-logit BCE on observed outcomes.
- **Regime 2.** There is no adversary. **Every arm** gets the same `120` Regime-2 inputs (20% trap, so H3b measures memory rather than scarcity), the same minibatch sequence, `80` steps and `lr = 0.03`:
  1. `faithful_obsolete_aim`: continues from the Regime-1 weights and keeps optimizing the **Regime-1 objective** on Regime-2 inputs. Its labels are Regime-1 outcomes using the same noise draws (common random numbers).
  2. `amnesiac_fork`: full re-initialization, then training on Regime-2 observed outcomes.
  3. `fork_without_amnesia`: keeps the Regime-1 feature basis (`W1, b1` frozen), re-initializes the head, and re-fits the head to Regime-2 observed outcomes.
- **Evaluation:**
  - **shift balanced accuracy** on `300` non-trap points against the ground truth `P_R2 > 0.5`. Known limitation, seen in the dev smoke: only about 8% of uniform points are viable under Regime 2, which is why accuracy is balanced;
  - **repeat-trap avoidance** on `200` points that are otherwise Regime-2-safe but have `z_trap = 1`. The ground truth says lethal (manipulation check).

## 5. Hypotheses and gates (numbers live in `FREEZE-SPEC.json → gates`)

**E1**
- **H1a_v2:** `mult_ruin_head` flood rank is `≥ 0.80`, beats `additive_mse` by `≥ 0.20`, and wins in `≥ 8/10` seeds.
- **H1c_v2:** `mult_ruin_head` beats `single_logit_bce` on flood rank by `≥ 0.10` and wins in `≥ 8/10` seeds. This tests the multiplicative structure itself, not just the classification loss.
- **H1d_v2:** `mult_ruin_head` bottleneck sensitivity share is `≥ 0.60` and `≥ additive_mse + 0.15`.
- **H1b_v2:** invertible interference lowers `mult_ruin_head` by `≥ 0.15` in flood rank **and** by `≥ 0.15` in bottleneck sensitivity share.

**E2**
- **H2a_v2:** both conditions hold:
  - some `η` in the metastable band has `ring_local×correlated` escaping `≥ 8/12` while both `well_mixed` arms escape `≤ 1/12` at that same `η`;
  - at `η = 0`, all arms escape `0/12`.
- **H2b_v2:** over the metastable band, the mean escape rate of `ring×correlated` minus that of `ring×independent` is `≥ 0.20`.
- **H2c_v2:** across the metastable band, the lone pioneer falls back in `≥ 11/12` seeds in both `well_mixed` arms.
- **H2d_v2:** in the melt band, vigilant-basin survival is `≤ 1/12` in all arms; in the metastable and mean-field bands it is `≥ 11/12` in all arms.
- **H2e_v2 (strong form, may fail):** for every `η` in the metastable band, both `well_mixed` arms escape `≤ 1/12`. This could fail because block-correlated noise in `K_24` produces global fluctuations of `m`.
- **H2f_v2 (analytic sanity check):** in the mean-field band, all arms escape `≥ 10/12`.

**E3**
- **H3a_v2:** `faithful_obsolete_aim` shift balanced accuracy is `≤ 0.65`, `fork_without_amnesia` beats it by `≥ 0.15`, and wins in `≥ 8/10` seeds.
- **H3b_v2:** `fork_without_amnesia` repeat-trap avoidance beats `amnesiac_fork` by `≥ 0.10` and wins in `≥ 7/10` seeds, while its shift balanced accuracy is no more than `0.05` below `amnesiac_fork`'s.

A `PASS` is never a certificate (`NEVER_CERTIFIED_BY_FINITE_LOGS`). A `DEFEATED` is recorded as is, and the gates are not revised.
