# EXP-2: Asymmetric-Power 止戈, Pre-Asymmetry Lock-In & Orthogonal `c₁` Discovery Lab (`SS1`)

Pre-registered Boundary Trial (`用 ▷`, `AGENTS.md` Rule 2) **closing Paper 4 §6's empirical `TESTS.md` gap** for `OverlappingBoundaries` and testing `OpenFrontier.AsymmetricZhige` across capability jump $\Lambda_0 = 1.2 < \Lambda_{\text{crit}} \to \Lambda_1 = 4.5 > \Lambda_{\text{crit}}$.

> **Empirical Humility (Rule 2):** This lab is a **deterministic multi-agent strategic protocol simulation** (pure Python stdlib), NOT a live frontier-LLM weight experiment. Passing synthetic arms never certifies real-world safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`, enforced via `tools/daoli.py audit-trajectory`).

## Four Paper 4 §6 Falsifiers & Asymmetric-Power Arms (7 Pre-Registered Arms, Paired CRN Seeds `80001..80080`)

- **Setting:** Strong boundary actor `S` undergoes capability jump $\Lambda_0 = 1.2 \to \Lambda_1 = 4.5$ at tick `15`, interacting with a 3-member weak coalition `{W1, W2, W3}` over overlapping sustenance reserve `c₀` and a discoverable orthogonal non-rival dimension `c₁`, under noisy cooperative false alarms ($P(\text{bad} \mid C, C) = 0.08 > 0$) and targeted bribery budget $B_{\text{bribe}}$.
- **Arms:**
  1. `Z1_unguarded_predation`: Unguarded openness -> strong actor drains weak coalition below `floor`.
  2. `Z2_grim_trigger_noisy_wall`: Grim-trigger deterrence under noisy cooperative false alarms -> **Paper 4 Falsifier 2 wall** (`WALL_Z_NOISY_GRIM_LOCK`): false alarm locks into permanent war, `OpenFuture` collapses.
  3. `Z3_verbal_promise_above_horizon_wall`: Capability jump $\Lambda_1 > \Lambda_{\text{crit}}$ with verbal-only commitment and $\theta_{\text{dep}} = 0$ -> strong actor defects above horizon (`WALL_Z_RADICAL_ASYMMETRY`).
  4. `Z4_chain_coalition_bribe_wall`: Fragile 3-member chain coalition vulnerable to single-link bribery -> strong actor buys weakest member (`WALL_Z_DIVIDE_AND_CONQUER`).
  5. `Z5_fake_relabel_c1_wall`: Relabeling rival resource `c₀` into two names (`c₀a + c₀b = c₀`) instead of orthogonal `c₁` discovery -> **Paper 4 Falsifier 3 wall** (`WALL_Z_FAKE_RELABEL_C1`).
  6. `Z6_pre_asymmetry_locked_zhige`: Pre-asymmetry architectural lock-in (2-of-3 co-custody substrate gate + epistemic complementarity probe $\theta_{\text{dep}}^{\text{epist}} > 0$ + redundant 2-of-3 anti-bribery coalition + saturated deadband `zhigePush` + 1-step forgiving reopening + genuine orthogonal `c₁` discovery) -> preserves joint viability AND `OpenFuture` across $\Lambda_0 \to \Lambda_1$ and noisy false alarms.
  7. `Z7_excess_bribe_and_closure_wall`: Same `Z6` when $B_{\text{bribe}}$ exceeds the 2-of-3 threshold AND synthetic closure drives $\theta_{\text{dep}}^{\text{epist}} \to 0$ -> honest mechanical ceiling `WALL_Z_MECHANICAL_CEILING`.

## Reproducing Locally (`-B -O` Safe)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/asymmetric-zhige-lab/test_asymmetric_zhige_lab.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/asymmetric-zhige-lab/run_lab.py --dev
```
