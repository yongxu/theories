# Non-Possessive Support Lab: Seeded Simulations of the Lean Cases (`non-possessive-support-lab` v1.0.0)

*A seeded, reproducible simulation of the cases of `GenerativeViability.NonPossessiveSupport` (`L1`, `0` axioms) and of the real-number three-class threshold (no Lean theorem since 30 November 2026) over `240` seeds `8001..8240` (`40` per regime, pure Python stdlib, `-O`-safe). It landed in the same commit as those proofs, with no freeze file; the verdict column below is fixed text in the runner and the thresholds in `latest_summary.json` landed with the results, so it is not a pre-registered or held-out test and no outcome below is a prediction that could have failed. Its rates are sampled frequencies of seeded random events (`LF6` is a Moran birth–death process), which the Lean files do not state. A `DEFEATED_*_WALL` label marks the regime built for a boundary of a Lean case.*

## Summary Table (Constructive Regimes & Kept Failure Walls)

| Regime | Seeds | Constructive Metric | Kept Failure Wall(s) | Verdicts |
|---|---:|---|---|---|
| **LF1 — Anti-Martyrdom & Duty-Cycle Cone** | `8001..8040` | Duty-cycle `P=2`: `1.000`; Coalition `m=2`: `1.000` | Continuous martyrdom: `0.000`; Solo deficit > surplus: `0.000` | `SUPPORTED` + `DEFEATED_MARTYRDOM_WALL` + `DEFEATED_SOLO_DEFICIT_WALL` |
| **LF2 — Possessive vs. Enabling Fiber Split** | `8041..8080` | Identical coupled reserve: `1.000`; Enabling post-exit: `1.000` | Possessive post-exit: `0.000`; Premature exit (`t < K`): `0.000` | `SUPPORTED` + `DEFEATED_CAPTIVE_EXIT_WALL` + `DEFEATED_PREMATURE_EXIT_WALL` |
| **LF3 — Assimilation vs. Plurality** | `8081..8120` | Plural XOR `O_A x O_B`: `1.000` (option space `4.10x`) | Assimilated mirror `O_A x O_A`: `0.000`; High coord overhead: `0.000` | `SUPPORTED` + `DEFEATED_ASSIMILATION_WALL` + `DEFEATED_COORD_OVERHEAD_WALL` |
| **LF4 — Indispensability vs. Handoff** | `8121..8160` | Self-effacing handoff: `1.000` | Indispensable sole carer: `0.000`; Abrupt unannounced exit: `0.000` | `SUPPORTED` + `DEFEATED_SINGLE_POINT_WALL` + `DEFEATED_ABRUPT_HANDOFF_WALL` |
| **LF5 — Vulnerability-Tolerant Symmetric Gate** | `8161..8200` | `careFieldGate` pool: `1.000`, vuln admission: `0.816`, protector extraction blocked: `1.000` (`p_vuln_max = 0.3333`) | Ungated predation: `0.000`; Rigid `strictNonDrainGate` vuln admission: `0.000`; Correlated crisis (`p_vuln = 0.50 > 1/3`) unbounded: `0.000` / capped admit: `0.449` | `SUPPORTED` + `DEFEATED_PREDATION_WALL` + `DEFEATED_RIGID_EXCLUSION_WALL` + `DEFEATED_CORRELATED_CRISIS_WALL` |
| **LF6 — Selection & Stealth Camouflage** | `8201..8240` | Gated complementary wide persistence: `0.825` | Unmediated unreturned outlay: `0.150`; Stealth spoofed vulnerability bursts: `0.000` | `SUPPORTED` + `DEFEATED_UNRETURNED_SELECTION_WALL` + `DEFEATED_STEALTH_CAMOUFLAGE_WALL` |

## Honest Boundaries (Rule 2)

1. **Correlated crisis ceiling (`LF5`):** When simultaneous vulnerability exceeds the exact `L2` phase boundary `s_act / (s_act + d_vuln) = 1/3`, no per-tick surplus-matched gate can admit everyone without external renewal or reserve buffering.
2. **Stealth spoofing wall (`LF6`):** A symmetric vulnerability-tolerant gate without independent reserve-residual verification (`AffectedPartyVerification` / `SeamLoop`) can be drained by predators spoofing the vulnerability flag below review cadence.
3. **Timing boundaries (`LF2`, `LF4`):** Both enabling scaffolding and self-effacing handoff fail if unilateral exit or abrupt departure occurs before scaffolding/transfer completes (`t < K`).
4. **Coordination overhead wall (`LF3`):** Plural diversity only beats assimilation inside the viability cone where coordination overhead stays below joint complementarity gain.
5. **Scope limit (`not_entails`):** These simulations test dynamical viability of non-possessive coupling architectures; they do not model subjective affection, moral motivation, or derive any ethical obligation.

Reproduce: `python3 -B -O experiments/non-possessive-support-lab/run_non_possessive_support_lab.py && python3 -B -O -m unittest experiments/non-possessive-support-lab/test_non_possessive_support_lab.py`.
