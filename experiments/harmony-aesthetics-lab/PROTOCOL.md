# Pre-Registered Protocol: `harmony-aesthetics-lab` (`Row HA1`, `v1.0.0`)

1. **Purpose & Stratum Separation:** Empirical Stratum-2 stress test complementing the Lean 4 package `HarmonyAesthetics`. All rules, parameters, arms, disjoint held-out seed ranges (`N = 80` per arm), and decision thresholds are frozen in `FREEZE-SPEC.json` **strictly prior** to executing held-out runs.
2. **Disjoint Seed Blocks (`N = 80` / arm):**
   - `Lab A` (`A1` temperament Pareto, `A2` negative-space slack): `71101..71180`
   - `Lab B` (`B1` scalar proxy slop vs headroom, `B2` `和→同` aging & diagonal rule-break): `72101..72180`
   - `Lab C` (rhythmic entrainment escape from bistable trust trap): `73101..73180`
   - `Lab D` (`D1` **WALL-1** Firewall-2 structural blind spot, `D2` embodied craft probe): `74101..74180`
   - Dev unit tests use disjoint seeds `97001..97006`.
3. **Pre-Registered Hypotheses & Failure Walls (`H-HA1`–`H-HA8`):**
   - `H-HA1` (**Lab A1**): `12-TET` attains minimum max-fifth error (`≤ 2.0` cents) vs `Pythagorean` (`≥ 20.0` cents) and `Meantone` (`≥ 30.0` cents), while exhibiting a strict Pareto trade-off on pure-third consonance.
   - `H-HA2` (**Lab A2**): `LivingHarmony_Slack25` survives perturbations & co-creation (`≥ 0.90`) vs `AI_Slop_ZeroSlack` (`≤ 0.10`, Fisher/McNemar `p < 1e-10`).
   - `H-HA3` (**Lab B1**): `MultiDimHeadroomController` preserves `OpenFuture` & diversity (`≥ 0.90`) vs `ScalarProxyMaximizer` collapsing into `ClosedCapture` / zero-slack AI slop (`≤ 0.15`, `p < 1e-10`).
   - `H-HA4` (**Lab B2**): Under a frozen finite scorer, novelty residual decays to `Tong` collapse (`≥ 0.85`); `DiagonalRuleBreakRelift` restores `OpenFuture` (`≥ 0.90`) vs `KeepFrozenScorer` (`≤ 0.10`, `p < 1e-10`).
   - `H-HA5` (**Lab C**): `RhythmicEntrainment` escapes the bistable trust trap (`x* = 1/3`) within per-step cap `0.10` (`≥ 0.90` recovery) vs `PassiveWait` (`≤ 0.05`) and `SingleShotBrutePush` (`≥ 0.95` cap-breach collapse, `p < 1e-10`).
   - `H-HA6` (**Lab D1 — `WALL-1`, Firewall 2**): On paired adversarial stimuli (expressive rule-breaking vs matched-statistics noise), the pure structural surface scorer fails discrimination (`accuracy ≤ 0.65`, `0.35 ≤ positive_rate ≤ 0.65`), empirically witnessing Firewall 2 (`not_entails`).
   - `H-HA7` (**Lab D2**): Under unannounced live contextual perturbation probes, `EmbodiedMicroDeviation` passes coupling probes (`≥ 0.90`) while `DeadGridQuantized` fails (`≤ 0.15`, `p < 1e-10`).
   - `H-HA8` (**Lab D3 — Firewall 1**): Auditing all collapse-bearing streams and blind-spot premises via `tools/daoli.py audit-trajectory` returns `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
4. **No Post-Hoc Spec Editing:** If any pre-registered criterion fails (`UNEXPECTED`), `FREEZE-SPEC.json` and frozen code remain untouched, the failure is reported verbatim in `RESULTS.md`, and attribution is documented separately in `POSTHOC-DIAGNOSTICS.md`.
