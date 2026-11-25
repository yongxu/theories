# Critique log: endogenous discovery without pre-wired probes (Track 4)

*AI-written (t4-endogenous-disc, 25 November 2026). Records both pre-Lean and post-Lean adversarial audits by `cx -m astra -e ultra --fresh` (gpt-6.2-astra, ultra effort, read-only).*

## Round 1 — Pre-Lean Paper Attack

Session `01a2128d-3a14-7912-8e3c-dbb317d763df` (427 s, verdict **REPAIRABLE**): "Retain the positive theorem about the first stationary-prefix contradiction … The healthy twin makes unrestricted drain identification an impossibility result. The narrower positive construction needs no change to `OpenComposition` or `Grammar`."

| # | Severity | Finding (Astra, condensed) | Disposition |
|---|---|---|---|
| 1 | FATAL | Uniformity does not exclude `obsResidual`: feeding `obsResidual` as `ret` monitors the old wire; provenance is external to the mechanism. | **Accepted.** Narrowed claim to returns already received; stated return provenance per witness and flagged real-system provenance as Rule 2 recognition (`PAPER-ATTACK.md` §0). |
| 2 | FATAL | **Healthy twin:** physical stock fixed at `14`, auxiliary var evolving by `wEndo.stepStock` and generating `wEndo.sense` makes every loop follow identical states and alarms at `t = 2` in both. | **Accepted; proved universally.** Added `healthy_twin_indistinguishable` and `healthy_twin_same_course` (`∀ S L D t`). |
| 3 | MAJOR | `NoFalseTurn` measures policy agreement, not provenance; richer intact families (e.g. B = complement of A, restricting admissible worlds relative to all stationary worlds) allow detectors firing on first contacts. | **Accepted.** Renamed `Reproduces`; stated general lower bound `follows_while_consistent_acts` vs any intact family; scoped `watch_earliest` strictly to the keyed-stationary family. |
| 4 | MAJOR | Detector `D` must live on the same competitor `L'` that satisfies `Reproduces`. | **Accepted.** Bound `D : S' → Bool` on `L'` in `follows_while_consistent_acts` and `watch_earliest`. |
| 5 | MAJOR | Comparator laws required (`LawfulEq sameO` for consistency exactness; reflexivity `∀ o, sameO o o = true` suffices for stationary soundness). | **Accepted.** Separated hypotheses cleanly in `watch_flag_iff`, `watch_quiet_iff_fits`, `watch_earliest` vs `watch_stationary_quiet`, `watch_reproduces_on_stationary`; added `watch_quiet_iff_all_unflagged`. |
| 6 | MAJOR | C1+C3 is fixed-policy lockstep, not all-experiments exactness; log inequality yields no constructive index. | **Accepted.** Dropped `withLog`; kept `loopOrbit_replay` + `loop_lockstep` (derived from `feed_lockstep`). |
| 7 | MAJOR | First stored flag, public alarm, and changed action can differ. | **Accepted.** Added latched `Watch.alarm` (`watch_alarm_iff_exists_flag`) and explicit `respond a ≠ a` clause in `watch_turns`. |
| 8 | MAJOR | Grain is supplied; indexing uses intended contact; `watch.update` computes `hit` on every step and passes `o` to `L.update` (latched `flagged`/`alarm` stay `true` once set). | **Accepted.** Documented intended-contact indexing, latched-flag persistence, and `siteRestraint` site preservation. |
| 9 | MAJOR | Arithmetic of C10–C13 verified; C13 equality restricted to pre-response prefix. | **Accepted.** Restricted `exo_no_rescue` return equality to `t < 2`. |
| 10 | MAJOR | C10 had 2 steps slack; use matched `wThinStrain` pair `12` vs `13` + `thin_strain_band_universal_collapse` + `gatedOrbit` capture gate. | **Accepted.** Proved `watch_thin_in_time` (`12`), `watch_thin_too_late` (`13`), and `capture_locks_registration`. |
| 11 | MAJOR | Premise-drop ledger incomplete; add two rescuable worlds with disjoint remedies. | **Accepted.** Rebuilt ledger in `PAPER-ATTACK.md` §3 (`R1`–`R9` + `F1`), adding `remedy_not_identified`. |
| 12 | MAJOR | **Failed benchmark recognition:** first-return watch alarmed in 40/40 unshifted trials of `protocol_8slot_benchmark.py` (all 1,600 replies correct), because repeated slots return different values as stock changes and the benchmark checks `reply == truth`. | **Accepted and kept (Rule 2).** Logged in `PAPER-ATTACK.md` §6 and `EndogenousDetectionRace.lean` module docstring. |
| 13 | MAJOR | Rule 9: reuse `UpstreamLaw`, `strainWorld_upOrbit_eq_closedOrbit`, `feed_lockstep`; drop duplicate C2/thin-band. | **Accepted.** Built Part C directly on `CausalConeDownstream.UpstreamLaw` and `feed_lockstep`. |
| 14 | MINOR | Placeholder critique log reference. | Resolved by creating and maintaining this log. |

---

## Round 2 — Final Lean, Prose, and Tamper Audit

Session `01a212c7-04e4-7e41-bc53-807e797150fc` (450 s, verdict **REVISE**): found **0 critical proof defects**, **0 unsatisfiable premises**, **0 misbound detectors**, **0 off-by-one errors**, and independently verified all 151 theorems / 230 declarations in `EndogenousDetectionRace.lean`, all 3 caller modules (`HandoffOptionEntry`, `PerformativeRecognition`, `SeamLoop`), and all 40 benchmark trials. All 12 Round 2 findings were fixed:

| # | Severity | Finding (Astra, condensed) | Disposition |
|---|---|---|---|
| 1 | MAJOR | Overstated return provenance across *all* witnesses (`remedyWorld` returns post-step stock; `heteroIntact` returns `n % 2`; individual rescues use `.left` vs `.right`). | **Fixed.** Stated per-witness provenance in `PAPER-ATTACK.md` §0 & §3 and `EndogenousDetectionRace.lean` module docstring; marked synthetic controls explicitly. |
| 2 | MAJOR | Overstated "no loop identifies which response saves" (`remedyWorld`: choosing `.left` at `t = 0` distinguishes them by breaching `false`'s floor; shared `.draw, .draw` prefix gives `3, 2`). | **Fixed.** Restated `remedy_not_identified` accurately in `PAPER-ATTACK.md`, this log, and Lean docstring: every fixed `(S, L)` fails to keep *both* worlds `≥ 2`. |
| 3 | MAJOR | Summaries dropped `D` silence on every keyed stationary course (plus `LawfulEq`, `respond = id`, C2 `before T`, `watch_turns` `respond a ≠ a`). | **Fixed.** Restored every missing hypothesis in `PAPER-ATTACK.md` §0/§2 and `EndogenousDetectionRace.lean` lines 67–98. |
| 4 | MAJOR | Benchmark replay verified (40/40 false alarms across 1,600 correct replies at steps 2–11); claiming it "falls under C2" needs conditional modeling of truth feedback and premises. | **Fixed.** Added exact trial counts/reasons and explicitly stated C2 applicability is conditional on modeling truth feedback and checking the shared-interface, reproduction, and equal-prefix premises. |
| 5 | MAJOR | Rule 9: `clockLoop_state` duplicates `upOrbit_clockMech_snd`; `healthyTwin` is a `coneOrbit_proj_eq_upOrbit` instance; `EndogenousEmergence.unguided_obs_lockstep` cross-file debt remains. | **Fixed locally.** Rebuilt `clockLoop` / `clockLoop_state` on `clockMech` + `upOrbit_clockMech_snd`, and proved `healthy_twin_indistinguishable` via `healthyTwinExt` + `coneOrbit_proj_eq_upOrbit`. Kept cross-file debt recorded in `PAPER-ATTACK.md` §4 for module owners outside Track 4's file scope. |
| 6 | MAJOR | `test_tamper_5` never exercised the universal proof in `remedy_not_identified`; `test_tamper_4` and `test_tamper_7` needed stronger universal/inductive projection coverage. | **Fixed.** Changed `test_tamper_5` to mutate `| .left => cond goodLeft x 0` to `| .left => x` (both individual rescues pass; failure occurs inside the universal proof); strengthened `test_tamper_4`/`4b` (universal detector flip + `clockLoop` projection) and `test_tamper_7`/`7b` (inductive `3 ≤ t` stock check + `(t = 5, s = 2)` projection). |
| 7 | MINOR | `_assert_lean_compile_failed` accepted syntax errors; `test_tamper_1` also lacked concrete reflexivity counterexample. | **Fixed.** Excluded syntax/parse diagnostics and required per-test semantic diagnostic substrings; added `test_tamper_1b` showing `fun _ _ => true` misses the `wEndo` `t = 2` alarm. |
| 8 | MINOR | Prose misdescribed post-response comparison in `watch.update`. | **Fixed.** Stated accurately that `hit` is computed and `o` passed to `L.update` every step, while latched `flagged`/`alarm` persist regardless. |
| 9 | MINOR | Scopes of `freshLabelWorld` (grain affects registration, not survival), `multi_site_local` (all `t` and all `s + 1` while scheduler visits `0, 1`), and firewall (refutes *uniform* implication given inhabited `Pos, F`). | **Fixed** across `PAPER-ATTACK.md`, this log, and Lean doc comments. |
| 10 | MINOR | Stale citations/names (`LawfulEq`, `watchDiffers`, `follows_while_consistent_acts`, no `ReproducesOnStationary`, reflexivity vs `LawfulEq sameO`, complement world restricts admissible maps, noise on repeated key, §3 ledger, direct vs transitive callers). | **Fixed** in `PAPER-ATTACK.md` and above in this log. |
| 11 | MINOR | Two inherited summary sentences for Parts A–B (`closed_trap_outlives_loss` premises; `verdict_leak` specific XOR pair) overstated scope in module docstring. | **Fixed** in `EndogenousDetectionRace.lean` lines 32–36 and 55–57 without modifying Part A or Part B Lean code. |
| 12 | MINOR | Working-tree inventory has 4 paths (`EndogenousDetectionRace.lean`, `test_endogenous_discovery_tampers.py`, `PAPER-ATTACK.md`, `CRITIQUE-LOG.md`). | **Fixed** in `PAPER-ATTACK.md` §5 and here. |

---

## Round 3 — Post-Revision Verification Audit

Session `01a212d6-6ca8-7d01-9a64-6275783989f8` (573 s, verdict **REVISE**) confirmed fixes `#2`, `#4`, `#10`, `#12`, all `153` theorems / `233` declarations, all 3 callers, and `40/40` benchmark false alarms across `1,600/1,600` correct replies, and surfaced 7 final precision items, all fixed before committing:

| # | Severity | Finding (Astra, condensed) | Disposition |
|---|---|---|---|
| R3-1 | MAJOR | `PAPER-ATTACK.md` R2/R7 summaries omitted `D` silence (R2) and `Reproduces` (R7). | **Fixed** in `PAPER-ATTACK.md` §3 (`R2` and `R7`). |
| R3-2 | MAJOR | `test_tamper_7b` passed even if healthy-site stock guarantee was restricted to `t ≤ 3`. | **Fixed.** Added `test_0b_positive_universal_projections` asserting `verify_multi_site_positive_universal (t s : Nat)` (`= 14`) and `verify_twin_positive_universal {S} L D t` compile cleanly on the unmodified module (`0` axioms). |
| R3-3 | MAJOR | Per-key `flagged` persistence (`watch_flag_mono`) needs `LawfulEq sameK`, and C8 `watch_respond_until_alarm` covers world + `Watch` state through `T + 1`, not responding action at `T + 1`. | **Fixed** in `PAPER-ATTACK.md` §1 & §2 (`C8`) and `EndogenousDetectionRace.lean` module docstring. |
| R3-4 | MINOR | Diagnostic matcher allowed `"14"` to match `<stdin>:14:16:` on pure parser error. | **Fixed.** `_assert_lean_compile_failed` now extracts Lean diagnostics before the JSON block, strips `^[^:\n]+:\d+:\d+:\s*` headers, and requires both a semantic error kind and a non-location expression substring. |
| R3-5 | MINOR | Witness provenance grouped `clockLoop 3` (R3, start `13`, `7` from step `3`, `6 ≤ stock`) and `multi_site_local` (R9, `roundRobinTwo`, `Prod.fst`, `siteRestraint`) with `alwaysExtract` single-site runs. | **Fixed** in `PAPER-ATTACK.md` §0 & §3. |
| R3-6 | MINOR | Debt list called `universal_causal_cone_invariance` an independent induction, and `freshLabels_act` repeated `clockLoop_state`'s induction. | **Fixed.** Added `extractClock_snd` (derived from `upOrbit_clockMech_snd`) backing both `clockLoop_state` and `freshLabels_act` (`freshLabels := extractUnguided (clockMech id)`), and corrected `PAPER-ATTACK.md` §4. |
| R3-7 | MINOR | Module header Part A summary blurred which course accrues loss in `closed_trap_outlives_loss`. | **Fixed** in `EndogenousDetectionRace.lean` lines 32–36 (`trapped` continuation accrues `loss₀ + k`, original course's auxiliary state unconstrained). |

Follow-up check on `01a212d6-6ca8-7d01-9a64-6275783989f8` (328 s) confirmed R2/R7 premises, witness provenance, C8 state-versus-action timing, Rule 9 debt, `test_0b` healthy-site projection, and parser-error rejection, and caught 4 remaining items (resolved before commit):
- Added `verify_remedy_positive_universal` (`∀ S L`) and `verify_always_true_sameO_alarm_false` (`= false`) inside `test_0b_positive_universal_projections`, and tightened `test_tamper_1b` to match `fun x x_1 => true` / `sameEmergenceAct` rather than `"Not a definitional equality"`.
- Added `hRep` / `hSilent` to `follows_while_consistent_acts` docstring and `LawfulEq sameK` to `watch_flag_mono` docstring (noting `sameK x y = true → x = y` in `PAPER-ATTACK.md` rather than overstating necessity).
- Tightened `clock_reading_survives` docstring (`7` from step `3` onward, `6 ≤ stock` throughout) and Part A module header (`locked from r' + 1 onward`, `trapped` accrues at least `loss₀ + k`).
