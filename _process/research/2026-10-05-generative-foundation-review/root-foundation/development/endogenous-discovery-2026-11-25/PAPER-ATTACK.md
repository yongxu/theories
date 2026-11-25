# Paper attack: endogenous registration of a change without pre-wired probes or fixed epochs

*AI-written (t4-endogenous-disc, Track 4, 25 November 2026). First drafted before any Lean of this track; revised after the hostile Astra Ultra Round 1 attack (`01a2128d-3a14-7912-8e3c-dbb317d763df`) and Round 2 Lean audit (`01a212c7-04e4-7e41-bc53-807e797150fc`) recorded in [CRITIQUE-LOG.md](CRITIQUE-LOG.md). Follows `AGENTS.md` Rules 1–7.*

## 0. What this advances (Rule 6)

A claim put to a test that could fail, on the first open question of [the direction page](../../../../../DIRECTION.md#what-we-do-not-know): under what exact conditions an adaptive loop comes to register an unread drain endogenously, before irreversibility.

The positive witnesses so far lean on something handed in. `OpenEndedComposition.EndogenousSiteDiscoveryWitness.endogenous_site_discovery_protects_both` detects through `obsResidual`, a scalar readout of the very site that drains, outside `family.obs`, over an epoch type `Bool` and a site type `Site2` that name in advance the one upgrade and the one site; `SeamLoop.detected_upgrade_execution_witness` branches on that readout. `EndogenousEmergence.emergentLoop` registers from the task return alone, over one stock, two actions and a fixed hypothesis list.

**The claim, as narrowed by the attacks.** A world-free watch — one loop transformer whose definition names no world, site, drain, deadline or epoch count — registers (`respond = id`, lawful `sameK` and `sameO`), at the earliest step any controller `L'` reproducing the task `L` on every keyed stationary world *together with* a detector `D` on `L'` silent on every keyed stationary course can, that the returns the loop already receives contradict the stationary model at its grain (`watch_earliest`). No loop separates a draining world from its healthy twin from those returns (`healthy_twin_indistinguishable`, `healthy_twin_same_course`). On two synthetic worlds with disjoint protective actions (`remedyWorld`), choosing `.left` at `t = 0` distinguishes them only by breaching the `false` world's floor, and no single fixed `(S, L)` keeps both worlds at `≥ 2` (`remedy_not_identified`). Registration is a trigger for local verification, not a diagnosis or remedy selection.

**What no theorem here can certify (Round 1 FATAL finding 1 — Rule 2 boundary).** That a return is the task's own return and not a readout planted for detection is a matter of provenance, not of the mechanism: given `obsResidual` as its return, the same `watch` monitors the old wire. Return provenance per witness in §3:
- `watch_thin_in_time` (R1), `watch_thin_too_late` (R2), `healthy_twin_same_course` (R4), `exo_no_rescue` (R5), and `capture_locks_registration` (R8) all reuse `EndogenousEmergence`'s pre-existing `StrainWorld.sense` (`wThinStrain`, `wEndo`, `wExo`) unchanged, with the same `alwaysExtract` task loop, `id` grain, and `restraintAct` response across the compared worlds (`wThinStrain` at `12` vs `13`; `wEndo` vs `healthyTwin wEndo`; `wEndo` vs `wExo`).
- `clock_reading_survives` (R3) reuses `wThinStrain.sense` from start `13` under the separate controller `clockLoop 3` (holding `7` from step `3`, with `6 ≤ stock` throughout). `multi_site_local` (R9) reuses `wEndo.sense` and `wUnstrained.sense` under `roundRobinTwo`, `Prod.fst` key, and `siteRestraint`.
- `remedyWorld` (`obs _ _ x' := x'`, returning post-step stock directly), `freshLabelWorld` (`wEndo.sense x' .extract`), and `heteroIntact` (`stationaryLaw (fun n => n % 2)`) are synthetic negative-control worlds built specifically for those separations; in `remedy_not_identified` (R6), the two individual rescues deliberately use opposite responses (`.left` vs `.right`), while the universal impossibility ranges over every single fixed `(S, L)`.

Whether an actual loop's return is of this kind is a Rule 2 recognition.

## 1. Objects (Board Rule 3 / Rule 9)

Reused: `EndogenousEmergence.UnguidedLoop`, `StrainWorld`, `closedOrbit`, `wEndo`, `wExo`, `wThinStrain`; `CausalConeDownstream.UpstreamLaw`, `ConeExtension`, `upOrbit`, `coneOrbit`, `coneOrbit_proj_eq_upOrbit`, `clockMech`, `upOrbit_clockMech_snd`, `embedUnguided`, `extractUnguided`, `upstreamOfStrain`, `strainWorld_upOrbit_eq_closedOrbit`; Part B's `feed`, `feed_lockstep`; Part A's `gatedOrbit`.

Placed in `Becoming/EndogenousDetectionRace.lean`, Part C (after Part B; one added import, `Becoming.CausalConeDownstream`, adding one module to the closure with no cycle):

```lean
abbrev loopOrbit (Lw : UpstreamLaw U Obs Act) (L : UnguidedLoop S Obs Act) (u₀ : U) : Nat → U × S :=
  upOrbit Lw (embedUnguided L) (fun _ => ()) u₀
def loopAct Lw L u₀ t : Act := L.act (loopOrbit Lw L u₀ t).2
def loopRet Lw L u₀ t : Obs := Lw.obs (loopOrbit Lw L u₀ t).1 (loopAct Lw L u₀ t) (Lw.stepU …)
def stationaryLaw (base : Act → Obs) : UpstreamLaw Unit Obs Act := ⟨fun _ _ => (), fun _ a _ => base a⟩
def Reproduces (Lw : UpstreamLaw U Obs Act) (u : U) (L' : UnguidedLoop S' Obs Act) (L : UnguidedLoop S Obs Act) : Prop :=
  ∀ t, loopAct Lw L' u t = loopAct Lw L u t
def LawfulEq {α : Type} (same : α → α → Bool) : Prop := ∀ x y, same x y = true ↔ x = y

structure Watch (S K Obs : Type) : Type where
  task : S; memo : K → Option Obs; flagged : K → Bool; alarm : Bool
def watchDiffers (sameO : Obs → Obs → Bool) : Option Obs → Obs → Bool
  | none, _ => false | some p, o => !sameO p o
def watch (L) (key : Act → K) (sameK) (sameO) (respond : Act → Act) : UnguidedLoop (Watch S K Obs) Obs Act
```

Records are indexed by the intended contact `key (L.act m.task)`. On every update, `watch` computes `hit := watchDiffers sameO (m.memo c) o` from the actual executed return `o` and passes `o` to `L.update`. Public `alarm` persists unconditionally (`watch_alarm_mono`), whereas per-key `flagged c` persistence (`watch_flag_mono`) is proved under `LawfulEq sameK` (specifically using `sameK x y = true → x = y`, without which an asymmetric `sameK` can let a later contact clear an earlier key's flag while `alarm` stays `true`). Setting `respond = id` gives pure registration.

## 2. General theorems (proved in `Becoming.EndogenousDetectionRace`, 0 axioms)

| # | Declaration | Statement |
|---|---|---|
| C1 | `loopOrbit_replay`, `loop_lockstep` | `(loopOrbit Lw L u t).2 = feed L (loopRet Lw L u) t`; hence, by `feed_lockstep`, returns of `L` agreeing before `T` on two worlds (arbitrary state types) give equal internal states and actions at `T`. Fixed-policy lockstep; no exactness over all experiments is claimed. |
| C2 | `follows_while_consistent`, `follows_while_consistent_acts` | For any intact world `(Lw₂, u₂)` on which `L'` satisfies `Reproduces Lw₂ u₂ L' L`, whenever `L`'s returns on `(Lw₁, u₁)` agree with its returns on `(Lw₂, u₂)` *before* `T`, `L'` tracks `L`'s world state on `(Lw₁, u₁)` and matches its intact internal state through `T`; binding `D : S' → Bool` on the same `L'` silent along `(Lw₂, u₂)`, `L'` takes `L`'s actions and keeps `D = false` through `T`, and reaches `L`'s world state at `T + 1`. |
| C3 | `watch_id_orbit` | `respond = id`: on every world the watch takes `L`'s actions and world states and its `task` equals `L`'s state (zero added actions; memory/comparison costs are not modeled). |
| C4 | `watch_flag_iff` | Under `LawfulEq sameK`, `LawfulEq sameO`, `respond = id`: class `c` is flagged at `t` iff `∃ j < k < t` with both intended contacts in class `c` and differing returns. |
| C5 | `watch_quiet_iff_fits` | Under `LawfulEq sameK`, `LawfulEq sameO`, `respond = id`: `alarm = false` at `T` iff `∃ b : K → Obs, ∀ k < T, loopRet … k = b (key (loopAct … k))`. |
| C6 | `watch_reproduces_on_stationary` | Under `LawfulEq sameK` and reflexive `sameO` (`∀ o, sameO o o = true`), for any `respond` and any `b : K → Obs`, `watch` satisfies `Reproduces` on `stationaryLaw (b ∘ key)` and keeps `alarm = false` at all `t`. |
| C7 | `watch_earliest` | Under `LawfulEq sameK` and `LawfulEq sameO`: while the registering watch (`respond = id`) has `alarm = false` at `T`, every `L'` reproducing `L` on every `stationaryLaw (b ∘ key)` together with any `D : S' → Bool` silent on all of those keyed stationary runs takes `L`'s actions and keeps `D = false` through `T`, and reaches `L`'s world state at `T + 1`. |
| C8 | `watch_alarm_of_flag`, `watch_alarm_iff_exists_flag`, `watch_quiet_iff_all_unflagged`, `watch_flag_mono`, `watch_alarm_mono`, `watch_turns`, `watch_respond_until_alarm` | `alarm` is unconditionally monotone, while per-key `flagged` monotonicity is proved under `LawfulEq sameK`; under `LawfulEq sameK`, `alarm = true ↔ ∃ c, flagged c = true`; an intended use of a flagged class executes `respond` (changing the action whenever `respond a ≠ a`, and leaving unflagged classes untouched); while `watch … id` has `alarm = false` at `T`, `watch … respond` matches `watch … id` on world state and `Watch` state (`task`, `alarm`, `flagged`, `memo`) at every `t ≤ T + 1` (the responding action at `T + 1` can already differ if `alarm` first fires at `T + 1`, as at step `3` in R1). |

**Optimality is relative to a family.** C7 is exact for the keyed-stationary family. An intact family that restricts admissible maps relative to all stationary maps (e.g. a two-contact world where contact B is constrained to pay the complement of A) admits sound detectors that trigger on first contacts where `watch` cannot; C2 (`follows_while_consistent_acts`) bounds such detectors against their own intact family. Randomized controllers are outside this comparison.

## 3. Witnesses, premise-drop ledger, and firewall (proved, 0 axioms)

Task loop `alwaysExtract` (`EmergenceAct`, ignores returns), `restraintAct := fun _ => .safe`, `key = id`, lawful `sameEmergenceAct` and `Nat.beq`. Deadline: `xCrit = 6`, independent of the evidence.

| # | Declaration | Keeps | Drops / varies | Conclusion |
|---|---|---|---|---|
| R1 | `watch_thin_in_time` | `wThinStrain` (`sense`), `strainWatch` | — (start `12`) | Returns `11, 11, 10`; `alarm = false` at `2`, `alarm = true` and stock `6` at `3`; holds `6` for all `t ≥ 3`; `alwaysExtract` hits `3 < 6` at `4`. By `watch_earliest` at `T = 2`, every `(L', D)` reproducing `alwaysExtract` and silent on keyed stationary worlds extracts through `2` and reaches `6` at `3` (zero slack). |
| R2 | `watch_thin_too_late` | same | start `13` | Returns `11, 11, 11, 8`; `alarm = false` at `3`, `alarm = true` at `4` with stock `4 < 6` (and `0` at `5`). Joined to `thin_strain_band_universal_collapse` via `watch_earliest` at `T = 3`: every `(L', D)` reproducing `alwaysExtract` on every keyed stationary world with `D` silent on every keyed stationary course extracts through `3`, keeps `D = false` through `3`, hits `4` at `4`, and fails `Viability.Kernel`. |
| R3 | `clock_reading_survives` | `wThinStrain.sense` from `13` | stationary reproduction → `clockLoop 3` | `clockLoop 3` (derived from `CausalConeDownstream.clockMech` via `extractClock_snd`) holds stock `7` for all `t ≥ 3` (`6 ≤ stock` for all `t`) while failing `Reproduces` on every stationary world. |
| R4 | `healthy_twin_indistinguishable`, `healthy_twin_same_course` | `wEndo.sense` returns | physical drain (`healthyTwin`, physical stock fixed at `14`, auxiliary var evolving by `wEndo.stepStock`) | Derived via `CausalConeDownstream.coneOrbit_proj_eq_upOrbit`: for every `S, L, D, t`, internal state, action, and return are identical in `wEndo` and `healthyTwin wEndo`; `strainWatch` alarms at `t = 2` in both despite zero physical drain in the twin. |
| R5 | `exo_no_rescue` | pre-response returns (`t < 2`), alarm at `2` | protective efficacy (`wExo`) | Same returns through `1`, `alarm = true` at `2` in both; `wExo` drops to `4 < 6` at `5` and `0` at `6` despite executing `.safe` at `2`. |
| R6 | `remedy_not_identified` | identical `3, 2` returns along `.draw, .draw` before `t = 2` | common surviving response (`remedyWorld` synthetic) | Alarm at `2` in both; each world stays `≥ 2` under its own response (`.left` vs `.right`); no fixed `(S, L)` keeps both `≥ 2` (probing `.left` or `.right` at `t = 0` distinguishes them only by driving the other world to `0 < 2`). |
| R7 | `grain_two_sided` | `freshLabelWorld`, `heteroIntact` (synthetic) | grain `key` (`id` vs `fun _ => ()`) | On `freshLabelWorld`, `id` never alarms (every `(L', D)` reproducing `freshLabels` on every `id`-stationary world with `D` silent on every `id`-stationary course hits `3` at `5` and `0` at `6` while `D = false`), whereas `fun _ => ()` alarms at `2` (every action in `freshLabelWorld` draws, so grain affects registration, not survival there); on `heteroIntact`, `fun _ => ()` false-alarms at `2` while `id` never alarms. |
| R8 | `capture_locks_registration` | R1 | action admission (`gatedOrbit`) | Open gate matches `loopOrbit` (`≥ 6`); gate locking out `.safe` from `t = 3` lets `strainWatch` register (`alarm = true`, intends `.safe`) at `6`, executes `.extract`, and drops to `3 < 6` at `4` and `0` for `t ≥ 5`. |
| R9 | `multi_site_local` | positive witness (`wEndo` on site `0`, `wUnstrained` on `s + 1`) | — | Unbounded `Nat` sites, `roundRobinTwo` visiting sites `0, 1`, site-preserving `siteRestraint`: site `0` flags at `3` and holds `10 ≥ 6` for all `t ≥ 3`; every healthy site `s + 1` stays unflagged at `14` for all `t` and every `s`; odd steps execute `(1, .extract)`. |
| F1 | `watch_registration_metaethical_firewall` | `WatchRegisteredViable 12` | — | Admits `Rival` bounded significance excluding `.downstream`, pairs with `Clearing.center_not_derived`, and refutes any uniform implication `∀ x₀ sig, WatchRegisteredViable x₀ → Unrestricted sig` given inhabited `Pos` and `F`. |

## 4. Rule 9 placement and debt

All new Lean is Part C of `Becoming/EndogenousDetectionRace.lean`. `loop_lockstep` derives from `feed_lockstep`; `clockLoop_state` and `freshLabels_act` share `extractClock_snd` derived from `CausalConeDownstream.upOrbit_clockMech_snd`; `healthy_twin_indistinguishable` derives from `CausalConeDownstream.coneOrbit_proj_eq_upOrbit`. Cross-file debt left for owners outside Track 4's isolated file scope: `EndogenousEmergence.unguided_obs_lockstep`, `silent_cliff_universal_lockstep`, and `zero_probe_endo_exo_indistinguishable` remain independent inductions in `Becoming.EndogenousEmergence` until a shared prefix-replay lemma is placed below them. (`CausalConeDownstream.universal_causal_cone_invariance` already composes two applications of `coneOrbit_proj_eq_upOrbit`.)

## 5. Callers and changed files

`Becoming.HandoffOptionEntry` and `Becoming.PerformativeRecognition` directly import `Becoming.EndogenousDetectionRace`, and `Becoming.SeamLoop` calls it transitively; all existing Part A–B declarations keep their exact names, types, and proofs. Working tree paths changed/added vs `main` (`b36a2727a`):
1. `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousDetectionRace.lean`
2. `experiments/hard-unknowns/test_endogenous_discovery_tampers.py`
3. `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/endogenous-discovery-2026-11-25/PAPER-ATTACK.md`
4. `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/endogenous-discovery-2026-11-25/CRITIQUE-LOG.md`

## 6. What is not shown (Rule 2)

- That any actual loop's return is the task return and not a planted readout (§0), or that its intact world is stationary at its grain; observation noise on a repeated key with differing realized returns makes `watch` alarm (C6 holds only on stationary worlds); tolerance grains on returns are not treated.
- **Failed recognition, kept.** Replaying `protocol_8slot_benchmark.py`'s 40 default unshifted trials (1,600/1,600 replies matching `truth`), the first-return watch keyed by requester slot alarmed in **40 of 40** intact trials (first at steps 2–11) because a repeated slot can have different correct replies as stock changes. The benchmark computes `truth` from stock and request and branches on `reply == truth`; applying `follows_while_consistent_acts` (C2) to the benchmark is **conditional** on explicitly modeling that truth feedback and verifying the shared observation interface, intact reproduction, and equal-prefix premises (not formalized here).
- Which response protects, and that the protective action is admitted (R5, R6, R8).
- Composition of two evolving pools (open question 2) is not addressed.
- No probability, rate, memory cost, or randomized controller.
