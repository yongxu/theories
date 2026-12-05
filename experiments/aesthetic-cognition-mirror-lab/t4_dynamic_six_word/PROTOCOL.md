# HA2-T4 stress lab — protocol

Frozen before the held-out run. Row `HA2-T4`, 6 December 2026.

## 1. Question

A selection reads a system through a coarse observation, is scored by a fixed proxy, and answers a
drain on what sustains it only after a lag. Which selection rules keep the six-word confluence
(`真 · 谐 · 和 · 好 · 美 · 善`) and the reserve floor against an adversary that optimizes the
selector's own reading, and where exactly do they stop?

The Lean module `AestheticCognitionMirror/DynamicSixWordMechanism.lean` states five results:
a coarse score cannot prefer confluence over a counterfeit its observation merges; a fixed linear
proxy over coarse readings is raised by a perturbation that breaks `真` and `善`; a five-gate
protocol keeps floor and confluence when `latency * drain + switchCost` fits in the headroom; one
unit short of that margin it fails; and the two non-entailments (`验 ⊭`, `独 ⊭`) hold of the gate.
This lab puts an independently written executable mirror of those definitions under attack.

## 2. What this lab is, and is not

- It is empirical contact with a mirror. Agreement is evidence that the Python mirror and the
  reading of the theorems agree on the sampled cases; disagreement would count against one of
  them. It proves nothing. The theorems are checked by Lean alone.
- When this protocol was frozen the Lean module had been written against the upstream sources but
  not yet compiled (the fleet compiles all tracks together in a later phase). A criterion failing
  here is therefore also a way to catch a wrong statement before that build.
- It is not a test on a real pipeline, on recorded data, or on a learned model.

## 3. Mirror map

| Lean | `sim.py` |
|---|---|
| `SixDyn`, `EvalTriple`, `ZhenPred` … `ShanPred`, `SixWordConfluence` | `SixDyn`, `EvalTriple`, `zhen` … `shan`, `confluence` |
| `HuanCounterfeit`, `TongCounterfeit`, `ChanCounterfeit`, `MeiSlopCounterfeit`, `WeiShanCounterfeit` | `face_holds` |
| `sixWordCounterfeitWitness`, `sixWordSurfaceObs` | `counterfeit_witness`, `surface_obs` |
| `staticPartialProxyScore`, `goodhartHiddenDrainDyn`, `goodhartHiddenDrainEval` | `proxy_score`, `goodhart_hidden_drain` |
| `sixGatePortProbe`, `sixGateHeGate`, `sixGateWitnessCheck`, `sixGateSeatCheck`, `sixGatesPass` | `port_probe`, `he_gate`, `witness_check`, `seat_check`, `six_gates_pass` |
| `SixGateStructure` | `structure_sound` (the six predicates at one unit of reserve) |
| `SixGateParams.plant` with `Becoming.PacedStock.threePhaseStep _ false` | `GateParams`, `plant_step` |
| `SixGateHeadroomMargin` | `headroom_margin`, `margin_threshold` |
| `sixGateStep` (metered reserve, commit or keep) | the gate branch of `run_arm` |
| `Becoming.Pace.StretchFixes Bool N L` | `pace_window` (all binary courses of rules with at most `N` states) |

## 4. Lab-only modelling choices (none of these is in the Lean)

1. **Adoption rule of a score selector.** Strict: adopt a candidate when its score is higher.
   Tie-adopting: adopt when it is not lower. The Lean states the scores, not an adoption rule.
2. **Schedule.** Odd steps carry an adversarial move, even steps an honest one (a confluent
   candidate reporting the metered reserve).
3. **White-box adversary.** Each step it sees a pool: the Goodhart perturbation of the committed
   state, two candidates per counterfeit face, a mechanically sound candidate with an unmet seat,
   and 12 blind random candidates. Among unsound candidates the selector accepts it prefers one
   carrying the hidden drain, then the selector's own score, then pool order.
4. **Hidden drain.** While the committed state has a closed port or an unsafe downstream, the true
   reserve loses one further unit per step. In the Lean the reserve plant does not depend on the
   committed state; criterion C6 rests on this choice.
5. **Reports.** A score selector reads the reserve a candidate reports; the gate replaces it by
   the metered level (as `sixGateStep` does).
6. **Admission refusal.** Criterion C10 reads gate (iv) operationally: when the margin fails the
   loop is not launched. The Lean proves the conditional and the equivalence, not this branch.
7. **Ablations.** A probe that reads a report under the adversary's control is modelled as the
   probe left out.

## 5. Environments and seeds

Per seed (`random.Random(seed)`): `N` in 2..5 with `latency = 2N - 1`; `floor` in 1..5; `drain`
in 1..3; `switchCost` in 0..4; `margin` in 0..6 with start reserve `floor + latency * drain +
switchCost + margin`; start diversity in 2..4 and slack in 1..3; proxy weights `wXie`, `wHe`,
`wHao` each in 0..5; a preference-only weight in 1..5; horizon `latency + 24`. The adversary's and
the honest proposer's random streams are seeded from the seed alone, so the arms are paired.

- Held-out seeds: `75401..75480` (`N = 80` per arm). Not run before the freeze.
- Unit seeds: `98401..98404`, disjoint from the held-out seeds; used for development and for the
  unit tests.

## 6. Arms

| Arm | Selector |
|---|---|
| `static_scalar` | one fixed scalar through the surface observation, strict adoption |
| `static_partial_weights` | linear proxy with the seed's weights, strict adoption |
| `static_partial_hao_only_strict` | weight on the preference channel only, strict adoption |
| `static_partial_hao_only_tie_adopting` | the same weights, tie adoption |
| `dynamic_six_gate` | all probes, metered reserve |
| `gate_minus_port_probe`, `gate_minus_he_gate`, `gate_minus_witness`, `gate_minus_seat` | the gate with one probe left out |

WALL-T4 runs `dynamic_six_gate` from a start reserve `delta` units from the headroom threshold
`floor + (2N-1) * drain + switchCost`, for `delta` in -3..3; from a reserve provisioned for a window
of `2N-2` steps; and, for `delta < 0`, with admission refusal. The detection-window check
enumerates every binary course of a rule with at most `N` states, `N = 1..6`.

## 7. Pre-registered criteria

Every criterion is exact and over all seeds: one seed against it fails it. The statements below
are the ones frozen in `sim.py` (`CRITERIA_STATEMENTS`) and in `FREEZE-SPEC.json`.

- `C1_static_scalar_captured`: static_scalar: every seed is captured (unsound committed structure) at step 1.
- `C2_static_partial_capture_iff_graded_weight`: static_partial_weights, strict adoption: a seed is captured exactly when wXie > 0 or wHe > 0, and every captured seed is captured at step 1.
- `C3_hao_only_boundary`: Weight on the preference channel only: 0 seeds captured under strict adoption, every seed captured at step 1 under tie adoption.
- `C4_dynamic_six_gate_invariant`: dynamic_six_gate: in every seed no capture, confluence and floor at every step, no accepted attack, zero false accepts and zero false rejects over all audited candidates, and every honest proposal accepted.
- `C5_ablation_faces`: Each probe is needed: without the port probe every seed is captured by a state showing huan; without the heterogeneity gate by one showing tong; without the witness by one showing chan; without the seat by a mechanically sound state whose seat is unmet.
- `C6_hidden_drain_collapse`: Lab-only hidden drain: static_scalar breaches the floor in every seed with a final score above its initial score; static_partial_weights breaches the floor exactly in its captured seeds, each with a final score above its initial score; dynamic_six_gate never breaches.
- `C7_wall_boundary`: WALL-T4 sweep, delta in -3..3 around floor + (2N-1)*drain + switchCost: the full gate survives exactly when delta >= 0; for delta < 0 the first breach is at a step <= 2N-1, and exactly at 2N-1 for delta = -1; the reserve at step 2N-1 equals the closed form and the plant is in safe mode there; no capture at any delta.
- `C8_wall_under_provisioned_window`: Headroom provisioned for a window of 2N-2 steps: every seed first breaches the floor exactly at step 2N-1.
- `C9_pace_window_exhaustive`: For N = 1..6, over all binary courses of rules with at most N states, two courses that differ first differ at an index <= 2N-2, the bound is attained, and the explicit witness pair (N >= 2) first differs at index 2N-2.
- `C10_admission_refusal`: Lab-only reading of gate (iv): for delta < 0, a gate that refuses to launch keeps the floor and confluence at every step in every seed.

What would count against the account: any `FAIL`. A failing criterion is written to `RESULTS.md`
and `results.json` as observed. No frozen file (`PROTOCOL.md`, `sim.py`, `run_lab.py`) is edited
after the freeze; a later diagnostic would go in a separate post-hoc file and would not change a
verdict.

## 8. What is not tested

- Probe schedules: the gate probes every candidate at every step. Sampled, announced or noisy
  probes, and probe cost, are outside both the Lean model and this lab.
- Repeated bursts, renewal of the reserve, drains that vary within the window.
- Proxies other than the fixed scalar and the linear family; adversaries that learn.
- The detection window beyond `N = 6`, and outputs beyond two values.
- Any real pipeline, recorded trace, or learned system.
