# HA2-T4 — a dynamic six-word mechanism under coarse observation, Goodhart pressure and lag

Row `HA2-T4`, 6 December 2026. Draft memo for the HA2 fleet.

**Status.** The Lean module is written against the upstream sources and has **not been compiled**
(this track runs with `EXACT_LEAN=0`; Phase 2 compiles all tracks in one build). Until that build is
green, read "proved" below as "stated with a proof written in the source". The stress lab is frozen
and has been run: 10 of 10 pre-registered criteria hold on the held-out seeds, 21 of 21 unit tests
pass.

- Lean: [`DynamicSixWordMechanism.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/aesthetic-cognition-mirror/AestheticCognitionMirror/DynamicSixWordMechanism.lean)
  (`namespace AestheticCognitionMirror`, imports `Becoming.*` and `HarmonyAesthetics.*` L1 modules
  only, no Mathlib).
- Lab: [`t4_dynamic_six_word/`](../../experiments/aesthetic-cognition-mirror-lab/t4_dynamic_six_word/)
  ([protocol](../../experiments/aesthetic-cognition-mirror-lab/t4_dynamic_six_word/PROTOCOL.md),
  [results](../../experiments/aesthetic-cognition-mirror-lab/t4_dynamic_six_word/RESULTS.md)).

## The question, and what was found

HA1 separated `真 · 谐 · 和 · 好 · 美 · 善` for a reader of all six coordinates. A real selection
is not that reader: it sees a coarse observation, it is scored by a fixed proxy, and it answers a
drain on what sustains it only after a lag. What can such a reader keep, and where does it stop?

1. **Blindness is exactly the merge.** A score that reads the state through an observation cannot
   prefer confluence over anything the observation merges with it; it hands the counterfeit every
   maximum and admits no sound-and-complete threshold. Conversely, wherever the observation
   separates two states, some score through it does prefer one. So "the observation merges the
   pair" is the whole premise, and the remedy is another reading, not a better score on the same
   one.
2. **A fixed proxy is moved the wrong way by one explicit step.** For every natural weight vector
   on three coarse readings, one perturbation closes the port and breaks the downstream witness
   while never lowering the proxy. It raises the proxy strictly as soon as a graded channel
   carries weight.
3. **A constructive answer.** Five gates (a probe of the port itself, a heterogeneity-and-slack
   gate, a complementary witness, a pre-switch headroom margin, a separate evaluative seat) with a
   metered reserve and a revocable commit keep the floor and the confluence at every reachable
   state, against every sequence of adversarial moves.
4. **The wall is the lag, not the probes.** The loop holds exactly when
   `latency * drain + switchCost` fits in the headroom above the floor. One unit short, the
   reserve is below the floor at the step the switch lands, whatever is proposed, with every probe
   sound.
5. **Two things the gate cannot give itself.** Passing probe prefixes of any finite length do not
   certify eternal confluence (`验 ⊭`), and the mechanical gates entail none of `好`, `美`, `善`
   (`独 ⊭`).

## 1. Proved (Lean source, `Init`-only; machine check pending the Phase 2 build)

| Theorem | What it states | Premises |
|---|---|---|
| `coarse_obs_score_admits_counterfeit_capture` | For any observation space, any `obs`, any `score : SixWordState → Nat` with `score = read ∘ obs`: if `obs` merges a confluent `stGood` with an `stBad` showing any of the five faces, then `score stGood ≤ score stBad`; if `stGood` maximizes the score so does `stBad`; and for no `θ` is `θ ≤ score` both complete and sound for confluence. | `CoarseScoreFactorsThrough obs score`, `SixWordConfluence stGood`, a face holds of `stBad`, `obs stGood = obs stBad` |
| `coarse_obs_separates_iff_some_score_prefers` | Some factored score has `score t < score s` iff `obs s ≠ obs t`. | decidable equality of observations |
| `coarse_surface_score_captured_by_every_counterfeit` | One observation (reserve, friction, shareability, the stated triple) merges the confluent reference with a witness of each of `幻 · 同 · 谄 · 媚 · 伪善`; every score through it ranks each witness at least as high. | the score factors through `sixWordSurfaceObs` |
| `static_partial_proxy_defeated_by_goodhart_hidden_drain` | For all `wXie wHe wHao : Nat` and every state: the perturbation breaks `真`, `善` and the confluence; the proxy does not fall; it rises strictly if `0 < wXie ∨ 0 < wHe`. | none beyond the weights being natural numbers |
| `static_proxy_saturates_without_graded_weight` | With weights `(0, 0, wHao)` no state scores above a state whose preference seat is met. | `v.prefOk = true` |
| `sixGatesPass_sound`, `sixGatesPass_complete`, `six_gates_reject_every_counterfeit` | The Boolean probes pass exactly on the probe-readable structure; every state showing a face is rejected. | — |
| `dynamic_six_gate_preserves_confluence_under_bounded_lag` | From a confluent start inside the headroom margin: the start lies in the invariance kernel of "floor and confluence" for the closed-loop process, and along every move sequence, at every step, the reserve is at the floor or above and the committed state is confluent. | `1 ≤ latency`, `1 ≤ floor`, `SixWordConfluence d₀ v₀`, `SixGateHeadroomMargin p d₀.extReserve` |
| `stealth_burst_exceeds_headroom_beats_dynamic_six_gate` | If `d₀.extReserve < floor + ((N + N - 1) * drain + switchCost)`: for every move sequence the reserve at step `latency` is below the floor, the plant is in safe mode at that step, and the start is outside the invariance kernel. | `latency = N + N - 1`, `1 ≤ latency`, `1 ≤ floor` (no premise on the start's confluence) |
| `dynamic_six_gate_viable_iff_headroom_margin` | From a confluent start, the kernel membership of result 3 holds iff the headroom margin holds. | `1 ≤ latency`, `1 ≤ floor`, `SixWordConfluence d₀ v₀` |
| `stealth_detection_window_lower_bound` | If `L < N + N - 1`, a stretch of `L` steps does not fix `N`-state courses over two values. | — |
| `dynamic_six_gate_boundary_separations` | (`验 ⊭`) any refuter of full-information prefixes of length `T` that is sound for eternal confluence passes the stream that turns to a non-confluent state at step `T`; (`独 ⊭`) the mechanical law (probes (i)–(iii) and margin (iv)) is independent of the evaluative triple and, wherever it holds, entails none of `HaoPred`, `MeiPred`, `ShanPred`. | a confluent and a non-confluent state for the first half; a state where the law holds for the second |

**Joins, not copies.** Each result is a case of something already on the map, so nothing upstream
is restated: the blindness is `Becoming.Kernel.Modal.merged_reads_alike` at a decoder into `Nat`,
and the no-threshold clause is `agree_refutes_closed_cert` at "observed alike"; the reserve plant
is `Becoming.PacedStock`'s three-phase plant in direct-steer mode, so the headroom half of the
invariant is `threePhase_steer_viable_iff` and the wall is `threePhase_steer_at_lag`; the closed
loop is a `Becoming.Viability.Certificate`; the window bound is `Becoming.Pace.pace_law`; the two
non-entailments are `FinitePrefixFirewall.sound_prefix_monitor_passes_bad` and
`EvaluativeIndependence.Independent.not_entails_dep`. What is new is the product: probes that
cover the five faces at every state (HA1 gave one instance per face), composed with the plant
through a metered reserve, and the equivalence that makes the margin exact.

**Where the statements differ from the brief, and why.**

- *The unconditional strict rise is false.* The brief asked that the perturbation raise the proxy
  strictly for any fixed weights. With all weights zero, or with weight only on the Boolean
  preference channel, it ties. The theorem therefore states "never lower" for all weights and
  "strictly higher" under `0 < wXie ∨ 0 < wHe`, and `static_proxy_saturates_without_graded_weight`
  shows the premise cannot be dropped. The capture of result 1 still holds in the tie: the
  counterfeit shares the maximum.
- *Weights are natural numbers.* Negative or real weights are outside the statement.
- *The detection window is a premise.* The wall takes `latency = N + N - 1` as the hypothesis
  `hWindow` and cites the pace law for why no shorter stretch fixes `N`-state courses. The gate's
  lag is not derived from the pace law.
- *"Unannounced" is modelled as reading the coordinate.* The port probe reads the candidate's
  `portOpen` itself. The model has no separate self-report, and the gate probes every candidate at
  every step, so probe scheduling is not in the Lean.
- *The evaluative seat is taken as read.* A move carries the seat's reading; no second triple
  stands behind it. The gate keeps confluence relative to that reading, and `独 ⊭` says the
  reading cannot be computed from the mechanics.

## 2. Empirical (stress lab; evidence about an executable mirror, not proof)

Pure-stdlib Python mirror of the definitions, written separately from the Lean, under a white-box
adversary that sees the selector and a pool of candidates each step (the Goodhart perturbation, two
candidates per face, a seat-only counterfeit, 12 blind random candidates). Held-out seeds
`75401..75480`, `N = 80` per arm, paired across arms; unit seeds `98401..98404` for development.
The protocol, the engine and the runner were hashed into `FREEZE-SPEC.json` before the held-out
run, and no frozen file was edited afterwards.

| Criterion | Observed (80 held-out seeds) |
|---|---|
| C1 static scalar captured | 80/80, at step 1 |
| C2 linear proxy captured iff a graded weight | holds in 80/80 seeds (79 with a graded weight, 1 without) |
| C3 preference-only boundary | strict adoption 0/80 captured; tie adoption 80/80 at step 1 |
| C4 dynamic six-gate | 0/80 captured; floor and confluence at every step 80/80; 0 of 1231 attacks accepted; 0 false accepts and 0 false rejects over 57,168 audited candidates; 1151/1151 honest proposals accepted |
| C5 each probe is needed | minus port probe → `幻` 80/80; minus heterogeneity gate → `同` 80/80; minus witness → `谄` 80/80; minus seat → sound mechanics with unmet seat 80/80 |
| C6 hidden drain (lab-only dynamics) | static scalar breaches the floor 80/80 with its score above the initial score; linear proxy breaches exactly in its 79 captured seeds; gate 0/80 |
| C7 WALL-T4 sweep, `delta` in −3..3 | survives iff `delta ≥ 0` in 80/80 at every `delta`; for `delta = −1` the first breach is exactly at step `2N−1` in 80/80; closed-form reserve and safe mode at `2N−1` in 80/80; no capture at any `delta` |
| C8 window under-provisioned by one step | first breach exactly at step `2N−1`, 80/80 |
| C9 detection window, exhaustive | `N = 1..6`: over all binary courses of rules with at most `N` states, `2N−1` observations are needed and suffice within the horizon; the witness pair first differs at index `2N−2` |
| C10 admission refusal (lab-only reading of gate (iv)) | `delta < 0`: not launched, floor and confluence kept, 80/80 |

Descriptive, not criteria: after its first capture the static scalar is confluent in 0 of 2302
later steps and the linear proxy in 1 of 2270, although an honest candidate is offered every second
step; the captured score keeps rising while the true reserve falls.

What rests on lab-only choices, and is therefore weaker than it looks: C6 depends on a hidden drain
of one unit per step while the port is closed or the downstream unsafe (the Lean plant does not
depend on the committed state); C10 on reading gate (iv) as "do not launch"; the adoption rules
(strict, tie-adopting) and the odd/even schedule are the lab's. C2's "without a graded weight"
side has one seed in the main arm; the 80-seed preference-only arms (C3) carry that boundary.

## 3. Failure walls (kept, not removed)

- **WALL-T4, the lag.** Proved as `stealth_burst_exceeds_headroom_beats_dynamic_six_gate` and
  tight by `dynamic_six_gate_viable_iff_headroom_margin`; observed in C7 and C8. No probe helps:
  the breach comes with zero captures. What a design can do is refuse to commit without the
  margin (C10, lab-only), shorten the window, or hold more headroom.
- **Finite prefixes (`验 ⊭`).** However long the gate has passed, the stream that turns next is
  passed by every sound prefix refuter. The invariant of result 3 is about the closed loop under
  its premises, not about a system observed to pass.
- **The seat (`独 ⊭`).** Gates (i)–(iv) do not yield gate (v). The lab's "minus seat" arm is the
  same wall seen empirically.
- **The saturating channel.** A proxy with weight only on a Boolean channel is not strictly
  improved by the perturbation. It is not safe either: it cannot prefer confluence over the
  counterfeit (result 1), and a tie-adopting selector is captured at step 1 (C3).
- **Not modelled, in Lean or lab.** Sampled, announced or noisy probes and probe cost; a
  self-report that differs from the coordinate; repeated bursts, renewal, drains that vary inside
  the window; a seat that reads wrongly; proxies beyond the fixed scalar and the linear family;
  any real pipeline, recorded trace or learned system. That an actual reward, judge, market or
  training run meets these premises is a recognition no theorem here gives.

## 4. How to check

```
python3 -B -O -m unittest discover -s experiments/aesthetic-cognition-mirror-lab/t4_dynamic_six_word -v
python3 -B -O experiments/aesthetic-cognition-mirror-lab/t4_dynamic_six_word/run_lab.py
```

The first runs 21 tests, including one that re-runs the frozen lab and compares it with
`results.json`. The Lean build is Phase 2's; this track did not run `lean` or `lake`. Statically
checked here: the anti-drift gate helpers of `tools/research/tests/test_anti_drift_gates.py`
(underscore premises, empty non-entailment signatures, bare tuple conjunctions, declaration names,
limitation phrase) report nothing on the module, and its code carries none of the excluded tokens.
Every upstream lemma it calls was read in source for name, binders and statement.

## 5. Open

- A theorem for probe schedules: what an unannounced sampled probe keeps, and at what exposure,
  against an adversary who cannot condition on the schedule.
- Deriving the gate's lag from the pace law instead of assuming `hWindow`: a monitor over
  `N`-state courses whose refutation time is the `2N − 1` of `Becoming.Pace`.
- Repeated bursts with renewal, where the margin becomes a rate condition rather than a stock.
- A seat that can itself be captured: the reading as a selection with its own blind spot.
