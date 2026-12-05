# HA2-T1: the mirror side of harmony — satiation, dissonance, rupture, wabi-sabi

*Row HA2, track T1, 6 December 2026. Phase 1 (`EXACT_LEAN=0`): the Lean below is written and
statically gated but not yet compiled; phase 2 compiles all tracks together. Every sentence
about a theorem states what it proves once compiled; until then it is a proof text awaiting its check.*

## The question

`HA1` seated the positive words — `真·谐·和·好·美·善` — and showed `谐 ≠ 和`, the `乱 / 和 / 同`
three-way split, and negative space as slack. Its mirror question: why do the *negative* aesthetic
responses exist in systems that must persist? Why boredom and disgust (`腻 / 厌`), why controlled
dissonance (`不协和`), why rupture and tragedy, why the asymmetric imperfection of `wabi-sabi`
(`侘寂`)? And where does a rupture stop being generative and become trauma?

## The finding: one quantity, headroom above a floor

All four results turn on the same quantity, `res - floor`: the reserve a living process holds
above the level below which it cannot go on. Each negative response is constructive **within**
headroom and destructive **beyond** it, and the line is exact.

Module: `experiments/integrated-correction/general-framework/generative-basis/lean/aesthetic-cognition-mirror/AestheticCognitionMirror/NegativeAestheticsAndRupture.lean`
(`namespace AestheticCognitionMirror`; imports `Becoming.Viability`, `HarmonyAesthetics.HarmonyCore`,
`HarmonyAesthetics.DiagonalStyleAndSublime`; `Init`-only, no Mathlib, written for an empty axiom report).

1. **`satiation_repulsion_escapes_tong_vs_luan` — the satiation sandwich.** An agent repeats a
   motif unless a satiation push `rep` moves it on. With `rep = 0` it stays viable, its satiation
   counter grows as `sat + t`, its diversity stays `≤ 1`, and its motif stream is exactly `HA1`'s
   `IsExhaustedTong` for the frozen predictor — `同`. Any push `0 < rep ≤ res - floor` keeps it
   viable at every step, gives diversity `≥ 2` after every step, and breaks that exhaustion — `和`.
   Any push `rep > res - floor` puts the reserve below the floor after every step from the first —
   `乱`. Boredom is what stops `和` from aging into `同`; its strength must fit the headroom.
2. **`monotone_consonance_trapped_vs_dissonant_excursion` — dissonance as passage.** On a five-site
   landscape (shallow peak 2, barrier 0, two-site plateau 3): every trajectory that never lowers
   consonance from the shallow basin stays there (the basin is its own `Viability.Kernel`); from the
   shallow peak nothing else is reachable at all; the plateau, under the same rule, keeps both sites
   reachable from everywhere reachable (`OpenFuture`). An excursion that pays its consonance drop
   from reserve crosses into the plateau exactly when `floor + barrierDepth ≤ res`, landing with
   `res - barrierDepth ≥ floor`; when the barrier does not fit the headroom, no guarded excursion
   leaves the shallow basin. No consonance-only rule finds the higher harmony; a funded dissonance does.
3. **`excursion_exceeding_headroom_causes_irreversible_trauma` — the trauma line.** For any shock
   sequence, a single shock `s` keeps the reserve at or above the floor iff `floor + s ≤ res₀`;
   shocks that always fit leave the reserve at `res₀` forever (rupture absorbed); a first shock
   above headroom leaves the reserve below the floor at every later step, whatever follows.
   Irreversibility below the floor is the model's premise; the theorem is that one over-headroom
   shock is then never undone, and that the line between the two is exactly the headroom.
4. **`wabi_sabi_asymmetry_preserves_slack_and_open_future` — imperfection as slack.** On `HA1`'s
   `NegativeSpaceFrame`: imperfect craft with positive slack, open port and viable reserve absorbs
   every perturbation plus co-creation up to its slack (by `HA1`'s
   `negative_space_slack_and_co_creation_port`), keeps room for a co-creative input, and draws no
   reserve under any perturbation within its slack; flawless zero-slack perfection admits no
   co-creation, turns every perturbation `δ` into a reserve draw `res - δ`, and breaches under any
   draw above headroom; chaotic breakdown is non-viable and stays below the floor. The three classes
   are disjoint.

Joins: §1 uses `HA1`'s `IsExhaustedTong` / `noveltyResidual` directly; §2 states the trap as
`Becoming.Viability.Kernel` and the plateau as `ConstructiveSynthesis.ReflectiveCapture.OpenFuture`;
§4 is a case of `HA1`'s negative-space theorem. §1(c), §2(5), §3 and §4's breach all close through
one helper (`res < floor + rep → res - rep < floor`), so the trauma line is said once.

## What is not proved (failure walls)

- That any actual boredom, disgust, grief, artwork or AI system meets these premises (Rule 2, `验 ⊭`).
- That real recovery is all-or-nothing at the headroom line; the models assume full recovery within
  headroom and none below the floor.
- That asymmetry *causes* slack: `symDefect` is carried beside slack, and the dynamics read only
  slack and reserve. "Imperfection is where living craft keeps its slack" is the reading offered.
- §2 is one finite witness landscape, not a classification of landscapes.
- Nothing normative: none of this entails that rupture or dissonance *ought* to be sought (`独 ⊭`).

## Stress lab (`用 ▷`)

`experiments/aesthetic-cognition-mirror-lab/t1_negative_aesthetics/` — frozen spec `1.0.0`
(`FREEZE-SPEC.json`, hashes of `PROTOCOL.md`, `sim.py`, `run_lab.py`, `test_lab.py`), thresholds set
from a disjoint calibration block `99001..99200`, held-out seeds `75101..75180` (`N = 80` per arm),
unit seeds `98101..98104`.

| | Held-out result |
|---|---|
| H1 sandwich | PASS — Tong 1.000 at zero push; He 1.000 and breach 0.000 with bounded push; persistent breach 1.000 over headroom (p = 1.1e-47) |
| H2 excursion | PASS — monotone crossing 0.000; funded crossing 0.850 with floor always kept; unfunded crossing 0.000 (p = 3.9e-33) |
| H3 trauma line | PASS — sub-headroom intact 1.000; over-headroom persistent breach 1.000 |
| H4 wabi-sabi | PASS — survival 1.000 vs. dead perfection 0.000 and chaos 0.000; co-creation 0.909 vs. 0.000 |
| **WALL-T1** | **WALL CONFIRMED** — an excursion planned inside headroom, hit by external shocks after commitment: breach 0.000 at σ = 0.3, **0.588 at σ = 3.0** (p = 3.9e-19) |

WALL-T1 is the honest edge of §3: the Lean guarantee bounds the *realized* draw. A plan's margin is
not a guarantee when the world adds variance after commitment. Generative rupture needs headroom
sized to the shock variance, not to the plan. The funded-crossing rate below 1 comes from the
designed 10% random dither wasting budget, not from a counterexample to §2 (whose crossing is for
the direct path).

`python3 -B -O -m unittest discover -s experiments/aesthetic-cognition-mirror-lab/t1_negative_aesthetics -v` → 16 tests, OK.

## Checks run and not run

Run: static gates on the Lean (no `sorry`/`admit`/`axiom`/`unsafe`/`opaque`/`partial`/`native_decide`/
`omega`/`simp`/`decide`/`funext`/`Int`/Mathlib/Classical; no `firewall` in identifiers; no `_x`
binders; no public theorem whose proof is a bare tuple; Limitations paragraph 1041 characters);
one independent read of the Lean for elaboration risks (no expected failures and no axiom
sources found; its two low-risk spots — an inferred `_` in an `if_pos`, and the deepest literal
unfolding in the excursion trace — were hardened with explicit terms); the lab's unit tests and held-out run.
Not run, by instruction: `lean` / `lake` (phase 2 compiles all tracks). The axiom report is
therefore expected, not observed.
