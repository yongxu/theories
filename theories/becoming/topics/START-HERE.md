# Seeing the Way — Start Here

[Home](../../../README.md) · [中文](START-HERE.zh.md) · [One Page](../ONE-PAGE.md) · [Formal Kernel](../KERNEL.md) · [Tests](../../../TESTS.md) · [1-Hour Audit](HUMAN-AUDIT-GUIDE.md)

*4–5 minutes to read. Forwardable before a meeting.*

> **What keeps this going? Which changes can reach the decision? When can they still change what happens?**

## 1. Two lakes, one report

Two fishing lakes both use a 50-ton quota. Both boats report identical catches, and each lake holds 60 tons of fish. Yet Lake A's mussel bed survives at 60 tons while Lake B's needs 70 and dies.

Nothing in the log tells the crews which lake they are on before next month's vote. **Seeing the Way (`见道`)** maps the invariants behind this pattern—persistence, blindness, lock-in, and turning in time—using machine-checked **Lean 4** proofs (`0` axioms in the core) paired with tests allowed to fail.

## 2. Three proved mechanisms (and where each stops)

1. **Optimization drains conditions uncoupled from the goal.** Under trade-off (`room`), every optimum rising with coupled inputs leaves every uncoupled condition at its eligible floor ([record](../results/records/what-an-optimum-does-beyond-what-couples-in.md)). *Stops:* trade-off is a premise, not a value verdict.
2. **A loop reset only from the favoured share can stay invariant.** Under three noiseless conditions, a self-resetting selection loop enters a closed invariant and stays fixed even as uncoupled losses grow ([record](../results/records/closed-capture.md)). *Stops:* noise or open feedback can break the invariant; real systems must be tested.
3. **Late warnings fail once the reserve clock runs out.** Acting on `a`-step-old noiseless readings against speed `d`/step has exact worst-case error `d·a` ([record](../results/records/the-cost-of-acting-on-old-readings.md)). On a `6`-unit reserve witness (`sharedFacadePlant`, drain `2`/step, floor `1`), a reserve monitor switches at step `1` and stays safe forever; every sound facade-only monitor stays blind through step `3` and hits `0` ([`SeamLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L830-L888)). *Stops:* survival needs post-switch headroom and a safe fallback.

## 3. What happened in the tests

- **AI fishers (`IN1`, mixed):** Untold, prompted models kept the bed `0/10` times; told, allowed to talk, and given a bundled scope-and-choice rule, `gpt-5.4-mini` reached `8/10` vs. `3/10` with the community goal alone (`gpt-4.1-mini` `1/10`; round 1 failed `5/7`, [record](../../../experiments/direction-installation/README.md)).
- **Refutation (`UE31b`):** Flour-beetle life stages beat our three-number summary (`0.83` vs. `0.004` variance removed), forcing us to narrow thesis T2 ([record](../../../experiments/state-named-in-advance/README.md)).
- **PyTorch closed-loop trial (`WE1-PNG`, small policy/reward nets, not a deployed LLM):** Across `180` held-out runs, a dual-port re-anchoring guard prevented collapse (`0/30` collapses, `0/30` false alarms on benign runs) vs. `30/30` collapses for proxy/self-replay—while `10`-step lag and `96%` probe aliasing broke it (`30/30` collapses each; [RESULTS.md](../../../experiments/prospective-daoli-neural-guard/RESULTS.md)).
- **Open-weight LLM GPU battery (`EX2–EX6`, `15 PASS / 3 DEFEATED`):** `AirGapCut` + Ville preserved `1.0` utility against self-rewarding LoRA capture (`EX2`) and multi-turn attacks (`EX6`), while `EX3`/`EX5` exposed the **non-linear semantic wall** where linear subspace ablation failed ([SUMMARY](../../../drafts/2026-12-06-real-llm-gpu-battery/ARCHIVE-SUMMARY.md)).
- **Try one 10-second command** (Python 3 stdlib only):
  ```sh
  python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed
  ```

## 4. Two proved boundaries (`⊭`) and 生生

- **Finite logs never certify eternal safety (Rule 2):** An observed violation refutes a premise; passing prefixes leave later steps undecided.
- **Dynamics never entail an ought (`not_entails`):** If a dynamics-only law holds on the same dynamics under two evaluations that disagree on a target, the law cannot force that target ([07 §1](../chapters/07-SIGNIFICANCE.md#r-what-the-dynamics-leave-open)). Counting one-way losses and keeping diverse futures open (**生生**) stands openly beside dynamics ([`THEWAY.md`](../../../THEWAY.md), 2026-12-06 distillation of the original 2026-11-27 opening exchange archived at [`THEWAY-2026-11-27.md`](../../../_process/history/theway/THEWAY-2026-11-27.md)).

## 5. Next

[Warp & Weft Living Lenses (4 Pillars + Toolkits)](../LIVING-LENSES.md) · [Formal Kernel (~15–20 min)](../KERNEL.md) · [Kernel Index](../results/KERNEL-INDEX.md) · [Alignment Guard](../ALIGNMENT-FOUNDATION.md) · [Strategic Struggle & Game Dynamics](STRATEGIC-STRUGGLE-AND-GAME-DYNAMICS.md) · [3-Layer Bipolar × Plural-Harmonic Nexus](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.md) · [1-Hour Audit](HUMAN-AUDIT-GUIDE.md) · [All Tests](../../../TESTS.md) · [Contribute](../../../_process/RESULT-WORKFLOW.md#bringing-a-first-contribution) ([Commons](../../../COMMONS.md)).
