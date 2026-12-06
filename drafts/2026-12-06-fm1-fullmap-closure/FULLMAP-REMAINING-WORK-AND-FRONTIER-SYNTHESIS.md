# Full-Map Closure Audit & Remaining Work Synthesis (`Row FM1`, `6 December 2026`, `EXACT_LEAN=0`)

> **Verification Grounding:** Synthesized directly from `_process/board/rows/*.md`, `_process/board/queue/`, `theories/becoming/results/wisdom/pages/frontier.md`, `theories/becoming/results/records/`, `experiments/*/RESULTS.md`, and `drafts/2026-12-06-frontier-convergence/RULE4-RULE9-SUBTRACTION-ROADMAP.md` inside worktree `fm1-fullmap-wisdom-and-records`. Strictly `EXACT_LEAN=0`, strictly local per `AGENTS.md` Rule 7.

---

## 1. What Row `FM1` Just Closed (Zero Conflict with `UFOLD2` / `PRC10` / `SS1`)

### A. `公 ⇄` Full-Store `divergence_kind` Separation (`frontier.md`: `66.1% unclassified -> 0.2%`)

Before `FM1`, `SS1` Stage 1 classified `204` unique `(saying, wisdom)` pairs (`205` link occurrences in `frontier.md`), leaving `399` link occurrences (`394` unique pairs; `5` multi-case pairs) unclassified (`66.1%`). `FM1` ran parallel blind classification + 237-item high-effort adversarial spot-audit (`217` agreed / `20` refined) into `theories/becoming/results/wisdom/divergence_kinds/fm1-divergence-split.jsonl` (`393` unique pairs: `187 normative`, `158 unproved-dynamics`, `48 mixed`, plus `1` unreached copyrighted text `s-abrahamic-hallaq` kept honestly `unclassified`), and ingested `r-fm1-aesthetic-mirror/` (`7` new `divergence` links, `2` `scope`):

| `divergence_kind` | Meaning (`2D Skeleton`) | Before `FM1` (`frontier.md`) | After `FM1` (`frontier.md`) |
|---|---|---:|---:|
| `normative` | Firewall 2 (`独 ⊭`): value, duty, soteriology, ethical aim | `180` (`29.8%`) | **`373` (`61.0%`)** |
| `unproved-dynamics` | Open Dynamical Frontier (`理 ⊢`): causal/structural/institutional claim not yet proved | `19` (`3.1%`) | **`183` (`30.0%`)** |
| `mixed` | Both normative orientation and an unproved dynamical claim | `6` (`1.0%`) | **`54` (`8.8%`)** |
| `unclassified` | Honestly preserved `unmapped_yet` (copyright text unreached: `s-abrahamic-hallaq`) | `399` (`66.1%`) | **`1` (`0.2%`)** |
| **Total `divergence` link occurrences** | — | **`604`** | **`611`** |

*(Sidecar unique `(saying, wisdom)` totals: `ss1-divergence-split.jsonl` = `204`, `fm1-divergence-split.jsonl` = `393`, combined sidecars = `597` unique pairs + `7` inline links in `r-fm1-aesthetic-mirror`, zero key overlap.)*

### B. `r-fm1-aesthetic-mirror` Pass & Opus Blind Second Read

Ingested staged `HA3` wisdom pass `theories/becoming/results/wisdom/passes/r-fm1-aesthetic-mirror/` targeting `w-aesthetic-mirror-and-learning` (previously an empty `0`-saying node; now **`9` independent lines across `3` languages and `7` systems**, `2 scope` + `7 divergence`):
- `2` verbatim `stored` primary texts verified against git-tracked `sources/` (`s-fm1-zhuangzi-chengxin-and-arbitration` in `DS05.txt:28`; `s-fm1-buddhist-two-extremes-middle-way` in `sn56.11_root-pli-ms.json` §2.3),
- `2` honestly flagged `recalled` (`source_basis: "ai-knowledge"`, `quote_present: false`: Cook Ding clearance, wabi-sabi craft),
- `5` existing store sayings cited cleanly by ID (Aristotle Mean & Cleverness, Ashby Requisite Variety, Goodhart Regularity & Taxonomy).
- Blind cross-model reviews in `checks/r-fm1-second-read-2026-12-06.{jsonl,read.json}`: Round 1 (`4/9` Sonnet) caught missing English renderings and overly broad divergence tags on Ashby/Goodhart taxonomy/Cook Ding; after adopting those revisions and tightening wabi-sabi `sense`, Round 2 (`8/9 = 88.9%` Opus blind) passed `>= 85%`, and Round 2's `divergence/unproved-dynamics` verdict on `s-cx-pal-goodhart-taxonomy` was adopted so all `9/9` links stand verified.

### C. `#121`/`#122` Result Record Parity & `HA3` `TESTS_ENTRY.json`

Closed the ledger gap for the two newest landed `#121` and `#122` periphery modules in `theories/becoming/results/records/`:
- `alignment-frontiers-eval-aware-krylov-and-airgap.json` (`#121 AlignmentFrontiers`: `76` declaration citations checked 100% against `alignment-frontiers-verification.json`, `0` lint warnings)
- `aesthetic-mirror-deepening-generalized-comma-and-lag.json` (`#122 AestheticMirrorDeepening`: `58` declaration citations checked 100% against `aesthetic-mirror-deepening-verification.json`, `0` lint warnings)
- `experiments/aesthetic-mirror-deepening-lab/TESTS_ENTRY.json`: exact SHA-256 & `7/9` held-out accounting (`59/80 = 0.7375` miss vs `0.75` + `WALL-HA3-1`/`WALL-HA3-2`), leaving shared `tests.json` untouched for `HC1`.

---

## 2. What the `237` Open Dynamical Links (`unproved-dynamics` + `mixed`) Reveal About `理 ⊢`

Separating Firewall 2 (`normative` `373`) from genuine open dynamics (`183 unproved-dynamics + 54 mixed = 237` links across `35` languages) pinpoints the major families of structural/causal mechanisms named across human traditions and sciences that our Lean kernel has not yet formalized:

1. **Multi-Generational Institutional & Luxury Decay (`w-reversal`, `20` open links):** Ibn Khaldun's three-generation `*aṣabiyyah*` erosion & royal market capture (`s-abrahamic-khaldun-dynasty`, `s-abrahamic-khaldun-commerce`), Plato/Aristotle regime oscillation, Polybius constitutional causality (`s-greek-polybius-program`), and strategic behavioral shifts under proxy control (Goodhart `s-cx-econ-goodhart-regularity`, `s-cx-pal-goodhart-taxonomy`).
2. **Exit, Multi-Signature Governance & Conflict Escalation (`w-passing-on`, `15`; `w-repair`, `10`; `w-judging-together`, `12`):** Albert Hirschman-style `Exit` as a causal feedback mechanism vs internal voice (`s-cybernetics-sty-fork-without-amnesia`), deliberative consensus formation without voting (`s-african-wiredu-asante-consensus`), multi-signature / constitutional self-amendment bottlenecks (`s-cybernetics-sty-rules-governing-themselves`), and partisan relabeling under war/scarcity (`s-greek-thucydides-faction`, Thucydides' trap causal fear).
3. **Asymmetric Ecological Carrying Capacity & Intergenerational Rate Races (`w-ruin-and-time`, `12`; `more-needs-renewers`):** Hong Liangji's demographic-vs-cultivable-land rate divergence (`s-chinese-hong-mouths-and-fields`), causal ecological reciprocity and delayed debt repayment, and closed-loop recursive automation instability (`s-economics-wamo-self-reproducing-automation`).
4. **Epistemic Regress, Memory Decay & Cognitive Habit Lock-in (`w-measure`, `12`; `w-aesthetic-mirror-and-learning`):** Zhuangzi's external-arbiter regress (`s-fm1-zhuangzi-chengxin-and-arbitration`), Gita/Shankara cognitive descent chains from distraction -> memory loss -> discernment failure, Nyāya reliable-speaker testimony (`āptavākya`), Aristotle's character habituation rate (`s-greek-aristotle-habituation`), and dream-policy / rewriting memory erasure (`s-ai-alignment-ctxrt-erosion-and-cue-loss`).
5. **Action-Consequence Lag & Non-Local Return Pathways (`where-a-formations-acts-return`, `13`):** Delayed causal retribution across intervening generations/stores vs closed local transition invariants (`s-buddhist-result-without-store`, Karma-store continuity without external arbiter).

---

## 3. Complete Inventory of What Still Needs Doing to Finish the Full Map

### Bucket A — Already Claimed / In Parallel Execution
| Work Track | Owner / Status | What It Closes |
|---|---|---|
| `UFOLD1` + `UFOLD2` Wave A & Wave B | Claimed (`cbc194e6` Slot 7; `ff32c638` Slot 8) | Rule-9 Tier-1 `7`-caller rewire (`ObservationalFidelity`, `FiniteProbKrylov`), Tier-2 `78` duplicate decl folding (`DualGluing`/`ObservationalChannels`/`ComplexityBarriers`/`CognitiveAttractors`...), atomic M5 retirement of `19` compat shells, and `CCE1`/`KRW4`. |
| `PRC10` Wen-Core Unification | Claimed (`9eea79dd`, branch `antigravity/prc10-wen-core-unification-20261206`) | `daoli/`, `daoli-wasm/`, `spec/`, `tools/daoli*`, `tools/lean_to_dcert/` soundness seal & Wave 1–4 convergence. |
| Serialized `-j 1` Phase 2 Lean Queue | `CC2` queue (`CS3` Slot 3, `BGK2` Slot 4, `UFOLD1` Slot 7, `UFOLD2` Slot 8, `SS1` `LivingCoexistence`, `CFP7`, `HA4` `AestheticMirrorHA4`) | Compiles and kernel-checks all Phase 1 (`EXACT_LEAN=0`) formal extensions under single-slot `-j 1` budget and lands them via `HC1`. |

### Bucket B — Genuine Remaining Full-Map Gaps (Unclaimed or Next Disjoint Closure Targets)
1. **`Becoming.DeadlineCore` -> Periphery Integration (`理 ⊢` Rule 4 Folding):** Currently `DeadlineCore` has `0` periphery imports (`RULE4-RULE9-SUBTRACTION-ROADMAP.md` §1); folding turning-in-time / pace / asymmetric-lag periphery theorems onto `Becoming.DeadlineCore` closes a missing vertical spine.
2. **Legacy Periphery Records & `TESTS.md` Ledger Parity (`公 ⇄` / `验 ⊭`):** Even after `#121` and `#122`, `35` older landed periphery modules (e.g. `CausalFlowPhysics`, `CausalSpaceProjection`, `InevitableLaws`, `MultiObserverNoGo`, `QuantumUniqueness`, `UmegakiDPI`, `CognitiveAttractors`, `SocietalAllostasis`, `RealDynamics`, etc.) still have `0` dedicated schema-2 JSON records in `theories/becoming/results/records/`, and ~`40` completed experimental `RESULTS.md` folders lack `TESTS_ENTRY.json` / `tests.json` registration (strictly coordinate any batch `tests.json` write through `HC1`).
3. **Partial Law Maps & `SS1` Unstored Public-Domain Rechecks (`公 ⇄`):** Two law maps in `theories/becoming/results/wisdom/maps/` remain explicitly partial (`recurrence-without-premise.json`, `where-a-run-of-a-regime-comes-to-rest.json`), and `SS1`/`WS` Stage 6 retains `27` unstored non-withheld `r-wt-*` sayings / `9–11` `recheck` entries + clean DjVu replacements for `Lucretius` and `Thucydides`.
4. **Open Dynamical Frontiers (`理 ⊢` From §2 Above):** Formalizing the highest-leverage `unproved-dynamics` mechanisms exposed by `FM1` (especially Hirschman exit-vs-voice feedback, multi-generational institutional/reserve erosion, and adaptive Goodhart strategic response).

### Bucket C — External Gates Outside Autonomous Code Edits
- **Real GPU / Full-Scale LLM Compute Trials (`用 ▷`):** Live frontier model evaluations for `AF1` Stage 1, `TC1` Stage 1 grokking sweeps, and `HA2`/`HA3`/`HA4` transformer runs remain deferred pending dedicated compute authorization (Rule 7).
- **Real External Human Read-Aloud & Cold Read (`初读`):** Both `drafts/2026-12-06-ha4-human-readaloud/SEEING-THE-WAY-READ-ALOUD.zh.md` (staged on the `HA4` worktree) and `HUMAN-COLD-READ-GUIDE.md` are frozen at `deferred_until_full_map_complete` / `awaiting_human_run` until the full map closes and Ren authorizes external release.
