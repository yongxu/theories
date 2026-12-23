# Weaving Field-Images and the Open Fixed Point: An Intersubjective Cognitive North Star Beyond Coercive Uniformity and Fragmented Relativism

**文、象、场与开放不动点：论作为主体间性共同认知基础的“北极星”与自由之“道”**

> [中文主稿](paper-zh.md) · **English Companion** · [Overview README](README.md) · [Machine Citations `citations.json`](citations.json) · [Citation Verifier `verify_citations.py`](verify_citations.py)  
> **Epistemic Floor ([`AGENTS.md`](../../../AGENTS.md) Rules 1 & 2, [`THEWAY.md`](../../../THEWAY.md)):** Every claim is strictly tagged as **`[Model-Proved · Rank-0 0-ax]`** (Lean 4 `Init`-only Rank-0 core, `set_option genInjectivity false`, `collectAxioms == []` across all `67` public / `82` total constants in `Dao.Core.Extensions.IntersubjectiveField` with zero exemptions), **`[Model-Proved · Rank-3 Mathlib]`** ([`Dao.Alignment.Quantitative.CoGovernance`](../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean) multi-polar bootstrap theorems), **`[Empirical]`** (pre-registered synthetic evolution `MAB1`, `CCD1` corpus audit, and open-weight LLM evaluations), **`[Open]`**, or **`[Stance]`** (`THEWAY.md`, zero Lean anchors). Both permanent firewalls hold strictly: **`验 ⊭`** and **`独 ⊭`**.

---

## Abstract

After establishing the multiscale dynamics of Chinese compounds ([`Dao.Core.Extensions.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean)) and the geometry of attention as orthogonal slice intersection and compression as compiled trajectory folding ([`Dao.Core.Extensions.AttentionAndCompression`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean)), a deeper foundational question arises: **if every focal "node" is constituted by contextual "lines" (slices and couplings), and diverse agents inhabit different perspectives, what can serve as the shared "fixed point" or "North Star" of an ever-changing intersubjective world?**

Anchored in the new zero-axiom Lean 4 module [`Dao.Core.Extensions.IntersubjectiveField`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean), we formalize this North Star and draw the clean boundary between provable meta-structure (`元`) and freely chosen Way (`道` / `THEWAY.md`):
1. **Relational Mutual Constitution (`[Model-Proved · Rank-0 0-ax]`):** Within contextual *Wen*, emergent focal nodes are uniquely determined by their incident slices (`nodeDeterminedByIncidentSlices`). When underlying transitions transport along fibers and safety is node-closed, every induced edge lifts cleanly from any representative, `Box dyn Safe` closes on emergent nodes, and `Box dyn Safe` agrees pointwise with `Box (inducedEdge F dims dyn) Safe` (`emergentGraphCoheresOfFiberRespecting`); conversely, any node merging states that split `Box dyn Safe` refutes every node-closed cert (`emergentNodeSplitRefutesClosedCert`, `mutualConstitutionWitness`).
2. **Field-Images Guide Viable Action Without Replacing the Field (`[Model-Proved · Rank-0 0-ax]`):** Whenever a closed-loop system admits an image-guided invariant basin `K ⊆ Viable` under `s ↦ A.step s (A.pol (A.img s))`, the field-image keeps action inside the viability kernel `Gfp` forever (`faithfulFieldImageGuidesViableAction`). Yet no lossy field-image ever equals the exhaustive field: whenever `A.img` merges a `Viable`-splitting pair, every `A.img`-closed certificate and image-only policy goes blind (`fieldImageNeverEqualsExhaustiveField`).
3. **The Intersubjective Trilemma (`[Model-Proved · Rank-0 0-ax]`):** Coercing every agent onto one narrow slice list `dimsA` blinds collective judgment to splits visible from `dB`, whereas restoring `dB :: dimsA` separates the blindspot (`coerciveUniformityBlindsDistinctSlice`); isolated silos each fail `SharedBase` (`isolatedSilosFailSharedBase`), and crossed demands cannot be flattened into a scalar total preorder (`crossContextScalarCollapseRefutesHarmony`). The joined list (`dimsA ++ dimsB`) refines both perspectives and separates the pairs that each list merges. That the shared base can be read from the joined list is a premise in general (`joinedListSeparatesBothMerges`) and is checked in a two-bit example (`singleAndJoinedListsWitness`).
4. **The Open Generative Fixed Point and Directional Meta-Calibration (`[Model-Proved · Rank-0 0-ax]`):** No static boolean map can name its own diagonal (`sealedMapRefutedByDiagonalOpenness`). The true North Star is the **open generative rhythm itself** across arbitrary finite chains `OpenExtensionChain` of dimension-opening steps (`openGenerativeRhythmInvariance`): every prior universal invariant and live context lifts conservatively, while `¬ SealingConstraint` holds invariantly. Across heterogeneous carriers and slice systems, a directional fiber-respecting bridge `h : S_A → S_B` pulls back `B`-closed invariants to `A` and diagnoses `B`-blindspots from `A`-splits (`sharedMetaGrammarCalibratesDistinctAgents`).
5. **Illumination Without Coercion (`[Model-Proved · Rank-0 0-ax]` + `[Stance]`):** Finite intersubjective consensus never certifies future safety (`Boundaries.soundPrefixMonitorPassesBad`), and descriptive meta-laws never entail or coerce how an agent ought to *be* (`ParamIndep.notEntails`). Illumination belongs to the meta-field (`元`); freely choosing to keep diverse futures open belongs to [`THEWAY.md`](../../../THEWAY.md) (`道`).

---

## 1. Introduction: When Nodes Are Woven From Lines, What Serves as the North Star?

Classical metaphysics and naive engineering oscillate between two brittle extremes: either assuming a pre-sliced inventory of absolute objects waiting to be memorized, or collapsing into fragmented relativism once every focal object is seen to depend on contextual cuts.

Following our first two papers, a clear third path emerges:
- In **context (*Wen*)**, there are no isolated pre-existing **nodes**; focal nodes are forged where **lines** (orthogonal observational slices and dynamical couplings) intersect, and stabilized nodes then anchor further lines.
- Together, nodes and lines weave a **field-image (`场的象`)**: not the infinite causal **field (`场`)** itself, yet a legible topology enabling bounded agents to see hidden drifts, margins, and turning points so they can act coherently.
- What endures as an invariant **fixed point / North Star**—serving as the shared cognitive foundation of an intersubjective world—is not a frozen list of contents, but **the open meta-grammar of understanding how understanding works**. Around this North Star, diverse lives, languages, institutions, and minds continuously evolve while remaining mutually intelligible.

```mermaid
flowchart TB
  WEN["1 · Weaving Wen (Dao.Core.Extensions.IntersubjectiveField · §2)<br/>Slices determine nodes (nodeDeterminedByIncidentSlices)<br/>→ Coherent emergent graph & splits (emergentGraphCoheresOfFiberRespecting)"] -->|"Nodes & lines weave a legible image"| XIANG["2 · Field-Image & Viable Action (§3)<br/>faithfulFieldImageGuidesViableAction (Gfp viability)<br/>fieldImageNeverEqualsExhaustiveField (map ≠ territory)"]
  XIANG -->|"Single images go blind; silos & forced uniformity fail"| HE["3 · Intersubjective Harmony (§4 & §5)<br/>joinedListSeparatesBothMerges (dimsA ++ dimsB)<br/>sharedMetaGrammarCalibratesDistinctAgents (directional pullback & diagnosis)"]
  HE -->|"Every static complete map breaks on P4 diagonal"| STAR["4 · Open Generative Fixed Point 'North Star' (Meta · §5)<br/>OpenExtensionChain & openGenerativeRhythmInvariance<br/>(Conservative preservation × ¬ SealingConstraint forever)"]
  STAR -.->|"Illuminates without coercing Being (验 ⊭ · 独 ⊭, §7)"| DAO["5 · Free Way 'Dao' (THEWAY.md · [Stance])<br/>Seeing the whole terrain, agents freely choose generative openness"]
```

---

## 2. Relational Mutual Constitution: Nodes From Lines, Lines Anchored by Nodes

Building on [`SliceFamily`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L87) and [`focusFiber`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L92), let `dyn : S → S → Prop` denote underlying causal transitions. The emergent edge relation between focal nodes is [`inducedEdge`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L91):

$$\mathrm{inducedEdge}_F(\mathrm{dims}, \mathrm{dyn}, s, t) \;\Longleftrightarrow\; \exists s', t' \in S,\; \mathrm{focusFiber}_F(\mathrm{dims}, s, s') \land \mathrm{focusFiber}_F(\mathrm{dims}, t, t') \land \mathrm{dyn}(s', t').$$

Three zero-axiom theorems establish mutual constitution `[Model-Proved · Rank-0 0-ax]`:
1. **Nodes determined by incident slices ([`nodeDeterminedByIncidentSlices`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L98)):** Two states generate the exact same focal node (`∀ u, focusFiber F dims s u ↔ focusFiber F dims t u`) **if and only if** they agree across every incident slice (`focusFiber F dims s t`). Nodes possess zero hidden essence independent of relational slices.
2. **Emergent graph coherence under fiber transport ([`emergentGraphCoheresOfFiberRespecting`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L117)):** Whenever `dyn` transports cleanly across `focusFiber` and `Safe` is node-closed, induced edges lift cleanly from every representative, `Box dyn Safe` remains `Closed` on emergent nodes, and `Box dyn Safe` agrees pointwise with `Box (inducedEdge F dims dyn) Safe`.
3. **Node splits refute node-closed safety certs ([`emergentNodeSplitRefutesClosedCert`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L146)):** Any node merging states that split `Box dyn Safe` refutes every node-closed certificate. [`mutualConstitutionWitness`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L183) demonstrates this constructively on `Bool × Bool` with a genuine non-identity flip transition `mutualDyn` (`(true, false) ↦ (false, true)`): collapsing `[.ax0]` merges `(true, true)` (which stays safe) with `(true, false)` (which transitions out), refuting `[.ax0]`-closed certs; adjoining `.ax1` (`[.ax0, .ax1]`) satisfies `emergentGraphCoheresOfFiberRespecting`, closing `Box` safety and matching `Box (inducedEdge ...)` everywhere.

---

## 3. Seeing the Field via Its Image: Viable Action Without Confusing Map for Territory

To capture action guided by a field-image, [`FieldImageAction`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L321) couples underlying dynamics `step : S → Act → S`, image projection `img : S → Img`, and image-factored policy `pol : Img → Act`, generating trajectories [`guidedIter`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L327).

Two complementary theorems govern image-guided action `[Model-Proved · Rank-0 0-ax]`:
1. **Image-guided closed basins sustain indefinite viability ([`faithfulFieldImageGuidesViableAction`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L337)):** Agents need not read the infinite underlying field directly. Any basin `K ⊆ Viable` closed under `s ↦ A.step s (A.pol (A.img s))` places every state in `K` inside the greatest viability fixed point `Gfp` and guarantees `Viable (guidedIter A t s)` for all $t \ge 0$.
2. **A field-image never equals the exhaustive field ([`fieldImageNeverEqualsExhaustiveField`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L360)):** Whenever `A.img` merges two states `(s₁, s₂)` splitting `Viable`, every `A.img`-closed certificate fails soundness/completeness, and every image-only policy emits the identical action (`A.pol (A.img s₁) = A.pol (A.img s₂)`).

---

## 4. The Intersubjective Trilemma: Coercive Uniformity vs. Silos vs. Joint Mirroring

When multiple agents share a substrate `SharedBase : S → Prop` while viewing it through distinct slice lists `dimsA` and `dimsB`, three regimes emerge `[Model-Proved · Rank-0 0-ax]`:

| Regime | Formal Structure | Theorem Anchor | Outcome |
| :--- | :--- | :--- | :--- |
| **1. Coercive Uniformity (`齐同`)** | Force all agents onto `dimsA` alone (or flatten crossed demands into a scalar preorder `le`) | [`coerciveUniformityBlindsDistinctSlice`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L378)<br>[`crossContextScalarCollapseRefutesHarmony`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L479) | Erases splits visible from `dB` (whereas restoring `dB :: dimsA` immediately refines `focusFiber F dimsA` and separates the blindspot) |
| **2. Isolated Silos (`乱`)** | Agent $A$ sees `dimsA` only; Agent $B$ sees `dimsB` only | [`isolatedSilosFailSharedBase`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L395) | Neither agent alone admits an exact `SharedBase` certificate |
| **3. Joint Mirroring (`和`)** | Compose `dimsA ++ dimsB` without erasing either perspective | [`joinedListSeparatesBothMerges`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L418)<br>[`singleAndJoinedListsWitness`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L448) | Strictly refines both perspectives, separates the pair each list merges; the exact `Closed` certificate for `SharedBase` is a premise in general and is checked in the two-bit example |

**What a common record must preserve depends on what the next reader can do.** Consider a population of defectors (D) and cooperators who punish (P), with a penalty above the cost of cooperation. Record the share of P before learning the enforcement cost. If the reader can choose only D or P, retaining the best individual payoff at every positive cost [requires distinguishing every distinct share](../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean#L786) in a finite list. Keep the population fixed and allow cooperation without punishment (C). [Always choosing C now suffices](../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean#L816) `[Model-Proved · Mathlib 3-ax]`. A reader checking the payoff difference between P and D still needs the original distinction. If the reader can only keep their role or adopt a sampled partner’s, [the available pair](../../../history/explorations/direction-review-20261216/WHAT-MUST-SURVIVE-2026-12-12.zh.md#encounter-choice) changes the reporting requirement again.

[Pre-registered simulation MAB1](../../../empirical/synthetic/multipolar-airgap-bootstrap/PROTOCOL.md#L15) specifies how choices arise. The well-mixed arm starts with 30 C players. Individuals [sample whom to imitate and occasionally mutate](../../../empirical/synthetic/multipolar-airgap-bootstrap/run_bootstrap_phase_lab.py#L152). Across [80 paired held-out seeds](../../../empirical/synthetic/multipolar-airgap-bootstrap/RESULTS.md#L12), $C/(C+P)$ exceeded its initial value at least once in the first 25 rounds of every well-mixed run. Mean final guardian shares were 0.0031 under well-mixed punishment and 0.9944 under assortative isolation. A final share of at least 70% with a positive reserve occurred in 0/80 and 80/80 runs respectively, and in 0/80 runs in each of the verification-lag and winner-take-all arms `[Empirical · synthetic]`. Several institutional features varied together, so these comparisons cannot isolate the effect of granting one more option.

---

## 5. The North Star: An Open Generative Fixed Point and Meta-Calibration

What, then, remains truly invariant across all historical and contextual change `[Model-Proved · Rank-0 0-ax]`?
1. **Static content maps fail by diagonal openness ([`sealedMapRefutedByDiagonalOpenness`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L493)):** Instantiating [`gapUnsaid`](../../../formal/Dao/Core/Kernel/Openness.lean#L65), no fixed map `vocab : S → S → Bool` can capture its own diagonal complement `!(vocab s s)`.
2. **The true fixed point is invariant generative rhythm ([`OpenExtensionChain`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L498) & [`openGenerativeRhythmInvariance`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L518)):** Across **any** finite chain `ch : OpenExtensionChain O₀ Oₙ` of given dimension-opening steps, two meta-invariants hold between `O₀` and `Oₙ` (and thus at every prefix horizon along the chain):
   - **Conservative Preservation:** All universal structural invariants `P` and live contexts `O₀.live c` lift bi-directionally and losslessly from `O₀` to `Oₙ`;
   - **Invariant Non-Sealing (`¬ SealingConstraint`):** Every extended stage remains open to further dimension genesis.
3. **"Understanding how to understand" via directional meta-bridges ([`sharedMetaGrammarCalibratesDistinctAgents`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L541)):** Even when agents $A$ and $B$ live on completely different state carriers `S_A, S_B` and slice spaces `I_A, I_B`, any directional fiber-respecting bridge `h : S_A → S_B` pulls every `B`-closed invariant `SafeB` back to an `A`-closed invariant `fun x => SafeB (h x)` AND turns any `A`-side blindspot witness `(x, y)` into a formal proof diagnosing a blindspot `(h x, h y)` on `B` (mutual calibration follows whenever both agents establish such directional bridges toward each other).

---

## 6. Completing the Three-Paper Trilogy

| Layer | Rank-0 Core (`0`-ax `Init`-only) | Companion Paper & Audit | Role in the Full Picture |
| :--- | :--- | :--- | :--- |
| **1. Linguistic & Compound Slices** | [`Dao.Core.Extensions.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) | [Chinese Compound Dynamics](../multiscale-dynamics-of-wen-and-chinese-compounds/paper-en.md)<br>[`CCD1` Results](../../../empirical/linguistic/chinese-compound-dynamics/RESULTS.md) (`210` entries, `5/6 PASS`, `H6 DEFEATED`) | Shows why portable concepts require `n=2` orthogonal/polar/mirror coupling and exposes 5 gaps in naive narrowing |
| **2. Attention & Compression** | [`Dao.Core.Extensions.AttentionAndCompression`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean) (`148` public / `208` total constants, `0` axioms) | [Nature of Attention & Compression](../nature-of-attention-and-compression/paper-en.md) | Formalizes focal emergence at slice intersection, compiled operator leverage, automated inattention, and `Habit → Unpack → 开维` |
| **3. Field-Image & North Star** | [`Dao.Core.Extensions.IntersubjectiveField`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean) (`67` public / `82` total constants, `0` axioms) | **This Paper** | Unifies relational mutual constitution, field-image action, intersubjective harmony (`和`), open fixed point (`元`), and free Way (`道`) |

---

## 7. Meta Illuminates; Life Walks the Way (`元` vs. `道`)

Two permanent Rank-0 firewalls guard this North Star against hardening into coercive dogma `[Model-Proved · Rank-0 0-ax]`:
1. **Finite Field Consensus Never Certifies Eternity (`验 ⊭`, [`Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L68)):** Agreement over any finite horizon $T$ never certifies immunity against a tear at $T + 1$ (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
2. **Field-Images Illuminate Being Without Coercing Being (`独 ⊭`, [`Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L164)):** Any stance-invariant descriptive meta-law illuminates which trajectories drain shared bases and which remain open—yet never logically entails or coerces a normative way-of-being (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`). Choosing to align one's *being* with generative pluralism and open futures belongs strictly to [`THEWAY.md`](../../../THEWAY.md) (`[Stance]`).

Thus "North Star" and "Dao" meet cleanly in living practice without collapsing into each other: as the **invariant open meta-rhythm** illuminating how worlds cohere, fracture, and renew, it is the provable **North Star (`元`)**; as the **free living commitment** to follow generative harmony after seeing the whole terrain, it is the lived **Way (`道`)**.

---

## 8. Open Frontiers and Conclusion

Open frontiers `[Open]` remain: translating synthetic multi-polar bootstrap rules (`MAB1`) into real heterogeneous institutions and multi-agent deployments, and validating whether external human users in everyday dialogue and long-horizon co-learning (Human Validation Workbench [`HVW1`](../../../empirical/human/human-validation-workbench/README.md), including the 60-second comprehension threshold) can intuitively grasp and inhabit this open North Star via [`wen/`](../../../wen/web/README.md) and [`mirror/`](../../../mirror/README.md).

Nodes are born from lines; lines rest on nodes to weave legible field-images; diverse eyes mirror one another around an open generative fixed point; and under that unblinking yet non-coercive North Star, every living mind remains free to choose how to be.
