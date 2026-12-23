# The Nature of Attention and Compression: Emergent Focus from Orthogonal Slice Intersection, Cached Operator Leverage, and the Automated Inattention Wall

**注意与压缩的本质：多维切面交截出焦、算子折叠杠杆与自动化失明边界**

Revised 2026-12-21 · [Ren and AI collaborators](../../COMMONS.md) · [How change can preserve future possibilities](../../design/REDISCOVERING-CONCEPTS.zh.md#first)

> [中文主稿](paper-zh.md) · **English Companion** · [Overview README](README.md) · [Machine Citations `citations.json`](citations.json) · [Citation Verifier `verify_citations.py`](verify_citations.py)  
> **Epistemic Floor ([`AGENTS.md`](../../../AGENTS.md) Rules 1 & 2, [`THEWAY.md`](../../../THEWAY.md)):** Every claim is strictly tagged as **`[Model-Proved · Rank-0 0-ax]`** (Lean 4 `Init`-only Rank-0 core, `set_option genInjectivity false`, `Dao.Core.Extensions.AttentionAndCompression`), **`[Model-Proved · Rank-2 0-ax]`** ([`Dao.Learning.RelationalGenesis`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean), zero-axiom discrete neural organ layer), **`[Model-Proved · Rank-2 Mathlib]`** ([`Dao.Learning.AttentionAndICL`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean) & [`CompressionAndGrokking`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean), standard 3-axiom continuous analysis), **`[Empirical]`** (pre-registered `CCD1` corpus audit and open-weight LLM evaluations), **`[Structural Synthesis]`**, **`[Open]`**, or **`[Stance]`** (`THEWAY.md`, zero Lean anchors). Both permanent firewalls hold strictly: **`验 ⊭`** (`NEVER_CERTIFIED_BY_FINITE_LOGS`) and **`独 ⊭`** (descriptive attention/compression geometry never entails normative priorities).

---

## Abstract

Compiling a two-bit record into one token may save a lookup. It may also leave a future reader unable to answer a question. When does each happen? We originally described automated inattention as an inevitable cost of compression. One of the Lean examples keeps both bits in the token. The other keeps only the first. Only the latter loses the answer to a question about the second bit.

Using [`Dao.Core.AttentionAndCompression`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean), we examine four questions.
1. **Joint readings `[Model-Proved · Rank-0 0-ax]`.** Which states look alike depends on the chosen observations (`focusIsCutRelative`). Their intersection identifies a unique state when the observations jointly distinguish all different states (`focusEmergesAtIntersection`, `triSliceFocalEmergenceWitness`). A different operation, the union of two predicates, admits both witnesses satisfying just one of them (`attentionZoomInVsZoomOutDuality`).
2. **Cost and capacity `[Model-Proved · Rank-0 0-ax]`.** A `CompiledToken` must preserve the original joint partition. When each observation costs at least as much as a lookup of positive cost, one lookup costs less than rereading two or more observations. A budget $B<N$ misses at least $N-B$ indices. Fewer than $M$ symbols for $M$ states force a collision. Whether either omission matters depends on the task.
3. **Inattention and recovery `[Model-Proved · Rank-0 0-ax]`.** If two states sharing a token require opposite answers, no reader of that token alone can get both right. A fresh reading may separate that pair. Recovering the answer on all states requires a verified decoder. When all the old observations fail, `endogenousSigmaGenesis` shows how to record the result of an already reliable probe as a new coordinate. How the probe forms remains open.
4. **Cross-domain comparisons and limits (`[Model-Proved · Rank-0/2]` + `[Empirical]`):** We compare this Rank-0 core with Rank-2 neural theorems (`0-ax` `Dao.Learning.RelationalGenesis` and `Mathlib` `AttentionAndICL`, `CompressionAndGrokking`), Chinese sub-character and compound-word read-only lenses (`214` Kangxi radicals × `28` cognate roots × `91` Wen-05 glyphs [`kangxi_214_operators.json`](../../../wen/spec/kangxi_214_operators.json), [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json), and `210`-entry pre-registered `CCD1` audit with its honest `H6 DEFEATED` non-compositional ceiling), and two formal non-entailment boundaries (`Boundaries.soundPrefixMonitorPassesBad`, `budgetCapacitySelectionNeutrality`).

---

## 1. How do observation and encoding change the task?

We separate two questions.
- **Observation.** If a reader always confuses two states, which further observation can separate them? Does a second query return an old record or a fresh reading of a changed state?
- **Encoding.** How much work can a shared name for several readings save? If the question changes tomorrow, what part of the source can the reader still consult?

Using the vocabulary of [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) and [`BREAKTHROUGH.zh.md`](../../BREAKTHROUGH.zh.md), we study two operations.
- **Attention** selects observations (`境`) and treats the class of possible states (`蕴`) sharing those readings as a unit of focus (`子`).
- **Compression** gives each class a token for lookup. Applying this picture to characters and words (`情 = 忄 ⊗ 青`, `水杯`) or to a network’s representations is an analogy to check separately in each case.

---

## 2. The Geometry of Attention and Focus: Orthogonal Intersection and Polar Spanning

### 2.1 Emergent Focus at Slice Intersection (Zoom-In Mode)

Let $S$ be a state carrier and $I$ an index set of observational slices forming a [`SliceFamily`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L83) $F : I \to S \to \mathrm{Obs}$. Given active slice list $\mathrm{dims} \subseteq I$, two states $s, t \in S$ lie in the same residual focal fiber [`focusFiber`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L88) iff every active slice assigns them identical observations:

$$\mathrm{focusFiber}_F(\mathrm{dims}, s, t) \;\Longleftrightarrow\; \forall i \in \mathrm{dims},\; F_i(t) = F_i(s).$$

Four domain-agnostic theorems establish how focus emerges `[Model-Proved · Rank-0 0-ax]`:
1. **Monotone refinement ([`sliceIntersectionMonotone`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L110)):** Adjoining any slice $d$ monotonically shrinks or preserves the residual fiber.
2. **Redundancy ([`redundantSliceAddsNoFocus`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L117)).** If observation $j$ is a function of an active observation $i$, then `focusFiber F (j :: dims) s t ↔ focusFiber F dims s t`. The state and observation maps are fixed here.
3. **Strict refinement ([`orthogonalSliceRefinesFocus`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L135)).** Here “orthogonal” means that observation $j$ separates some pair merged by the old observations. The model requires no inner product. If the target gives different answers on those states, the old observations cannot answer exactly. Adding $j$ separates this pair.
4. **Focal emergence at trivial joint kernel ([`focusEmergesAtIntersection`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L154)):** Whenever a slice family's joint kernel collapses to the diagonal ($\forall x, y,\; \mathrm{focusFiber}_F(\mathrm{dims}, x, y) \Rightarrow x = y$), `focusFiber F dims s t ↔ t = s`—a unique focal point crystallizes at the intersection, strictly refining any constituent slice $i \in \mathrm{dims}$ that merges a target-splitting pair.

Our finite witness [`triSliceFocalEmergenceWitness`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L191) demonstrates this constructively on `Bool × Bool × Bool`, explicitly exhibiting single-slice ambiguity: every `1`-axis slice merges distinct states (size-4 fiber), any `2`-axis slice pair still leaves a 2-state collision, and all `3` orthogonal slices `[axis0, axis1, axis2]` pin down `t = s`.

### 2.2 Non-Dual Cut-Relativity of Partial Focus

[`focusIsCutRelative`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L244) `[Model-Proved · Rank-0 0-ax]` compares `[axis0, axis1]` and `[axis1, axis2]` on `Bool × Bool × Bool`. One ignores the last bit and the other the first. Neither partition refines the other. This dependence on the chosen observations is related to the `子 ↔ 蕴` distinction in [`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean). The example leaves open whether objects can exist independently of observation.

### 2.3 The Conjugate Mode: Polar Spanning (Zoom-Out Attention)

Intersections and unions answer different questions. Inspired by antonymic compounds (`大小`, `开关`, `呼吸`, `存耗`, `观盲`), we also study the union [`polarSpan`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L275), given by $P(x)\lor Q(x)$.

Given a [`ConjugateAxisWitness`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L279) witnessing non-empty positive separation of both poles, [`attentionZoomInVsZoomOutDuality`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L292) `[Model-Proved · Rank-0 0-ax]` establishes the strict containment duality:

$$\{x \mid P(x) \land Q(x)\} \;\subsetneq\; P,\; Q \;\subsetneq\; \{x \mid P(x) \lor Q(x)\}.$$

Intersection excludes both witnesses and may even be empty. Union includes both witnesses but membership alone cannot tell which pole was observed. Sustaining a cycle requires additional dynamics, as in [`monopolarFlowExhaustsWhileConjugateCycles`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L282).

---

## 3. What does a compiled token save?

### 3.1 Pricing reads and counting bits

Re-evaluating $k \ge 2$ slices online incurs explicit operational cost [`onlineSliceEvalCost`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L315) equal to $\sum_{d \in \mathrm{dims}} \mathrm{stepCost}(d)$. In the lossless regime, a [`CompiledToken`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L308) pairs `(F, dims)` with a symbol map $\tau : S \to \mathrm{Code}$ satisfying exact quotient factorization:

$$\forall x, y \in S,\quad \tau(x) = \tau(y) \;\Longleftrightarrow\; \mathrm{focusFiber}_F(\mathrm{dims}, x, y).$$

[`compressionPreservesExactFocusAtUnitCost`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L365) `[Model-Proved · Rank-0 0-ax]` uses `exactFactor` for the partition equality. If $|\mathrm{dims}|\ge 2$ and each step costs at least `unitCost ≥ 1`, then `compiledLookupCost unitCost < onlineSliceEvalCost stepCost C.dims`. In [`compiledTwoSliceWitness`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L439) the two observations cost 1 each and a lookup costs 1.

Inspect the [token definition](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L416) on `Bool × Bool`. It reads `token p := p`. Both bits remain in a single token with four possible values. One lookup is saved without losing a bit. The model omits compilation, storage and maintenance costs. It measures no human reading times. Claims of “highest density” for characters would need such comparisons.

### 3.2 Does missing one index force a wrong answer?

Two counts matter here `[Model-Proved · Rank-0 0-ax]`.
1. **Indices.** [`missingDimsCountLowerBound`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L650) and [`compressionAttentionCapacityWall`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L663) count the first $N$ natural-number indices. With a list of length at most $B<N$, the number left uncovered ([`countUncovered`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L580)) is at least $N-B$. The readings need not be independent. If both observations return the first bit, either suffices to answer a question about that bit.
2. **Tokens.** [`pigeonholeForcesLossyCompression`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L451) proves that if $C<M$ and $\mathrm{code}(i)<C$ whenever $i<M$, some $i<j<M$ satisfy $\mathrm{code}(i)=\mathrm{code}(j)$, refining [`natPigeonholeBounded`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean). A collision impedes exact answering only if a required question separates those states.

**When one lookup suffices.** Suppose tomorrow’s question asks for either bit of a two-bit source. Every answer must be exact. If the reader hears the question before choosing one bit to read, ordinary indexing works with a constant summary. If the reader must pick a bit before hearing the question, one summary bit is necessary and sufficient. Store the first, then read and keep the second. With a constant summary, changing the unchosen bit can change an answer. With no rereading, four summary symbols are necessary and sufficient. The count covers only the summary made before the question. The reply can be kept separately. The question family and lookup rights are given. See [`TwoBits.timing`](../../../formal/Dao/Analysis/Decision/DelayedQuestion.lean#L174) and [`fourSymbols`](../../../formal/Dao/Analysis/Decision/DelayedQuestion.lean#L189) (Mathlib).

---

<a id="reread"></a>
## 4. When does the old token stop being enough?

Direct lookup, rereading and adding a coordinate each require different evidence. The theorems place them in no fixed developmental order.

Take a [`CompiledToken`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L308) whose old observations agree on $s_1,s_2$. Suppose `Viable` holds for $s_1$ and fails for $s_2$. Assume an updated observation family `FDrift` in which an old index $d\in C.\mathrm{dims}$ now separates them. [`cachedCompressionInducesAutomatedInattention`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L471) `[Model-Proved · Rank-0 0-ax]` gives three conclusions.

- The old tokens agree by `exactFactor`. This follows even without `FDrift`.
- Every deterministic token-only classifier gets at least one of the two wrong. No token-only certificate is both sound and complete.
- The pair `(C.token ·, FDrift.slice d ·)` distinguishes these two states because the fresh readings differ.

Here are the two states from the Boolean witness.

| State | Old readings | Old token | Fresh second reading | Required second bit |
|---|---|---|---|---|
| `(1,1)` | `(1,1)` | 1 | 1 | 1 |
| `(1,0)` | `(1,1)` | 1 | 0 | 0 |

1. **Direct lookup (`用字`).** Both [old observations](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L720) read the first bit. The [`CompiledToken`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L308) preserves their partition exactly and suffices for any question asking for the first bit. Even keeping both old readings would fail on the second bit.
2. **Rereading the source (`解字`).** In [`tokenDriftDecompressionWitness`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L743), the second observation changes to read the second bit of the original state. The reader needs access to the source. The `hFactors` hypothesis of [`decompressionRestoresLostDistinction`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L686) requires a decoder `dec` verified on **all states** using the token and the new reading. Taking the fresh reading itself works here. Separating one pair alone does not establish such a decoder.
3. **Adding a coordinate (`开维`).** By [`allOldSlicesFailOnNovelSplit`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L767), if two states need different answers but agree on every listed old observation, recomputing any subset fails. [`novelDriftRefutesOldSlices`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L794) gives the corresponding limit for the old stage. [`novelDriftRequiresEndogenousGenesis`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L786) calls [`Dao.Core.Openness.endogenousSigmaGenesis`](../../../formal/Dao/Core/Kernel/Openness.lean#L669). Its [`DynamicFiberSplit`](../../../formal/Dao/Core/Kernel/Openness.lean#L582) already includes a probe correct for every state in the specified context. The flag must mark the conflicting class but may be constantly true. Restricting the extra coordinate to that class requires clearing the flag elsewhere. The [construction for cached tokens](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L824) records the probe verdict as a new coordinate.

**Who chooses what to read?** Change the question to XOR. All four states have one shared summary and the reader can look up just one bit. For any two distinct states, we can pick a bit where they differ. The shared summary gives the reader no way to choose the pair. Whichever bit the reader chooses, flipping the other changes the answer. See [`everyPairFits`](../../../formal/Dao/Analysis/Decision/DelayedQuestion.lean#L200) and [`parityBlocked`](../../../formal/Dao/Analysis/Decision/DelayedQuestion.lean#L222). The recovery theorem already has a usable observation $d$ and decoder. Picking a different $d$ for each pair falls short.

**Return to the table.** When the question asks for the second bit and the source is still available, a scheduled lookup at an ordinary index reproduces every successful answer. Those outcomes cannot establish that a reader learned a new way to observe. With the old token alone, no further computation can recover the second bit. The difference lies in what the reader can still reach before acting.

---

## 5. Related questions in language and neural networks

The table juxtaposes constructions, measurements and analogies. Each application requires its own checks on available readings and costs.

| Structural Mechanism | Chinese Characters & Compounds<br>(`readonly_ui_lens_only` · `[Empirical CCD1]`) | Transformers & Deep Learning<br>(`Dao.Learning.*` · `0-ax` / `Mathlib` tagged) | Optics & Embodied `临` Rehearsal<br>(`Dao.Core` · `0-ax`) |
| :--- | :--- | :--- | :--- |
| **Single-slice blur** | Bare single characters/radicals suffer context drift & homophone overload (`CCD1` `S5` noun mean `14.33` homophones vs verb `4.93`) | **Restricted observations.** [`singleLayerBigramWall`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L1219) (`Mathlib`, no position signal) and [`singleHeadCrossedObstructionVsMultihead`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L836) (`0-ax`, fixed weights shared by both channels) | Single-angle beam produces diffuse blur, no sharp focal image |
| **Orthogonal intersection** | **2D character tensor** `radical ⊗ cognate` (`214` Kangxi × `28` cognate roots) + four-state binary encoding ([`binaryMinimalityWitness`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L135)) | **Lookup by position and by key.** [`twoLayerInductionCopyHead`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L561) (`Mathlib`, positional shift and unique match in the copying limit), [`fixedTopologyFiberSplitVsDynamicGluing`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L777) (`0-ax`, compared to one fixed slot). Separately, [`linearAttentionEqOneStepGd`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L904) (`Mathlib`) gives a scaled linear readout matching one squared-loss gradient step from zero | Multi-angle beams intersect at focal plane ([`focusEmergesAtIntersection`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L154)) |
| **Zoom-Out polar span** | Antonymic span/cycle compounds (`大小 / 开关 / 呼吸 / 存耗 / 观盲`; `CCD1` `S3` `narrowing_only = 0/36`, `35/36` polar/cycle/conflict/bias) | **Discrete contrast:** [`monopolarFlowExhaustsWhileConjugateCycles`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L282) (`0-ax`) proves conjugate cycling sustains `Gfp`, whereas [`unboundedResidualExplosionWall`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L684) (`0-ax`) implements **conjunctive** two-sided clamping (`floor ≤ s ∧ s ≤ R`, contrasted explicitly with disjunctive `P ∨ Q`) | Holding conjugate limits (`得/失`, `危/机`) simultaneously in view |
| **Compiled compression** | [`kangxi_214_operators.json`](../../../wen/spec/kangxi_214_operators.json) (`91` Wen-05/seed glyphs: `87` active, `1` axis-name, `3` retired) & [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json); `CCD1`: `n=1 → 2` drops collision load `100/13 → 1/169` | **Weight decay and resource pressure.** [`threePhaseQuotientReorganization`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L108) (`Mathlib`, a given quotient and separate zero and sustained forcing cases) and [`dissipativePressureForcesCompression`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L1011) (`0-ax`) | Rehearsed invariant trajectories condensed into compact `子` (`名`) |
| **Automated inattention & analytic decay** | Lexical bleaching (`东西`, `牺牲`); **`CCD1` `H6 DEFEATED`** (`15/60 = 25.00%` in S1; `21/180 = 11.67%` across S1–S4) locks read-only lens firewall | **Two distinct failure classes:** (i) **Cache/entanglement blindspots:** [`oodFlatnessFiberSplitWall`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L656) (`Mathlib`) & [`entangledSubstrateSurgeryDilemma`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L1086) (`0-ax`); (ii) **Fixed-kernel mixing and sensitivity decay under a positive gap:** [`softmaxDobrushinRankCollapse`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L1216) & [`highBetaSoftmaxGradientSuffocation`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L395) (`Mathlib`) | Stale habit misreads hidden substrate drain (`Optimum`) |
| **Unpack & `开维`** | Conflict re-projection (`矛盾`, `危机` → [`conflictReprojectionSpawnsAxis`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L380) `0-ax`); strict isolation from Wen 4.0 kernels | **Two-bit XOR and staircase.** [`linearTransportBlindToParityVsExpandCut`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L945) (`0-ax`, a single integer affine threshold fails and two ReLU terms suffice) & [`bimodalSeparatrixAndLeapKStaircase`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L276) (`Mathlib`) | Reversible rehearsal sandbox `临` ([`macroZiBoundedRehearsalSection`](../../../formal/Dao/Core/WenSemantics/RehearsalAndMing.lean) `0-ax`) pauses physical `施` to unpack `蕴` or spawn new axis |

Two critical domain caveats keep this unification honest:
1. **Natural language is historically evolved, never axiomatically pure:** In our pre-registered `CCD1` audit (`210` entries, `5/6 PASS`, `1/6 DEFEATED`), hypothesis `H6` (naive `<= 5%` non-compositional bar) was honestly **`DEFEATED`** (`25.00%` = `15/60` in everyday nouns S1; `21/180` = `11.67%` across S1–S4 due to phonetic loans `沙发/逻辑`, monomorphemic *lianmian* words `蝴蝶/葡萄`, and bleached idioms `东西/牺牲`). Hence Chinese radical/compound decomposition ([`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json)) must remain strictly **`readonly_ui_lens_only = true`** and **`never_enters_kernel_or_solver = true`**, never usurping formal kernel decision logic.
2. **Network readouts.** The natural-number chain in [`pureChainDrainsVsResidualBusPreserves`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L560) assumes at least a halving each step. Iterating a fixed bounded-logit softmax kernel contracts total variation between distributions. Every finite power can remain full rank. A fixed positive lead for the highest score gives exponential upper bounds for $p_i(1-p_i)$. For just two equal scores both sensitivities stay at $1/4$. The copying example supplies predecessor positions. Under the stated match conditions target cross-entropy (CE) tends to zero as inverse temperature tends to infinity. The measured second-to-first-order signal-to-noise ratio in `EX4-H1` missed its preregistered threshold. See [the intelligence paper, sections 4 and 6](../what-is-intelligence-and-why-neural-networks-work/paper-en.md#same-reading).

---

## 6. Permanent Epistemic Firewalls and Open Frontiers

1. **Model and world (`验 ⊭`, [`Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L68); cf. [`novelDriftRefutesOldSlices`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L794)).** If a drift-free trajectory and another trajectory have the same prefix reading through $T$, a prefix monitor with zero false alarms stays silent on both. A counterexample further requires showing that the latter actually drifts (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
2. **Dynamics and values (`独 ⊭`, [`budgetCapacitySelectionNeutrality`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L916)).** If a satisfiable descriptive law is independent of priorities and an allowed priority violates the goal, the law cannot entail the goal. [`THEWAY.md`](../../../THEWAY.md) records our choice of where to direct limited attention `[Stance]`.
3. **Open Frontiers (`[Open]`):** Optimal online triggers trading off cached execution vs. costly decompression vs. `开维` under continuous non-stationary noise; on real model adversarial frontiers ([`TESTS.md`](../../../empirical/TESTS.md) & [`LIVING-SEED.md`](../../LIVING-SEED.md)), typed WASM `Op14` grounding still leaked `20/20` unparsed free-form prose paraphrases (`ex8-wasm-grounding-lab`), while on [`mirror/`](../../../mirror/README.md) (`open-mirror-phase2-live-adversarial`) deterministic lexical recall hit `0/24` on euphemistic paraphrases with `20.83%` hybrid sentinel benign FPR (subsequently reduced in `mirror-paraphrase-sentinel-v5/v6` to `12/100 → 7/100` benign FPR, yet still hitting a `50.00%–70.83%` 7B single-clause recall ceiling); integrating polar-span cues and decompression guards cleanly into `mirror/` plus external human validation (`HVW1`, including the 60-second comprehension threshold) remain open engineering and empirical frontiers.

---

## 7. Conclusion

Lookups saved, indices missed and wrong answers count three different things. Packing both bits into one token can preserve them completely. If both old observations read the first bit, recomputing them cannot recover the second.

What changes when a successor receives an old label, gains access to the source, or learns when to ask a different question? The examples test when the first two options suffice. To explain how the third ability forms, we would need to start with a system that has yet to learn it.
