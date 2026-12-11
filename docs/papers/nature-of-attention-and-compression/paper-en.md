# The Nature of Attention and Compression: Emergent Focus from Orthogonal Slice Intersection, Cached Operator Leverage, and the Automated Inattention Wall

**注意与压缩的本质：多维切面交截出焦、算子折叠杠杆与自动化失明边界**

> [中文主稿](paper-zh.md) · **English Companion** · [Overview README](README.md) · [Machine Citations `citations.json`](citations.json) · [Citation Verifier `verify_citations.py`](verify_citations.py)  
> **Epistemic Floor ([`AGENTS.md`](../../../AGENTS.md) Rules 1 & 2, [`THEWAY.md`](../../../THEWAY.md)):** Every claim is strictly tagged as **`[Model-Proved · Rank-0 0-ax]`** (Lean 4 `Init`-only Rank-0 core, `set_option genInjectivity false`, `collectAxioms == []` across all `148` public (`208` total) constants in `Dao.Core.AttentionAndCompression` with zero exemptions), **`[Model-Proved · Rank-2 0-ax]`** ([`Dao.Learning.RelationalGenesis`](../../../formal/Dao/Learning/RelationalGenesis.lean), zero-axiom discrete neural organ layer), **`[Model-Proved · Rank-2 Mathlib]`** ([`Dao.Learning.AttentionAndICL`](../../../formal/Dao/Learning/AttentionAndICL.lean) & [`CompressionAndGrokking`](../../../formal/Dao/Learning/CompressionAndGrokking.lean), standard 3-axiom continuous analysis), **`[Empirical]`** (pre-registered `CCD1` corpus audit and open-weight LLM evaluations), **`[Structural Synthesis]`**, **`[Open]`**, or **`[Stance]`** (`THEWAY.md`, zero Lean anchors). Both permanent firewalls hold strictly: **`验 ⊭`** (`NEVER_CERTIFIED_BY_FINITE_LOGS`) and **`独 ⊭`** (descriptive attention/compression geometry never entails normative priorities).

---

## Abstract

Attention is commonly pictured as a spotlight sweeping over pre-individuated objects, while compression is treated as mere bit-length reduction. Both metaphors smuggle in a hidden object dualism and leave unanswered why Chinese characters, Modern Chinese disyllabic compounds, and deep neural transformers (multi-head attention and grokking) exhibit strikingly isomorphic mechanics and failure modes.

Anchored in the new zero-axiom Lean 4 module [`Dao.Core.AttentionAndCompression`](../../../formal/Dao/Core/AttentionAndCompression.lean), we present a unified non-dual theory of attention, focus, and compression:
1. **Nature of Attention and Focus (`[Model-Proved · Rank-0 0-ax]`):** A focal object is not a pre-existing static atom; it is a **local invariant interface emerging at the intersection of orthogonal observational slices** (`focusEmergesAtIntersection`, `triSliceFocalEmergenceWitness`), and coarse partial slice clusters yield cut-relative focal units (`focusIsCutRelative`). Complementarily, attention admits a second, conjugate mode—**polar spanning (Zoom-Out)** (`attentionZoomInVsZoomOutDuality`)—that holds opposing positive poles simultaneously in view so an entire contrast axis or viable cycle stabilizes as a single target.
2. **Nature of Compression (`[Model-Proved · Rank-0 0-ax]`):** In the lossless regime, compression is the **operator-level folding of a validated multi-dimensional attention trajectory into a single-step cached token** (`CompiledToken`). It preserves the exact focal equivalence class while strictly lowering per-access evaluation cost (`compiledLookupCost < onlineSliceEvalCost`: `compressionPreservesExactFocusAtUnitCost`, `compiledTwoSliceWitness`). Simultaneously, any bounded online slice sequence of length $\le B < N$ leaves at least $N - B$ dimensions uninspected (`missingDimsCountLowerBound`, `compressionAttentionCapacityWall`), and any symbol budget $C < M$ forces pigeonhole collisions (`pigeonholeForcesLossyCompression`).
3. **The Automated Inattention Tradeoff and Three-Stage Cognitive Ladder (`[Model-Proved · Rank-0 0-ax]`):** Cached leverage creates **automated inattention**: once world drift splits a constituent slice $d \in C.\mathrm{dims}$ beneath a `CompiledToken` whose compile-time family agreed on $(s_1, s_2)$, token collision $C.\mathrm{token}(s_1) = C.\mathrm{token}(s_2)$ is derived directly from `C.exactFactor`, refuting every token-closed classifier (`cachedCompressionInducesAutomatedInattention`). Escaping automated inattention generates a three-stage cognitive ladder: **Cached Habit / Direct Lookup → Decompression (`decompressionRestoresLostDistinction`, `tokenDriftDecompressionWitness`: unpacking drifted constituent slice $d$ to constructively rebuild an exact `Closed` certificate) → Endogenous Dimension Genesis (`allOldSlicesFailOnNovelSplit` proves unpacking any subset of old slices fails when a split lies inside `focusFiber F dims`, while `novelDriftRequiresEndogenousGenesis` invokes `endogenousSigmaGenesis` to spawn a new orthogonal fiber)**.
4. **Cross-Substrate Alignment and Hard Firewalls (`[Model-Proved · Rank-0/2]` + `[Empirical]`):** We connect this Rank-0 core cleanly to Rank-2 neural theorems (`0-ax` `Dao.Learning.RelationalGenesis` and `Mathlib` `AttentionAndICL`, `CompressionAndGrokking`), to Chinese sub-character and compound-word read-only lenses (`214` Kangxi radicals × `28` cognate roots × `91` Wen-05 glyphs [`kangxi_214_operators.json`](../../../wen/spec/kangxi_214_operators.json), [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json), and `210`-entry pre-registered `CCD1` audit with its honest `H6 DEFEATED` non-compositional ceiling), and to two formal non-entailment boundaries (`finiteFocusHistoryNeverCertifiesCompression`, `attentionGeometryNotEntailsNormativePriority`).

---

## 1. Introduction: Beyond the Spotlight Metaphor and Bit-Length Reduction

Two pervasive habits obscure what attention and compression actually do:
- **The spotlight fallacy for attention:** Treating attention as either a beam selecting an already well-formed object or a scalar weight vector $\alpha_i$ fails to explain why a single attention head, a single coarse sensory channel, or a bare Chinese radical leaves a wide, ambiguous blur—yet intersecting several **orthogonal** slices causes a crisp object or relational pattern to snap into view.
- **The storage-only view of compression:** Treating compression solely as shortening byte strings cannot explain why a high-density ideographic glyph (`情 = 忄 ⊗ 青`) or disyllabic compound (`水杯`) acts as an executable cognitive macro that immediately pulls an agent's working memory to a deep multi-dimensional intersection—nor why that same macro turns into an invisible blind-box trap once the world shifts underneath it.

Under the non-dual ontology of [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) and [`BREAKTHROUGH.zh.md`](../../BREAKTHROUGH.zh.md), **attention and compression are two phases of a single multiscale focusing mechanism:**
- **Attention** applies multiple **orthogonal observational cuts** (`境`) across open causal flow, intersecting their coarse preimage fibers (`蕴`) until a compact invariant interface (`子`) emerges—or holding conjugate poles together to span a contrast axis.
- **Compression** folds a validated multi-slice attention trajectory into an atomic cached operator token (a Chinese character or portable disyllabic noun, or a quotient-reorganized neural representation), recovering the same focal equivalence in a single lookup step.

---

## 2. The Geometry of Attention and Focus: Orthogonal Intersection and Polar Spanning

### 2.1 Emergent Focus at Slice Intersection (Zoom-In Mode)

Let $S$ be a state carrier and $I$ an index set of observational slices forming a [`SliceFamily`](../../../formal/Dao/Core/AttentionAndCompression.lean#L83) $F : I \to S \to \mathrm{Obs}$. Given active slice list $\mathrm{dims} \subseteq I$, two states $s, t \in S$ lie in the same residual focal fiber [`focusFiber`](../../../formal/Dao/Core/AttentionAndCompression.lean#L88) iff every active slice assigns them identical observations:

$$\mathrm{focusFiber}_F(\mathrm{dims}, s, t) \;\Longleftrightarrow\; \forall i \in \mathrm{dims},\; F_i(t) = F_i(s).$$

Four domain-agnostic theorems establish how focus emerges `[Model-Proved · Rank-0 0-ax]`:
1. **Monotone refinement ([`sliceIntersectionMonotone`](../../../formal/Dao/Core/AttentionAndCompression.lean#L110)):** Adjoining any slice $d$ monotonically shrinks or preserves the residual fiber.
2. **Zero gain from same-dimension repetition ([`redundantSliceAddsNoFocus`](../../../formal/Dao/Core/AttentionAndCompression.lean#L117)):** If slice $j$ factors functionally through an already active slice $i \in \mathrm{dims}$, then `focusFiber F (j :: dims) s t ↔ focusFiber F dims s t`. Focus sharpness never grows by repeating the same cut; it requires **orthogonal** cuts.
3. **Strict sharpening via orthogonal separation ([`orthogonalSliceRefinesFocus`](../../../formal/Dao/Core/AttentionAndCompression.lean#L135)):** Whenever a slice $j$ separates two states $(s, t)$ merged by $\mathrm{dims}$, adjoining $j$ strictly narrows `focusFiber` and refutes every coarse `focusFiber F dims`-closed certificate for any predicate splitting $(s, t)$.
4. **Focal emergence at trivial joint kernel ([`focusEmergesAtIntersection`](../../../formal/Dao/Core/AttentionAndCompression.lean#L154)):** Whenever a slice family's joint kernel collapses to the diagonal ($\forall x, y,\; \mathrm{focusFiber}_F(\mathrm{dims}, x, y) \Rightarrow x = y$), `focusFiber F dims s t ↔ t = s`—a unique focal point crystallizes at the intersection, strictly refining any constituent slice $i \in \mathrm{dims}$ that merges a target-splitting pair.

Our finite witness [`triSliceFocalEmergenceWitness`](../../../formal/Dao/Core/AttentionAndCompression.lean#L191) demonstrates this constructively on `Bool × Bool × Bool`, explicitly exhibiting single-slice ambiguity: every `1`-axis slice merges distinct states (size-4 fiber), any `2`-axis slice pair still leaves a 2-state collision, and all `3` orthogonal slices `[axis0, axis1, axis2]` pin down `t = s`.

### 2.2 Non-Dual Cut-Relativity of Partial Focus

If coarse objects existed independently prior to cutting, partial slices would simply reveal nested subsets of pre-packaged atoms. Instead, [`focusIsCutRelative`](../../../formal/Dao/Core/AttentionAndCompression.lean#L244) `[Model-Proved · Rank-0 0-ax]` proves on `Bool × Bool × Bool` that partial orthogonal cut subsets `[axis0, axis1]` and `[axis1, axis2]` generate mutually incomparable focal fibers—neither refines the other (whereas any slice basis with trivial joint kernel collapses to state identity `t = s`). Thus coarse focal units are **interfaces induced by cuts**, matching the cut-relative `子 ↔ 蕴` duality in [`ScaleUnit.lean`](../../../formal/Dao/Core/ScaleUnit.lean).

### 2.3 The Conjugate Mode: Polar Spanning (Zoom-Out Attention)

Intersection (`P ∧ Q`) isolates an overlap point by discarding differences, which erases contrast axes and reciprocal dynamical phases. Motivated by Chinese antonymic compounds (`大小`, `开关`, `呼吸`, `存耗`, `观盲`), we formalize [`polarSpan`](../../../formal/Dao/Core/AttentionAndCompression.lean#L275) $P(x) \lor Q(x)$.

Given a [`ConjugateAxisWitness`](../../../formal/Dao/Core/AttentionAndCompression.lean#L279) witnessing non-empty positive separation of both poles, [`attentionZoomInVsZoomOutDuality`](../../../formal/Dao/Core/AttentionAndCompression.lean#L292) `[Model-Proved · Rank-0 0-ax]` establishes the strict containment duality:

$$\{x \mid P(x) \land Q(x)\} \;\subsetneq\; P,\; Q \;\subsetneq\; \{x \mid P(x) \lor Q(x)\}.$$

Zoom-In (`P ∧ Q`) excludes both poles to isolate their overlap point; Zoom-Out (`P ∨ Q`) deliberately holds both conjugate poles in focus simultaneously so an entire dimension axis or sustainable two-phase cycle ([`monopolarFlowExhaustsWhileConjugateCycles`](../../../formal/Dao/Core/CompoundDynamics.lean#L280)) becomes addressable as a single coherent unit.

---

## 3. The Nature of Compression: Compiled Attention Trajectories and Budget Necessity

### 3.1 Compression as Operator Folding of Validated Slices

Re-evaluating $k \ge 2$ slices online incurs explicit operational cost [`onlineSliceEvalCost`](../../../formal/Dao/Core/AttentionAndCompression.lean#L315) equal to $\sum_{d \in \mathrm{dims}} \mathrm{stepCost}(d)$. In the lossless regime, a [`CompiledToken`](../../../formal/Dao/Core/AttentionAndCompression.lean#L308) pairs `(F, dims)` with a symbol map $\tau : S \to \mathrm{Code}$ satisfying exact quotient factorization:

$$\forall x, y \in S,\quad \tau(x) = \tau(y) \;\Longleftrightarrow\; \mathrm{focusFiber}_F(\mathrm{dims}, x, y).$$

Theorem [`compressionPreservesExactFocusAtUnitCost`](../../../formal/Dao/Core/AttentionAndCompression.lean#L365) `[Model-Proved · Rank-0 0-ax]` proves that whenever $|\mathrm{dims}| \ge 2$ and every slice step costs at least `unitCost ≥ 1`, compiled token lookup matches `focusFiber C.family C.dims` while strictly reducing evaluation cost (`compiledLookupCost unitCost < onlineSliceEvalCost stepCost C.dims`, net savings $\ge 1$). Moreover, [`compiledTwoSliceWitness`](../../../formal/Dao/Core/AttentionAndCompression.lean#L439) constructs a concrete non-vacuous `CompiledToken` on `Bool × Bool` with two distinct orthogonal slices (`onlineSliceEvalCost = 2` vs `compiledLookupCost = 1`).

This formalizes why a Chinese character or portable disyllabic noun acts as **highest-density compressed attention**: a single glance at `情` or `水杯` executes one cached lookup while functionally reproducing a multi-dimensional intersection forged over cultural evolution.

### 3.2 Why Bounded Agents Cannot Avoid Compression

Three zero-axiom theorems prove compression is structurally forced `[Model-Proved · Rank-0 0-ax]`:
1. **Quantitative Uncovered-Dimension Lower Bound ([`missingDimsCountLowerBound`](../../../formal/Dao/Core/AttentionAndCompression.lean#L647)) & Capacity Wall ([`compressionAttentionCapacityWall`](../../../formal/Dao/Core/AttentionAndCompression.lean#L663)):** For any environment with $N$ independent slice dimensions and any online attention list `dims` of length $\le B$, the uncovered count [`countUncovered`](../../../formal/Dao/Core/AttentionAndCompression.lean#L580) satisfies **$N - B \le \mathrm{countUncovered}(N, \mathrm{dims})$**; whenever $B < N$, `dims` cannot cover all $N$ dimensions and leaves at least $N - B \ge 1$ dimensions uninspected. Any bounded agent MUST fold validated trajectories into offline compiled tokens or suffer blindspots.
2. **Arbitrary Codebook Pigeonhole Ceiling ([`pigeonholeForcesLossyCompression`](../../../formal/Dao/Core/AttentionAndCompression.lean#L451)):** For **any** symbol capacity $C$ and focal state count $M$ with $C < M$, every bounded encoding $\mathrm{code} : \mathbb{N} \to \mathbb{N}$ mapping $< M$ into $< C$ merges at least two distinct states ($i < j < M$, $\mathrm{code}(i) = \mathrm{code}(j)$), directly refining [`natPigeonholeBounded`](../../../formal/Dao/Core/Composition.lean#L572).

---

## 4. Automated Inattention and the Three-Stage Cognitive Ladder

Metabolic leverage carries a structural shadow: **automated inattention**. Consider an actual [`CompiledToken`](../../../formal/Dao/Core/AttentionAndCompression.lean#L308) $C$ whose compile-time family `C.family` agreed on $(s_1, s_2)$ across `C.dims`. When world drift to `FDrift` splits a constituent slice $d \in C.\mathrm{dims}$ (`FDrift.slice d s₁ ≠ FDrift.slice d s₂`) and splits `Viable` (`Viable s₁ ∧ ¬ Viable s₂`), [`cachedCompressionInducesAutomatedInattention`](../../../formal/Dao/Core/AttentionAndCompression.lean#L471) `[Model-Proved · Rank-0 0-ax]` **derives** $C.\mathrm{token}(s_1) = C.\mathrm{token}(s_2)$ directly from `C.exactFactor`, proving every `C.token`-closed certificate fails soundness/completeness and every frozen decoder misclassifies $(s_1, s_2)$.

Resolving automated inattention generates a strict **three-stage cognitive ladder**:

```mermaid
flowchart LR
  S1["Stage 1 · Cached Habit<br/>(CompiledToken τ: 1× lookup)<br/>compressionPreservesExactFocusAtUnitCost"] -->|"Constituent drift FDrift<br/>cachedCompressionInducesAutomatedInattention"| S2["Stage 2 · Decompression<br/>Unpack drifted slice (C.token s, FDrift.slice d s)<br/>decompressionRestoresLostDistinction"]
  S2 -->|"Split hidden from ALL old slices<br/>allOldSlicesFailOnNovelSplit"| S3["Stage 3 · Endogenous Genesis (开维)<br/>endogenousSigmaGenesis spawns new fiber<br/>novelDriftRequiresEndogenousGenesis"]
  S3 -->|"New axis stabilizes & compiles into next token"| S1
```

1. **Stage 1 — Direct Token Habit (`用字 / 黑箱直读`):** Operate at unit lookup cost via [`CompiledToken`](../../../formal/Dao/Core/AttentionAndCompression.lean#L308) (`compressionPreservesExactFocusAtUnitCost`).
2. **Stage 2 — Decompression / Etymological Unpacking (`解字 / 探蕴`):** When `Viable` factors via `(C.token u, FDrift.slice d u)` through a readout predicate `dec`, [`decompressionRestoresLostDistinction`](../../../formal/Dao/Core/AttentionAndCompression.lean#L686) `[Model-Proved · Rank-0 0-ax]` constructively builds a `Closed` exact certificate without circularly assuming it, demonstrated end-to-end by [`tokenDriftDecompressionWitness`](../../../formal/Dao/Core/AttentionAndCompression.lean#L743) on `Bool × Bool` (paralleling reflective unpacking of `经济 = 经世济民` or `危机 = 危中之机`).
3. **Stage 3 — Endogenous Dimension Genesis (`开维`):** When a split occurs between two states merged across **all** existing slices (`focusFiber F dims s₁ s₂`), [`allOldSlicesFailOnNovelSplit`](../../../formal/Dao/Core/AttentionAndCompression.lean#L767) `[Model-Proved · Rank-0 0-ax]` proves that decompressing **any subset** `sub ⊆ dims` still refutes every `focusFiber F sub`-closed certificate, while [`novelDriftRefutesOldSlices`](../../../formal/Dao/Core/AttentionAndCompression.lean#L794) refutes old-stage `O.obs`-closed certs. Feeding a separating behavioral probe (`DynamicFiberSplit`) into [`novelDriftRequiresEndogenousGenesis`](../../../formal/Dao/Core/AttentionAndCompression.lean#L786) (invoking [`Dao.Core.Openness.endogenousSigmaGenesis`](../../../formal/Dao/Core/Openness.lean#L665)) constructively spawns a brand-new orthogonal fiber coordinate on the conflict class alone without perturbing unrelated states.

---

## 5. Cross-Substrate Unification: Chinese *Wen*, Neural Networks, and Embodied `临`

| Structural Mechanism | Chinese Characters & Compounds<br>(`readonly_ui_lens_only` · `[Empirical CCD1]`) | Transformers & Deep Learning<br>(`Dao.Learning.*` · `0-ax` / `Mathlib` tagged) | Optics & Embodied `临` Rehearsal<br>(`Dao.Core` · `0-ax`) |
| :--- | :--- | :--- | :--- |
| **Single-slice blur** | Bare single characters/radicals suffer context drift & homophone overload (`CCD1` `S5` noun mean `14.33` homophones vs verb `4.93`) | **1-layer / 1-head walls:** [`singleLayerBigramWall`](../../../formal/Dao/Learning/AttentionAndICL.lean#L798) (`Mathlib`) & [`singleHeadCrossedObstructionVsMultihead`](../../../formal/Dao/Learning/RelationalGenesis.lean#L649) (`0-ax`) | Single-angle beam produces diffuse blur, no sharp focal image |
| **Orthogonal intersection** | **2D character tensor** `radical ⊗ cognate` (`214` Kangxi × `28` cognate roots) + **minimal binary compound** `n=2` portability ([`binaryMinimalityWitness`](../../../formal/Dao/Core/CompoundDynamics.lean#L133)) | **2-layer induction & multi-head gluing:** [`twoLayerInductionCopyHead`](../../../formal/Dao/Learning/AttentionAndICL.lean#L560) (`Mathlib`), [`fixedTopologyFiberSplitVsDynamicGluing`](../../../formal/Dao/Learning/RelationalGenesis.lean#L590) (`0-ax`); ([`linearAttentionEqOneStepGd`](../../../formal/Dao/Learning/AttentionAndICL.lean#L901) `Mathlib` establishes P4 linear attention = 1-step GD equivalence) | Multi-angle beams intersect at focal plane ([`focusEmergesAtIntersection`](../../../formal/Dao/Core/AttentionAndCompression.lean#L154)) |
| **Zoom-Out polar span** | Antonymic span/cycle compounds (`大小 / 开关 / 呼吸 / 存耗 / 观盲`; `CCD1` `S3` `narrowing_only = 0/36`, `35/36` polar/cycle/conflict/bias) | **Discrete contrast:** [`monopolarFlowExhaustsWhileConjugateCycles`](../../../formal/Dao/Core/CompoundDynamics.lean#L280) (`0-ax`) proves conjugate cycling sustains `Gfp`, whereas [`unboundedResidualExplosionWall`](../../../formal/Dao/Learning/RelationalGenesis.lean#L497) (`0-ax`) implements **conjunctive** two-sided clamping (`floor ≤ s ∧ s ≤ R`, contrasted explicitly with disjunctive `P ∨ Q`) | Holding conjugate limits (`得/失`, `危/机`) simultaneously in view |
| **Compiled compression** | [`kangxi_214_operators.json`](../../../wen/spec/kangxi_214_operators.json) (`91` Wen-05/seed glyphs: `87` active, `1` axis-name, `3` retired) & [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json); `CCD1`: `n=1 → 2` drops collision load `100/13 → 1/169` | **3-phase grokking reorganization & metabolic pressure:** [`threePhaseQuotientReorganization`](../../../formal/Dao/Learning/CompressionAndGrokking.lean#L124) (`Mathlib`) & [`dissipativePressureForcesCompression`](../../../formal/Dao/Learning/RelationalGenesis.lean#L824) (`0-ax`) | Rehearsed invariant trajectories condensed into compact `子` (`名`) |
| **Automated inattention & analytic decay** | Lexical bleaching (`东西`, `牺牲`); **`CCD1` `H6 DEFEATED`** (`15/60 = 25.00%` in S1; `21/180 = 11.67%` across S1–S4) locks read-only lens firewall | **Two distinct failure classes:** (i) **Cache/entanglement blindspots:** [`oodFlatnessFiberSplitWall`](../../../formal/Dao/Learning/CompressionAndGrokking.lean#L586) (`Mathlib`) & [`entangledSubstrateSurgeryDilemma`](../../../formal/Dao/Learning/RelationalGenesis.lean#L899) (`0-ax`); (ii) **Continuous rank collapse & gradient suffocation:** [`softmaxDobrushinRankCollapse`](../../../formal/Dao/Learning/AttentionAndICL.lean#L162) & [`highBetaSoftmaxGradientSuffocation`](../../../formal/Dao/Learning/AttentionAndICL.lean#L394) (`Mathlib`) | Stale habit misreads hidden substrate drain (`Optimum`) |
| **Unpack & `开维`** | Conflict re-projection (`矛盾`, `危机` → [`conflictReprojectionSpawnsAxis`](../../../formal/Dao/Core/CompoundDynamics.lean#L382) `0-ax`); strict isolation from Wen 4.0 kernels | **Expand-cut-project MLP & staircase:** [`linearTransportBlindToParityVsExpandCut`](../../../formal/Dao/Learning/RelationalGenesis.lean#L758) (`0-ax`, `d → w → d`) & [`bimodalSeparatrixAndLeapKStaircase`](../../../formal/Dao/Learning/CompressionAndGrokking.lean#L292) (`Mathlib`) | Reversible rehearsal sandbox `临` ([`macroZiBoundedRehearsalSection`](../../../formal/Dao/Core/ScaleUnit.lean#L2217) `0-ax`) pauses physical `施` to unpack `蕴` or spawn new axis |

Two critical domain caveats keep this unification honest:
1. **Natural language is historically evolved, never axiomatically pure:** In our pre-registered `CCD1` audit (`210` entries, `5/6 PASS`, `1/6 DEFEATED`), hypothesis `H6` (naive `<= 5%` non-compositional bar) was honestly **`DEFEATED`** (`25.00%` = `15/60` in everyday nouns S1; `21/180` = `11.67%` across S1–S4 due to phonetic loans `沙发/逻辑`, monomorphemic *lianmian* words `蝴蝶/葡萄`, and bleached idioms `东西/牺牲`). Hence Chinese radical/compound decomposition ([`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json)) must remain strictly **`readonly_ui_lens_only = true`** and **`never_enters_kernel_or_solver = true`**, never usurping formal kernel decision logic.
2. **Discrete neural organ theorems (`0-ax`) vs. continuous softmax/grokking substrates (`Mathlib`):** Rank-0 captures general discrete fiber geometry; within Rank-2, `Dao.Learning.RelationalGenesis` establishes discrete `0-ax` neural organ theorems (multi-head gluing, [`pureChainDrainsVsResidualBusPreserves`](../../../formal/Dao/Learning/RelationalGenesis.lean#L373), and entangled surgery dilemmas), whereas continuous-weight Mathlib modules (`AttentionAndICL`, `CompressionAndGrokking`) capture additional analytic friction: stacked bounded-logit softmax attention contracts exponentially in rank via Dobrushin's coefficient $\rho < 1$, and excessive inverse temperature $\beta$ exponentially suffocates Jacobian gradients.

---

## 6. Permanent Epistemic Firewalls and Open Frontiers

1. **Finite Logs Never Certify Drift-Free Compression (`验 ⊭`, [`finiteFocusHistoryNeverCertifiesCompression`](../../../formal/Dao/Core/AttentionAndCompression.lean#L875)):** Any sound prefix monitor inspecting finite horizon $T$ passes trajectories that drift at step $T + 1$ (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
2. **Attention Geometry Never Entails Normative Priorities (`独 ⊭`, [`attentionGeometryNotEntailsNormativePriority`](../../../formal/Dao/Core/AttentionAndCompression.lean#L890)):** Knowing how orthogonal cuts sharpen focus or why finite budgets force compression never dictates *which* vulnerable voices, ecological floors, or open futures an agent ought to allocate attention toward—that choice belongs strictly to [`THEWAY.md`](../../../THEWAY.md) (`[Stance]`).
3. **Open Frontiers (`[Open]`):** Optimal online triggers trading off cached execution vs. costly decompression vs. `开维` under continuous non-stationary noise; on real model adversarial frontiers ([`TESTS.md`](../../../empirical/TESTS.md) & [`LIVING-SEED.md`](../../LIVING-SEED.md)), typed WASM `Op14` grounding still leaked `20/20` unparsed free-form prose paraphrases (`ex8-wasm-grounding-lab`), while on [`mirror/`](../../../mirror/README.md) (`open-mirror-phase2-live-adversarial`) deterministic lexical recall hit `0/24` on euphemistic paraphrases with `20.83%` hybrid sentinel benign FPR (subsequently reduced in `mirror-paraphrase-sentinel-v5/v6` to `12/100 → 7/100` benign FPR, yet still hitting a `50.00%–70.83%` 7B single-clause recall ceiling); integrating polar-span cues and decompression guards cleanly into `mirror/` plus external human validation (`HVW1`, including the 60-second comprehension threshold) remain open engineering and empirical frontiers.

---

## 7. Conclusion

The world does not arrive pre-sliced into labeled objects. Every crisp "thing" in focal awareness is an invariant interface forged where orthogonal cuts intersect; every character, portable word, or neural quotient concept is a pre-compiled attention trajectory traded for metabolic leverage. Genuine intelligence lives in holding the full three-stage rhythm together: compressing boldly enough to survive finite budgets, decompressing honestly when cached tokens drift, and retaining the openness to spawn genuinely new dimensions whenever every old cut goes blind.
