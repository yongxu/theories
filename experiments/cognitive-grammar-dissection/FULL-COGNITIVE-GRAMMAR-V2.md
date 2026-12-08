# Complete Cognitive Grammar (`CGG v2.0`): The Full Repository Set, Cross-Session Synthesis, and 4-Axis Judgment Calculus

> **Status & Epistemic Boundary (`AGENTS.md` Rule 1):** This document is landed on `main` under **Row `CGG2`** (`experiments/cognitive-grammar-dissection/`) following the merge of Track A + Track B (`d37b902bad`). Every theorem, package count, and Lean declaration cited from `Becoming.*`, `OperationalSpace`, `ConstructiveSynthesis`, `DaoliNative*`, `CGG1` (`CognitiveGrammar.*`), and `CGG3` (`CognitiveGrammarAlignment.*`) refers to verified code observed on disk; the unified **`CGG v2.0` 4-Axis Compositional Judgment Calculus** and **Stratified Full-Set Sampling Charter** constitute the formal architectural specification synthesizing `CGG1 × CGG2 × CGG3 × PRC1/PRC2 × daoli-wasm`.

---

## 1. What Is the "Full Set" Beyond the 61 `DaoliNative` Spine Theorems?

The `61` theorems dissected in [`dissection_61_theorems.json`](dissection_61_theorems.json) cover **`100%` (`14/14`)** of the Rosetta slots (`K1–K12` + `F1` + `F2`), but they are only **Ring 0** of the repository's formal corpus. Verified directly from [`lean-index.json`](../../theories/becoming/results/data/lean-index.json), [`lean-architecture.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json), and [`periphery-manifest.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json), the complete picture spans **four concentric rings** totaling `1,467` working-source `.lean` files (`46,703` theorem/lemma occurrences across `69` Lean package directories on `main`, plus active 4 Dec frontier worktrees):

| Ring | Repository Scope (Verified Counts) | Axiom Profile | What It Adds Beyond Ring 0 (`61`) |
|---|---|---|---|
| **Ring 0 — Native Glyph×Math Spine** *(100% dissected)* | `DaoliNativeKernel` (`41`), `DaoliNativePeriphery` (`10`), `DaoliNativeSynthesis` (`10`) = **`61` theorems** | Core `41`: `0` axioms; Periphery+Synth `20`: std `3` | Baseline testbed (`16` full / `13` partial / `32` wall) that revealed `W1..W8` + `3 W_OTHER` (`U1..U8`). |
| **Ring 1 — Pure Relational & Discrete Core** | `L0-kernel` (`16` modules) + `becoming-core` (`586` working files; plus `core` `182`, `abstraction` `45`, `ethics` `139`, `inquiry` `71`, `learning` `51`, `shared` `66`, etc.) | **`0` axioms** (`Init`-only) | Multi-layer causal-set growth (`Presence`), Mazurkiewicz commutation, Newman rewriting (`OneEndWhateverOrder`), `LineageInflow`, `SealTree`, `LinearGluing`/`FieldElimination`, `StandpointReports` (`k`-colourability), `DivisionAcrossConditions` (Hall). |
| **Ring 2 — Mathlib Periphery & Bridges** | **`82`** manifested periphery modules across `6` packages: `BecomingUniversal` (`18`), `BecomingMath` (`15`), `BecomingQuantum` (`3`), `BecomingConstructive` (`20`), `BecomingBridges` (`24`), `BecomingLegacyBridges` (`2`) | Standard `3` (`Classical.choice`, `Quot.sound`, `propext`) | `LayerJoins` (`18` cone/operator joins), `UmegakiDPI`, `QuantumMultiBody`, `FiniteProbKrylov`, `MovingFeatureCone`, `ProbabilisticLearning` (`Hedge`, `PosteriorConcentration`), `ResourceSpectrum`, `Perron` gaps, `Kolmogorov` codes, `FreeEnergyReals`, `SymbolicFlow`, `CognitiveAttractors`, `SocietalAllostasis`, `EvolutionaryWay`, `FrontierB`. |
| **Ring 3 — Active 4 Dec Frontier Worktrees** | `CB1–CB4` (Complexity barriers, VP/VNP, KRW/natural proofs), `CFP4–CFP6` (Local Friendliness, decoherence phase, Frauchiger–Renner, quantum ontic foundations), `CGG1` (`CognitiveGrammar`), `CGG3` (`CognitiveGrammarAlignment`), `PRC1/PRC2`/`daoli-wasm` | Mixed (`0`-axiom cores + Mathlib periphery) | Complexity lower-bound barriers, multi-observer quantum no-go theorems, type/taint/loss metatheory, and 4-tuple alignment provenance + pre-registered CRN labs. |

### Why We Do NOT Brute-Force 46,703 Lemmas — Stratified Full-Set Sampling Charter
Brute-forcing `46,703` lemmas would be redundant noise (`AGENTS.md` Rule 4): most lemmas inside a package are internal helper steps over the same algebraic signature. To reach **complete structural coverage of the full picture**, Track B's next phase needs a **Stratified Full-Set Benchmark (~120–140 representative theorems)**:
- **Stratum A (`~35` theorems from Ring 1):** e.g., `CausalGrowth`/`Presence` (decidability calibrations & causal-set posets), `OneEndWhateverOrder` (Newman), `LinearGluing`/`FieldElimination`, `StandpointReports`, `SealTree`, `OpenEndedComposition` (`纵/横/耦/接`).
- **Stratum B (`~65` theorems from Ring 2 across all 6 packages):** 2–3 representative theorems per package family (`LayerJoins`, `UmegakiDPI` & `QuantumMultiBody`, `FiniteProbKrylov` & `ProbabilisticLearning.Hedge`, `PerronPrimitive`/`KolmogorovCodes`, `SymbolicFlow.Tripartite`, `CognitiveAttractors`, `SocietalAllostasis`, `EvolutionaryWay`, `FrontierB`).
- **Stratum C (`~25` theorems from Ring 3):** representative theorems from `CB1–4`, `CFP4–6`, `CGG1`, and `CGG3` to verify that `CGG v2.0` handles complexity barriers, multi-observer quantum correlations, and alignment provenance without hidden omissions.

---

## 2. Cross-Pollination Synthesis (`CGG1 × CGG2 × CGG3 × PRC1/2 × daoli-wasm`)

Three independent tracks converged on the exact same 6 Cognitive Sorts (`Carrier`, `Dynamics`, `Structure`, `Scale`, `Context`, `Orientation`), each supplying an essential structural layer:

| Track (Row) | Unique Verified Contribution | How It Fuses Into Complete Cognitive Grammar (`CGG v2.0`) |
|---|---|---|
| **`CGG1`** (`order: 148`, `CognitiveGrammar.*`, `daoli-cgg`) | Proved `0`-axiom `OrderTower` (`orderLevel` / `tower k base`), exact `DynObj` reification round-trips (`reify_unfold_id`, `unfold_reify_id`, `shengTower_roundtrip`), contravariant `LossTag` (`exact ≤ coarsened ≤ finiteWindow h`), `Taint` lattice (`Stratum × offers × effVars`), `5`-mode `RedupMode`, `embedPRC2`, and taint-preserving `UCICTerm` lowering (`lowering_preserves_taint`). | Supplies the **vertical order-level tower**, **loss/taint lattice algebra**, and **executable Rust/`wasm32` + `.dcert` compiler pipeline**. |
| **`CGG2`** (`order: 149`, this directory) | Formalized the 5 bridge combinator algebras (`C1..C5`) & 6 obligation tags (`OBL_*`), dissected `74/74` `strict_glue` (`28` `Class_I` combinators promoted, `7` `Class_IV` typed as discourse/inference/aspect/concession structural relators & `unmapped_yet` with `0` hits in the 61-preview sample), and empirically stress-tested `61/61` `DaoliNative` theorems revealing the `W1..W8 + 3 W_OTHER` walls and **8 concrete upgrades (`U1..U8`)**. | Supplies the **empirical wall physics**, **Chinese combinator promotion (`74`-glue)**, and **5-tier algebraic fiber polymorphism (`U1..U8`)** missing from `CGG1` v1.0. |
| **`CGG3`** (`order: 150`, `CognitiveGrammarAlignment.*`) | Proved `0`-axiom `ProjectionStage` (`coordinate`, `subsystem`, `decoherence`, `conditioning`, `macroSummary`), 4-Tuple `Provenance`, `SilentNominalization` erasure blindness (`erasure_blinds_syntax_classifier`), `LiveHandle` vs `FrozenSymbol`, 8 alignment diagnostic checks + `EA2`, and **`machiavellian_exact_grammar_witness` (`Firewalls.lean`)**: proving even a maximally accurate provenance grammar does *not* entail normative `Orientation`. | Supplies the **fine-grained 5-stage projection & provenance layer** (`Stage 1..5`), **alignment anti-hijacking checks**, and the sharpest **Firewall 2 non-entailment witness**. |
| **`PRC1` / `PRC2` / `daoli-wasm`** | `zh_grammar.py` (`RoleKind`, `23` `RoleSlot`s, `ConstructionKind`, `34` `ParticleKind`s), `prc_ir.py` (8 decls, Target A/B/C), and frozen 7-constructor `daoli-kernel` + `daoli-elab`. | Supplies the **Chinese combinatorial front-end**, **automated counterexample/witness synthesis (Target B)**, and **trusted `.dcert` microkernel**. |

---

## 3. The Complete Form of Cognitive Grammar (`CGG v2.0`: 完整认知语法形式)

What *is* the complete formal Cognitive Grammar once Spec v1, Track B's `U1..U8` walls, `CGG1`'s lattices, and `CGG3`'s provenance are unified?

> **Core Thesis:** **Cognitive Grammar is NOT a flat dictionary of Chinese characters or English parts of speech; it is a 4-Axis Stratified Compositional Calculus over an Algebraic Fiber Ladder, whose surface realization in Classical Chinese / Math / ASCII compiles through a trusted microkernel (`daoli-kernel`) and Mathlib host bridges while preserving loss, provenance, and dual firewalls by construction.**

### 3.1 The 4-Axis Compositional Judgment
Every well-formed expression $e$ in `CGG v2.0` carries a single unified typing judgment:

$$\Gamma \;\vdash\; e \;:\; \tau^{(k)} \;\big|\; \mathcal{A}_i \;\big|\; (\pi_{\text{stage}},\, \ell,\, \text{prov}) \;\big|\; (\sigma,\, \Omega)$$

1. **Axis 1 — Stratified Sort & Order Tower ($\tau^{(k)}$):**
   - Base sorts are the **6 orthogonal Cognitive Sorts** (`S0_CARRIER`, `S1_DYNAMICS`, `S2_STRUCTURE`, `S3_SCALE`, `S4_CONTEXT`, `S5_ORIENTATION`).
   - Order level $k \in \mathbb{N}$ (`CGG1.orderLevel`) tracks recursive reification (`f : A → B` lifted to `DynObj` at $k+1$ without losing reversibility via `CGG1.reify_unfold_id`).
   - `S2_STRUCTURE` is **never primitive**: it only arises via `C1_PROJ` (`能/所/逆/者/自`), `C2_CONDENSE` (`闭/核/及/尽/AA`), or `C3_QUOTIENT` (`界/同/分`).
   - Explicit **Law vs. Witness Stratification (`U7`)**: universal laws (`律`) and concrete countermodel witnesses (`见证[T]`, `W7`, `Fin n`) carry distinct syntactic tags.

2. **Axis 2 — Five-Tier Polymorphic Algebraic Fiber Ladder ($\mathcal{A}_0..\mathcal{A}_4$):**
   Track B proved why one monolithic combinator set fails outside Ring 0: the same cognitive combinators (`合`, `闭`, `逆`, `分`, `步步`) act over **five distinct algebraic fibers** (`U1..U6`):
   - **$\mathcal{A}_0$ · Pure Relational (`Init`-only `0`-axiom):** Relations `R : α → α → Prop`, `闭[R]`, `核[F]` (`Gfp`), `同[L]`, `指[ψ]/移[f]`, `及/尽`. *(Compiles directly to frozen 7-constructor `daoli-kernel` `wasm32` + `0`-axiom Lean).*
   - **$\mathcal{A}_1$ · Ordered Additive, Counting & Linear-Sheaf (`U2`, `U3`):** `OrderedScale` (`耗/补/储`), `AbelianGroup / Module ℝ` linear-system gluing (`全合`/`抵证`, `#35`), catalytic epoch strides (`步步[k]`, `借复块`, `#33–#34`), and finite pigeonhole/complexity bounds (`CB1–4`).
   - **$\mathcal{A}_2$ · Stochastic, Game & Information-Geometric (`U5`, `U6`):** `FinDist` / `MarkovKernel`, cylinder probability `阶率[K, T]`, supermartingales, hitting times `穿障`, KL divergence `熵`, exponential tilt `倾[π, ℓ, θ]`, topological limits `趋[f, x₀, target]`, and multi-agent game profiles (`众策[Fin n]`, `单偏`, `自复[G]`).
   - **$\mathcal{A}_3$ · Conic & Non-Commutative Operator (`U4`):** `BaseNormSpace`, tensor carriers `合态[A, B]`, `KrausChannel`, partial traces `迹左/迹右`, commutator `易[A, B]`, and prior-indexed adjoint recovery `挽[q, K]` (generalizing `逆[R]` from relations to channels).
   - **$\mathcal{A}_4$ · Immanent Temporal, Freshness & Clock-Race Modality (`U1`, `U2`):** Dynamic necessity `必[R]` ($\mathrm{Box}_R$), open-future reachability `返[P, T]` ($\mathrm{AG\,EF}$), infinitely-often recurrence `屡[P]` ($\mathrm{GF}$), competing-clocks gate `几[τ_obs + τ_sw < min(τ_fail)]`, snapshot freshness `序读` vs `陈读`, and bounded monitor `验[M, T]`.

3. **Axis 3 — Projection Stage, Loss Lattice & 4-Tuple Provenance ($(\pi_{\text{stage}}, \ell, \text{prov})$):**
   - Synthesizes `CGG3`'s `ProjectionStage` (`coordinate`, `subsystem`, `decoherence`, `conditioning`, `macroSummary`), `CGG1`'s `LossTag` (`exact ≤ coarsened ≤ finiteWindow h`), and 4-Tuple `Provenance` (`sourceDynamics, stage, reentryWriteAccess, firewallSort`).
   - Prevents **`SilentNominalization`** (turning a lossy Stage-5 summary into an untyped "noun" that blinds downstream classifiers or hijacks `LiveHandle` routing).

4. **Axis 4 — Stratum Taint, Anti-Laundering Obligations & Dual Firewalls ($(\sigma, \Omega)$):**
   - `Taint` (`Stratum ∈ {S1, S2, S3, U}`, `offers`, `effVars`) joins monotonically alongside `CGG2`'s 6 explicit obligations $\Omega$ (`OBL_QUOTIENT_BLINDNESS`, `OBL_DIAGONAL_INCOMPLETENESS`, `OBL_SELF_REFIT_LOCK`, `OBL_CYCLIC_GAIN_DISSIPATIVITY`, `OBL_FIREWALL1_NO_ETERNAL`, `OBL_FIREWALL2_NO_ENTAILS`).
   - **Firewall 1:** `finiteWindow h` + `验[M, T]` never upgrades to eternal `∀ t` certification.
   - **Firewall 2:** `S5_ORIENTATION` (`生/计/愿`) resides strictly in `MetadataTable` (zero logical `ConstId`), never entailable from $\mathcal{A}_0..\mathcal{A}_4$ even under exact provenance grammar (`CGG3.machiavellian_exact_grammar_witness`).

### 3.2 Two-Stage Compilation Architecture
- **Front-End (4-Channel Tri-Surface `En / Zh / Wen`):** `30` Tier-0 roots + `28` `Class_I` Chinese combinators + `10` `Class_II` binders + `29` `Class_III` scale/temporal markers + `7` `Class_IV` structural/discourse relators & `unmapped_yet` preserved + `显束[...]` dependent-telescope & `合包[...]` meta-bundle elaborator sugar (`U8` in `daoli-elab` / `zh_grammar.py`).
- **Back-End Split:**
  - $\mathcal{A}_0$ (and finite `U2`/`U7` slices) compiles via `CGG1`'s `lowerToUCIC` into the frozen 7-constructor `daoli-kernel` (`wasm32` + `0`-axiom Lean `.dcert` replay).
  - $\mathcal{A}_1..\mathcal{A}_3$ elaborates into Lean 4 host packages (`OperationalSpace`, `ConstructiveSynthesis`, `SymbolicFlow`, `QuantumOperatorLayer`) and returns verified host receipts without bloating the `wasm32` TCB.

---

## 4. Why `CGG v2.0` Is a Checkpoint, Not the Complete Form → North-Star Charter

`CGG v2.0` unifies `CGG1 × CGG2 × CGG3`, but it is still an empirically patched `𝒜₀..𝒜₄` catalog and a static type checker (`Γ ⊢ e`). One of our major repository breakthrough targets—finding the **true complete form of Cognitive Grammar** alongside our parallel tracks (`CB`, `CFP`, Alignment, `生生`), led by **Priority #1: deriving inevitable structure from deep unity beneath the layers**—is codified in [`CGG-NORTH-STAR-OBJECTIVES.md`](CGG-NORTH-STAR-OBJECTIVES.md) ([中文版](CGG-NORTH-STAR-OBJECTIVES.zh.md)).
