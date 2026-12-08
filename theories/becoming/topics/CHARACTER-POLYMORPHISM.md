# Character Polymorphism: Formal Laws, Empirical Extraction & Full-Picture Placement (`CP1`)

[Home](../../../README.md) · [中文](CHARACTER-POLYMORPHISM.zh.md) · [Formal Kernel](../KERNEL.md) · [Wisdom Kernel](../daoli/WISDOM-KERNEL.md) · [Daoli Rosetta](../daoli/DAOLI-ROSETTA.md) · [Boundary Calculus](BOUNDARY-CALCULUS-AND-WORDS.md) · [The Way](../../../THEWAY.md)

*5 December 2026 (`CP1` Milestone 3 — Full-Picture Placement & Cross-Session Synthesis).*

> **Core Discovery:** Chinese character polysemy is not merely surface ambiguity to be eliminated by a giant one-sense-one-glyph dictionary. Beneath surface multi-sense reuse sit two mathematically distinct regimes: **lawful operator $\perp$ domain polymorphism** (`通、理、生、打、开、合、道`), where a single glyph carries an invariant structural operator across carrier domains while context supplies the domain coordinate, and **accidental homonymy / script merger** (`花、白、干、别`), where unrelated senses share a surface code without a commuting operator. Whenever co-mapped senses occupy disjoint contextual fibers (`FiberContextDisjoint`), contextual decoding incurs zero residual rate ($H(M \mid S, C) = 0$) and polymorphic factorization achieves strict $O(k) \to O(1)$ description-length compression—seating real natural-language vocabularies strictly inside the **Pareto sweet spot** (`1 < 2 < 4`) between destructive one-glyph collapse and unaffordable one-sense-one-glyph explosion.

> **Verification & Evidence Status (Rule 1 & Rule 2):**
> - **Stratum 1 (Lean 4 formal modules):** Verified and built in [`CharacterPolymorphism.Core`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism/Core.lean) (`32` theorem constants, `0` authored axioms `[]`, `Init` + `Becoming.*` + `GenerativeViability.Core`, zero Mathlib), [`CharacterPolymorphism.InformationBounds`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism/InformationBounds.lean) (`28` theorem constants, Mathlib + `ProbabilityCore.RelativeEntropyDPI`, standard axioms `[Classical.choice, Quot.sound, propext]` only), and root [`CharacterPolymorphism.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism.lean) (`7` authored theorems including `character_polymorphism_master_synthesis`). Live `lake +leanprover/lean4:v4.30.0-rc2 build CharacterPolymorphism` (`3457` jobs, `0` errors, `0` warnings, `0` `sorry`), hardened `-O`-safe [`check_character_polymorphism.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/check_character_polymorphism.py) `--with-tampers` (`12/12` tamper tests passed, `67` authored theorems / `166` authored declarations), and `--check-only` have **passed**, producing [`character-polymorphism-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/character-polymorphism-verification.json) (`status: "passed"`, `tampers_checked: true`; Gate 2, Gate 3a, Gate 3b, Gate 4 compliant).
> - **Stratum 2 (Empirical corpus pipeline):** Executed and verified offline under pure Python `3.11.2` stdlib (`-B -O`, `seed=20261205`, zero network, `12/12` unit tests passing, `--check` exit `0`) over `685` local documents (`4,037,074` CJK characters across 5 domains, `265` target + `24` `如` probe + `10` failure-boundary verbatim passages).
> - **Cross-session convergence:** Prepared without touching global hotspots or frozen kernel files, targeting **Wave D** convergence alongside `NDB1` after Wave A (`LU1`) and Wave C (`SK1`) land on `main`.

---

## 1. Core Discovery & Question: Why Character Polymorphism Matters to *Seeing the Way*

*Seeing the Way* (`见道`) models bounded minds reasoning and coordinating *within* one interconnected causal flow. Every finite language—human natural language, Classical Chinese (`文言简铭`), or neural token representations in AI—faces an unavoidable compression dilemma:

1. **Overly coarse collapse (1-glyph / under-resolved summary):** Merging distinct senses that co-occur in the same context destroys deterministic decoding and forces strictly positive residual uncertainty ($H(M \mid S, C) > 0$).
2. **Overly fine explosion (1-sense-1-glyph flat lexicon):** Assigning a brand-new symbol to every `(operator, domain)` pair drives lexicon upkeep past finite cognitive and interface headroom.
3. **Structured polymorphism (the Pareto sweet spot):** Letting one surface glyph carry an invariant structural operator (`Op`) while surrounding context supplies the carrier domain (`Dom`) compresses operator specification from $O(k)$ to $O(1)$ across $k \ge 2$ domains *without* losing fiber separability.

To separate genuine polymorphism from superficial ambiguity, `CP1` evaluates three distinct lexical strata:

| Lexical Regime | Target Glyphs | Structural Signature | Decodable in Context? (Law 1) | Sound Cross-Domain Operator Transfer? (Law 2) |
|---|---|---|---|---|
| **True Polymorphic Operators** (`Operator ⊥ Domain`) | `通、理、生、打、开、合、道` | One invariant relational/process operator applied across physical, cognitive, social, and formal domains | **Yes** (`FiberContextDisjoint`, $H(M \mid S, C) = 0$) | **Yes** (`operator_transfer_sound`, shared low-rank SVD-32 & parallel-shift direction) |
| **Accidental Homonyms / Script Mergers** | `花、白、干、别` | Unrelated etymons or Simplified script mergers (`干/乾/幹`) sharing a surface glyph | **Yes** (when contexts separate domains; Law 1 symmetry) | **No** (`false_isomorphism_breaks_transfer`; homonym separation breaks transfer) |
| **`v2.5.0` Rule 2 Probe (`unmapped_yet`)** | `如` | Structural likeness (`如同`), exemplification (`例如`), and conditional framing; marked `unmapped_yet` (`依然未知`) in [`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json), never "deadwood" | **Yes** (highest empirical 5F CV accuracy `0.833` across `32,704` hits) | **Strong structured alignment** (`parallel_shift_alignment = 0.1307`, $\tilde{\rho}_{1,\text{SVD32}} = 0.2580$) |

---

## 2. Architecture Placement: 3 Strata + 2 Firewalls + 1 Orthogonal Plane

| Architectural Seat | Formal Anchor (`CharacterPolymorphism`) | Empirical / Engineering Artifact (`experiments/character-polymorphism/`) | Role in *Seeing the Way* |
|---|---|---|---|
| **Stratum 1 — Formal Kernel** | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism/Core.lean) (`0` axioms, `32` thms), [`InformationBounds.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism/InformationBounds.lean) (Std 3, `28` thms), [`CharacterPolymorphism.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism.lean) (`7` thms) | [`check_character_polymorphism.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/check_character_polymorphism.py), [`test_character_polymorphism_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/test_character_polymorphism_tampers.py), [`character-polymorphism-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/character-polymorphism-verification.json) | Machine-checked (`3457` Lake jobs, `67` authored theorems / `166` declarations, `12/12` tampers) laws of contextual decoding, Slepian–Wolf rate, `Operator ⊥ Domain` compression/transfer, Pareto sweet spot, and four failure boundaries |
| **Firewall 1 — Rule 2 Correspondence** | `StreamDisambiguated`, `finite_context_prefix_cannot_certify_disambiguation`, `context_underdetermination_firewall1_join` | `FB05`–`FB10`, window ablation ($w \in \{1,2,5,10\}$), `干/乾/幹` merger ablation, `unmapped_yet` (`打/花/如`), sparse-PPMI negative findings & frequency confounder check | Finite passing prefixes never certify eternal disambiguation; zero/sparse corpus hits mean `unmapped_yet` (`依然未知`), never deadwood |
| **Stratum 2 — Empirical & Alignment** | `operator_transfer_sound` vs. `accidental_homonym_decodable_yet_breaks_transfer` | [`corpus_loader.py`](../../../experiments/character-polymorphism/corpus_loader.py), [`sense_annotations.json`](../../../experiments/character-polymorphism/sense_annotations.json), [`extract_polysemy.py`](../../../experiments/character-polymorphism/extract_polysemy.py), [`test_character_polymorphism.py`](../../../experiments/character-polymorphism/test_character_polymorphism.py), [`polysemy_empirical_results.json`](../../../experiments/character-polymorphism/results/polysemy_empirical_results.json), [`SUMMARY.md`](../../../experiments/character-polymorphism/results/SUMMARY.md) | Empirical test of Law 1 symmetry and Law 2 separation on `4.02M` CJK chars; distinguishes valid AI cross-domain representation reuse from homonym false isomorphism |
| **Firewall 2 — Evaluative Independence** | `LexicalEncodingDynamics`, `LexicalDisjointLaw`, `lexical_law_not_entails_normative_target`, `polysemy_firewall2_not_entails_evaluative_order` | Structural boundary enforced against `ParamIndep.cannot_entail` & `EvaluativeIndependence` | Clean disambiguation ($H(M \mid S, C)=0$) and optimal compression never entail Stratum-3 ethical care or open-future commitments |
| **Stratum 3 — Open Normative Offer (`生生`)** | Zero `lean_anchors` (schema-locked); structural contrast via `controlled_superposition_vs_accidental_collision_separation` | `FB01` (`道可道，非常道`), `FB02`, `FB03` (Wang Yangming), `FB04` (Zhuangzi `吾生也有涯`) | Poetry and Classical wisdom hold controlled multi-sense resonance open (`4 < 7`) without sealing language into a closed dictionary ([`THEWAY.md`](../../../THEWAY.md)) |
| **Orthogonal Plane — Mapping `道理` / Cross-Session** | Joins `Becoming.Kernel.Modal`, `FiniteCounting`, `GenerativeViability`, `ProbabilityCore.RelativeEntropyDPI`, `SeeingTheWay.Glyphs.«穿透明律»` | [`NEON-LOG.md`](../../../experiments/character-polymorphism/NEON-LOG.md) | Aligns `K1/K3/K5/K6`, `a3092101` (`v2.5.0`), `CGG4/7`, `BC1`, `LU1`, and `NDB1` for Wave D convergence |

---

## 3. Stratum 1 — Formal Mathematical Kernel (`CharacterPolymorphism`)

`CharacterPolymorphism` is split cleanly across two dependency tiers plus one root synthesis module, respecting the repo-wide single `lakefile.toml` policy (no standalone `lakefile.toml`, zero edits to frozen kernel directories).

### 3.1 Module A: `CharacterPolymorphism.Core` (`0` Authored Axioms `[]`, Zero Mathlib)

Imports **only** `Becoming.Kernel.Modal`, `Becoming.Kernel.FiniteCounting`, `Becoming.PremiseRecognition`, `Becoming.EvaluativeIndependence`, and `GenerativeViability.Core` (`0` authored axioms `[]`, `0` Mathlib imports, `0` `sorry`, `0` warnings).

#### Law 1A — Contextual Side-Information Decoding & Confusability Lower Bounds

| Declaration | Exact Role & Kernel Join |
|---|---|
| `FiberContextDisjoint q Valid` | Core predicate: $\forall m_1, m_2, c,\; q(m_1) = q(m_2) \to \mathrm{Valid}(m_1, c) \to \mathrm{Valid}(m_2, c) \to m_1 = m_2$. |
| `ContextualDecodeExact D q Valid` | Deterministic decoder completeness: $\forall m, c,\; \mathrm{Valid}(m, c) \to D(q(m), c) = \mathrm{some}\;m$. |
| `exactSummary_sense_join` | Direct join to `Becoming.Kernel.Modal.exactSummary_iff_fibers` via `senseLive Valid` and `charContextSummary q`: `ExactSummary (senseLive Valid) (charContextSummary q)` holds iff every co-mapped pair at shared context satisfies `ContextEq` (equivalently `(Valid m₁ c ↔ Valid m₂ c) ∧ (Valid m₁ c → m₁ = m₂)`). |
| `exactSummary_implies_fiberContextDisjoint` | Any exact `senseLive` summary implies `FiberContextDisjoint q Valid`. |
| `contextualDecodeExact_implies_fiberContextDisjoint` | Any exact contextual decoder forces `FiberContextDisjoint`, proved directly via `Becoming.Kernel.Modal.judge_alike_on`. |
| `decodeList` & `decodeList_exact_iff_fiber_disjoint` | Executable finite-inventory decoder (`List.find?`) with exact biconditional: `decodeList` recovers every valid listed sense iff co-mapped valid listed senses never share a context. |
| `PolysemyConf`, `ProperPolysemyColoring`, `PairwiseConfusable` | Contextual confusability graph definitions (`m₁ = m₂ ∨ ∃ c, Valid m₁ c ∧ Valid m₂ c`) and pairwise-confusable sense cliques. |
| `confusability_coloring_iff_disjoint` | `ProperPolysemyColoring q Valid ↔ FiberContextDisjoint q Valid`. |
| `confusable_clique_inventory_lower_bound` | Every duplicate-free pairwise-confusable sense clique mapped into `charAlphabet` under `FiberContextDisjoint` forces `clique.length ≤ charAlphabet.length`, proved directly via `Becoming.Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep` with `0` axioms and no decidable-equality premise on `M`. |

#### Law 2A — Operator $\perp$ Domain Factorization, Compression, Transfer & Pareto Sweet Spot

| Declaration | Exact Role & Kernel Join |
|---|---|
| `OpDomSense Op Dom`, `HomonymTable`, `polyDescLen`, `homonymDescLen` | Orthogonal sense product `Op × Dom` (`polyDescLen := opCost + domCost`) vs. unfactored homonym table (`homonymDescLen := k * opCost + domCost`). |
| `poly_compression_strict_saving` | For any $k \ge 2$ domains and $0 < \mathrm{opCost}$, `polyDescLen opCost domCost < homonymDescLen k opCost domCost` ($O(k) \to O(1)$ strict saving). |
| `OperatorAction`, `FactorsThroughOp`, `decodePoly`, `CrossDomainTransfer` | Domain-indexed operator semantics `apply : Op → Dom → Out`, factored encoding `q (o, d) = encodeOp o`, and factored decoder `decodePoly decodeOp domOf`. |
| `operator_transfer_sound` | Whenever `FactorsThroughOp q encodeOp` and `decodeOp (encodeOp o) = some o`, `decodePoly` satisfies `CrossDomainTransfer`—transferring any observed `(o, d₁)` losslessly to any target domain `d₂` while preserving `OperatorAction`. |
| `CharSystem`, `polysemy_pareto_sweet_spot_sandwich` | Directly invokes `GenerativeViability.boundary_sweet_spot_sandwich`: if coarse partition `O_coarse` fails disambiguation headroom and fine 1-to-1 partition `O_fine` fails monotone inventory upkeep (`R_max < floor + inventoryDraw O_fine`), any viable refining partition `O_star` sits strictly in the interior: `classCount O_coarse < classCount O_star < classCount O_fine`. |
| `SweetSpotWitnessSummary`, `polysemy_sweet_spot_witness` | Constructive non-vacuity witness over `fourSenseList` (`2` operators × `2` domains) at `floor = 0, R_max = 6`: `partCoarse` (1 glyph) fails disambiguation (`7 > 6`), `partFine` (4 glyphs) fails upkeep (`8 > 6`), and polymorphic `partPolyStar` (2 operator-indexed glyphs) is viable (`5 ≤ 6`) strictly inside `1 < 2 < 4`. |

#### Failure Boundaries in `Core` (`0` Axioms `[]`)

| Failure Boundary | Exact Declarations | Proved Obstruction / Separation |
|---|---|---|
| **FB1 · Fiber Collision** | `collision_refutes_deterministic_decoder`, `collision_refutes_closed_cert` | Co-mapped distinct senses sharing a valid context refute *every* deterministic decoder (`merged_refutes_judge`) and refute simultaneous soundness and completeness of *every* `(q, c)`-summary-closed certificate (`Becoming.Kernel.Modal.agree_refutes_closed_cert`). |
| **FB2 · Context Under-Determination & Firewall 1** | `context_underdetermination_breaks_decoding`, `StreamDisambiguated`, `finite_context_prefix_cannot_certify_disambiguation`, `context_underdetermination_firewall1_join` | Any observable context projection $\pi_C : C_{\text{full}} \to C_{\text{obs}}$ merging contexts of co-mapped senses breaks every $\pi_C$-measurable decoder; finite passing context prefixes yield verdict `.u` (never `.t`) and never certify eternal `StreamDisambiguated` (`Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`). |
| **FB3 · False Isomorphism & Firewall 2** | `RespectsTransfer`, `false_isomorphism_breaks_transfer`, `accidental_homonym_decodable_yet_breaks_transfer`, `LexicalEncodingDynamics`, `LexicalDisjointLaw`, `lexical_law_not_entails_normative_target`, `polysemy_firewall2_not_entails_evaluative_order` | Co-mapping distinct operators refutes `RespectsTransfer`; `accidentalHomonymTable` satisfies Law 1 (`FiberContextDisjoint`) **yet** refutes Law 2 cross-domain transfer; parameter-independent `LexicalDisjointLaw` never entails Stratum-3 normative targets (`ParamIndep.cannot_entail`, `EvaluativeIndependence.bothSupported_preference_not_entails`). |
| **FB4 · Controlled Superposition vs. Collision** | `MultiSenseUtility`, `CollisionLosesUtility`, `ControlledSuperpositionGain`, `collision_loses_utility`, `classicalSuperpositionModel`, `controlled_superposition_vs_accidental_collision_separation` | Separates intentional poetic/classical multi-sense superposition (`c_poem = true`, utility `7 > 4` over single-sense readings) from accidental operational collision (`c_ops = false`, utility `1 < 4` with impossible deterministic decoding). |

---

### 3.2 Module B: `CharacterPolymorphism.InformationBounds` (Mathlib + `ProbabilityCore.RelativeEntropyDPI`, Standard Axioms Only)

Imports `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Tactic`, `ProbabilityCore.RelativeEntropyDPI`, and `CharacterPolymorphism.Core` (standard axioms `[propext, Classical.choice, Quot.sound]` only).

- **Definitions:** `shannonEntropy`, `condEntropy` ($H(M \mid C)$), `condEntropyGivenChar` ($H(M \mid S, C)$), `mutualInfo` ($I(M; C) = D_{\mathrm{KL}}(p \mathbin{\|} p_M \otimes p_C)$), `activeFiber`, and `maxFiberCard`.
- **Law 1B — Slepian–Wolf Conditioning & Relative-Entropy DPI:**
  - `condEntropy_nonneg`: $0 \le H(M \mid S, C)$.
  - `shannonEntropy_sub_condEntropy_eq_mutualInfo`: $H(M) - H(M \mid C) = I(M; C)$.
  - `mutualInfo_nonneg` & `condEntropy_le_marginal`: $0 \le I(M; C)$ and $H(M \mid C) \le H(M)$ via `ProbabilityCore.klDiv_nonneg`.
  - `condEntropy_given_char_le`: $H(M \mid S, C) \le H(M \mid C)$.
  - `mutualInfo_char_le_sense`: $I(S; C) \le I(M; C)$, directly invoking `ProbabilityCore.RelativeEntropyDPI.divergence_push_le`.
  - `slepian_wolf_zero_rate_iff_fiber_disjoint` & `slepian_wolf_zero_rate_iff_core_fiber_disjoint`: exact biconditional $H(M \mid S, C) = 0 \iff \text{Core.FiberContextDisjoint } q\;(\text{positive-mass support})$.
  - `slepian_wolf_fiber_rate_bound`: $H(M \mid S, C) \le \log(\mathrm{maxFiberCard})$ together with $H(M) - H(M \mid C) = I(M; C) \ge 0$.
- **Collision Positivity & Law 2B Orthogonal Additivity:**
  - `collision_implies_pos_condEntropy`: any positive-mass fiber collision forces strictly positive residual uncertainty $0 < H(M \mid S, C)$.
  - `binary_collision_pos_entropy_witness`: concrete equiprobable binary collision yielding $H(M \mid S, C) = \log 2 > 0$.
  - `orthogonal_factorization_entropy_additivity`: for independent product distributions $p(o, d) = p_O(o) p_D(d)$, joint entropy splits additively, $H(Op, Dom) = H(Op) + H(Dom)$, and when the surface glyph encodes `Op` while context carries `Dom`, $H(M \mid S, C) = 0$.

### 3.3 Root Module: `CharacterPolymorphism.lean` & Verifier Gates

[`CharacterPolymorphism.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism.lean) packages `MasterSynthesisWitness` and proves `character_polymorphism_master_synthesis`, joining the Pareto sweet-spot witness (`1 < 2 < 4`), strict $O(k) \to O(1)$ compression, accidental-homonym separation, binary collision entropy ($\log 2 > 0$), Firewall 2 evaluative independence, controlled superposition gap, the Slepian–Wolf rate bound and zero-rate biconditional, and orthogonal entropy additivity into a single structured theorem (free of bare tuple conjunctions).

[`check_character_polymorphism.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/check_character_polymorphism.py) enforces Gate 2 (zero unused `_h...` premises), Gate 3a (no hollow Firewall-2 signatures), Gate 3b (no bare $n \ge 4$ tuple-conjunction proofs), Gate 4 (substantive `SCOPE >= 80` + explicit Rule 2 limitation walls), zero local-home path leaks, zero forbidden tokens/market words, transitive BFS import audit forbidding Mathlib in `Core`, and kernel `collectAxioms` checks. Live `lake +leanprover/lean4:v4.30.0-rc2 build CharacterPolymorphism` (`3457` jobs, `0` errors, `0` warnings, `0` `sorry`), `--with-tampers` (`12/12` tamper tests passed), and `--check-only` have all **passed**, recording [`character-polymorphism-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/character-polymorphism-verification.json) (`status: "passed"`, `tampers_checked: true`, `67` authored theorems / `166` authored declarations: `Core` `32` theorem constants with `0` axioms `[]`, `InformationBounds` `28` theorem constants with `[Classical.choice, Quot.sound, propext]`, `CharacterPolymorphism` `7` authored theorems).

---

## 4. Firewall 1 — Rule 2 Empirical Correspondence (`PremiseRecognition` & Corpus Walls)

The Lean theorems of Stratum 1 hold for *any* system satisfying their premises, but no theorem certifies that a real Chinese corpus or neural model satisfies `FiberContextDisjoint` or exact `Operator × Domain` independence. Formally, `finite_context_prefix_cannot_certify_disambiguation` and `context_underdetermination_firewall1_join` join context under-determination directly to `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`: finite passing prefixes produce `.u` (undecided), never `.t` (eternally certified).

Empirical execution in M2 ([`polysemy_empirical_results.json`](../../../experiments/character-polymorphism/results/polysemy_empirical_results.json), [`SUMMARY.md`](../../../experiments/character-polymorphism/results/SUMMARY.md)) deliberately preserves every boundary wall and negative/borderline result upfront:

1. **Context under-determination & window ablation ($w \in \{1, 2, 5, 10\}$):**
   - Across all 11 targets, narrow lexical-compound windows (`w=1`: mean 5F acc `0.6756`; `w=2`: `0.6712`) slightly outperform wider bag-of-character windows (`w=5`: `0.6414`; `w=10`: `0.6229`) because compound-anchored Chinese disambiguation is concentrated in immediate `L1/R1` neighbors while wider windows in terse Classical prose dilute signal with register background.
   - Yet narrow truncation genuinely triggers Failure Boundary 2 on symmetric frames: in **`FB08_truncated_context_open_close`** (`外之物：如此花樹在深山中自开自落，於我心亦何相關？`), `w=1` sees only `自_自`, under-determining botanical blooming vs. spatial unsealing until the wider clause supplies `花樹`.
2. **Traditional/Simplified script-merger ablation (`干` / `乾` / `幹`):**
   - Canonical merged `干` (`1,768` hits, `m=5`, $\tilde{\rho}_1 = 0.0444$) hides severe register skew when split back into its raw script forms: raw `干` (`698`, `m=5`, $\tilde{\rho}_1 = 0.0444$), raw `乾` (`883`, `m=4`, $\tilde{\rho}_1 = 0.0367$, `vernacular_dialogue = 0` → `unmapped_yet`), and raw `幹` (`187`, `m=3`, $\tilde{\rho}_1 = 0.0290$, `modern_formal_alignment = 0` & `vernacular_dialogue = 0` → `unmapped_yet`).
   - Verbatim collision passages **`FB05_simplified_merger_gan_qian`** (`大哉干元，萬物資始，乃統天。`) and **`FB06_simplified_merger_gan_trunk`** (`貞者，事之干也。`) document direct Simplified-script merging of unrelated Classical etymons (`乾` and `幹`) inside the same *Yijing* treatise.
3. **Rule 2 sparse / zero-hit `unmapped_yet` (`依然未知`) strata (`min_domain_count = 5`, never deadwood):**
   - Following Ren's 5 December Rule 2 anchor ([no dead characters](../../../sources/15-codex-theory-conversations/2026-12-05-no-dead-characters-still-unknown.md)), zero or sub-threshold counts are recorded explicitly as `unmapped_yet`, never treated as "deadwood" or extrapolated to 1-token centroids:
     - `打`: `classical_medicine_history = 0`, `classical_poetry_lit = 1` (`m=3` eligible domains).
     - `花`: `vernacular_dialogue = 1` (`m=4` eligible domains).
4. **Empirical probe of `如` (`daoli-glyph-dag.json` `v2.5.0 unmapped_yet`):**
   - Across our local corpus, `如` occurs **`32,725`** times across all 5 domains (`m=5`), achieving the highest Prediction 1 5-fold CV accuracy (`0.833` vs. null `0.325`; $\hat{H}_{\text{norm}} = 0.817$ vs. null `0.907`), `parallel_shift_alignment = 0.1297`, $\tilde{\rho}_{1,\text{SVD32}} = 0.2525$, and unprojected $\tilde{\rho}_1 = 0.0498$ (null `0.0297`), grounded in **`FB09_unmapped_yet_ru_simile_cond`** (`如是我聞：`) and **`FB10_unmapped_yet_ru_rutong`** (`经验接触与对齐护轨器）的落地——把如同素数一样本来就在那里的延续、盲区、暗耗`). This empirically corroborates `v2.5.0`'s refusal to treat `如` as deadwood.
5. **Honest sparse-PPMI negative/borderline results & frequency-confounder audit:**
   - Unprojected `1,200`-dimensional sparse PPMI metrics do **not** reach $p < 0.05$ at $n=7$ vs. $n=4$: $\tilde{\rho}_1$ ($p = 0.1061$), excess $\tilde{\rho}_1$ over null ($p = 0.1606$), mean pairwise cosine ($p = 0.2182$), and LODO transfer cosine ($p = 0.3030$), because 2,000+ years of register shift (`於/之/也` vs. `的/与/通过`) make raw sparse collocates nearly orthogonal across eras.
   - Across all 11 targets, Spearman correlation with `log(corpus_count)` is `+0.8727` for `parallel_shift_alignment` and `+0.5273` for `rho_tilde_1_svd32` (logged openly as a partial estimation-variance confounder). **Critical sensitivity control:** restricting to the matched-frequency `m=5` subset (`count >= 1,500`, `poly6` `{通,理,生,开,合,道}` vs. `hom3` `{白,干,别}`) preserves rank separation on **both** `rho_tilde_1_svd32` (`0.2808` vs. `0.2108`, exact permutation $p = 0.0238$, $U = 17/18$, $r = +0.889$) and `parallel_shift_alignment` (`0.1061` vs. `0.0514`, exact permutation $p = 1/84 = 0.0119$, $U = 18/18$, $r = +1.000$). Moreover, low-frequency polymorphic `打` (`251` hits) beats every homonym on `rho_tilde_1_svd32` (`0.3164` vs. max homonym `0.2385`).

---

## 5. Stratum 2 — Empirical Extraction & Alignment Engineering

### 5.1 Reproducible Stdlib Pipeline (`experiments/character-polymorphism/`)

| Artifact | Role | Verification Status |
|---|---|---|
| [`corpus_loader.py`](../../../experiments/character-polymorphism/corpus_loader.py) | Loads `685` local docs (`4,037,074` CJK chars) across 5 domains; cleans MediaWiki markup and CSS noise; handles dual-script mapping (`開→开`, `別→别`, `{乾,幹}→干`) | Pure Python `3.11.2` stdlib (`-B -O`), zero network |
| [`sense_annotations.json`](../../../experiments/character-polymorphism/sense_annotations.json) | `265` grounded instances across 11 target glyphs + `24` `如` probe instances + `10` failure-boundary passages (`299` verbatim passages total) | 100% machine-verified substrings of cited local corpus files |
| [`extract_polysemy.py`](../../../experiments/character-polymorphism/extract_polysemy.py) | Unsupervised IDF + Gram SVD (`dim=32`), Prediction 1 (5F/LOO CV, spherical k-means $\hat{H}$, shuffled null, $w \in \{1,2,5,10\}$), Prediction 2 ($\rho_1$, $\tilde{\rho}_1$, SVD-32 $\tilde{\rho}_1$, pairwise/LODO cosine, parallel-shift alignment, domain/frequency-matched null), exact $\binom{11}{4}=330$ permutation & MWU tests | `--seed 20261205 --check` **EXIT 0** |
| [`test_character_polymorphism.py`](../../../experiments/character-polymorphism/test_character_polymorphism.py) | End-to-end `-B -O` test suite (zero bare `assert`s): verbatim grounding, zero leakage, dual-script ablation, `unmapped_yet` hygiene, schema & determinism | **12/12 tests OK (EXIT 0)** |
| [`results/polysemy_empirical_results.json`](../../../experiments/character-polymorphism/results/polysemy_empirical_results.json) & [`results/SUMMARY.md`](../../../experiments/character-polymorphism/results/SUMMARY.md) | Frozen empirical outputs (`schema: character-polymorphism-empirical/1`) and summary tables | Verified consistent by `--check` |

### 5.2 Empirical Findings: Prediction 1 (Law 1 Symmetry) & Prediction 2 (Law 2 Separation)

Exact enumeration over all $\binom{11}{4} = 330$ splits comparing Polymorphic operators ($n=7$: `通、理、生、打、开、合、道`) against Accidental Homonyms ($n=4$: `花、白、干、别`):

| Test / Metric | Poly Mean ($n=7$) | Hom Mean ($n=4$) | Exact Perm $p$ (1-sided / 2-sided) | MWU $U$ / 28 ($r$) | Structural Verdict |
|---|---:|---:|---:|---:|---|
| **P1 · `cv5_accuracy`** (Law 1 symmetry) | `0.6607` | `0.6596` | `0.4848` / `1.0000` | `17.0` (`+0.214`) | **Law 1 confirmed:** both groups disambiguate well above null (`0.271`–`0.349`) with no group split |
| **P1 · `loo_accuracy`** | `0.6607` | `0.6800` | `0.7121` / `0.6091` | `12.0` (`-0.143`) | Consistent with Law 1 symmetry |
| **P2 · `rho_tilde_1_svd32`** (Jacobi SVD-32) | **`0.2859`** | `0.1679` | **`0.0061` / `0.0061`** | **`27.0` (`+0.929`)** | **Strong Law 2 separation** (`2/330` exact; holds at $p=0.0238$ in matched-freq `m=5` control) |
| **P2 · `parallel_shift_alignment`** | **`0.0982`** | `0.0433` | **`0.0091` / `0.0091`** | **`26.0` (`+0.857`)** | **Strong Law 2 separation** (`3/330` exact; holds at $p=0.0119$ in matched-freq `m=5` control; Spearman `+0.8727` freq confounder noted) |
| **P2 · `rho_tilde_1`** (unprojected sparse PPMI) | `0.0483` | `0.0366` | `0.1061` / `0.1788` | `17.0` (`+0.214`) | Honest negative/borderline ($p \ge 0.05$) |
| **P2 · `mean_pairwise_cosine`** (sparse) | `0.0371` | `0.0318` | `0.2182` / `0.4303` | `16.0` (`+0.143`) | Honest negative ($p \ge 0.05$) |
| **P2 · `lodo_transfer_cosine`** (sparse) | `0.0674` | `0.0599` | `0.3030` / `0.5636` | `14.0` (`0.000`) | Honest negative ($p \ge 0.05$) |

### 5.3 AI Alignment Significance: Valid Representation Reuse vs. Homonym False Isomorphism

In AI alignment and mechanistic interpretability, shared internal directions and reusable alignment abstractions (e.g., applying a safety constraint learned in one domain to another) depend on the exact distinction between **Law 1** and **Law 2**:

- **Valid cross-domain transfer (`operator_transfer_sound`):** When a token, feature, or guardrail represents an invariant operator `Op` orthogonal to carrier domain `Dom`, conditioning on a new domain context transfers policy semantics cleanly with $O(1)$ specification cost.
- **False isomorphism / homonym mis-transfer (`accidental_homonym_decodable_yet_breaks_transfer`, `FB07` `白马非马`):** A surface symbol or proxy feature can achieve high in-domain decoding accuracy (satisfying Law 1) while colliding unrelated operators across domains (violating Law 2). Treating surface token overlap as an invariant operator causes silent cross-domain alignment failure—the linguistic counterpart of proxy capture and quotient blindness.

---

## 6. Firewall 2 — Evaluative Independence (`ParamIndep` / `not_entails`)

Purely structural, distributional, or information-theoretic properties of a language never derive an "ought":

- **`LexicalEncodingDynamics` & `LexicalDisjointLaw`:** Bundle encoding `q : M → S` and contextual validity `Valid : M → C → Prop` independently of any evaluative parameter `v : V`.
- **`lexical_law_not_entails_normative_target`:** Directly invokes `Becoming.Kernel.Modal.ParamIndep.cannot_entail` to prove that any parameter-independent lexical law holding on a witness `(d, v)` never entails a normative target `Target : V → Prop` admitting a counter-parameter `v₀` with `¬ Target v₀`.
- **`polysemy_firewall2_not_entails_evaluative_order`:** Directly joins `LexicalDisjointLaw polysemyLexicalWitness` to `Becoming.EvaluativeIndependence.bothSupported_preference_not_entails`: even when fiber-context disjointness holds losslessly alongside `StrictOrder` and `StrictParetoMonotone`, it never entails preferring `BothSupported` profiles over collapsed profiles.

---

## 7. Stratum 3 — Open Normative Offer (`生生` / `THEWAY.md`)

> *Schema lock:* Stratum-3 commitments carry **zero `lean_anchors`** in `wisdom-ir.json`; ethical orientation stands openly beside dynamics, never smuggled in as a theorem.

Why does Classical Chinese wisdom refuse to collapse language into a rigid one-sense-one-glyph engineering table? [`THEWAY.md`](../../../THEWAY.md) names the generative horizon:

> 万物相异而相成，相成而复生其异。和非归一，异非相离。生其所未生，而不绝其所由生。  
> *Things differ and thereby form one another; through forming one another, new differences arise. Harmony is not sameness; difference is not separation. Let what has not yet come into being arise, without severing that from which becoming arises.*

Our verbatim Failure Boundary 4 passages—**`FB01_classical_superposition_daokedao`** (`道可道，非常道`), **`FB02_classical_superposition_heshanggong`** (`〈谓经术政教之道也。〉`), **`FB03_poetic_philosophical_flower_mind`** (Wang Yangming's Nanzhen rock-flower dialogue coupling botanical blossom with phenomenological appearing), and **`FB04_classical_life_boundary_zhuangzi`** (`吾生也有涯，而知也无涯`, coupling biological lifespan with ongoing vital unfolding)—show how living philosophy and poetry deliberately operate in the regime formalized by `controlled_superposition_vs_accidental_collision_separation` (`4 < 7` vs. `1 < 4`): preserving controlled multi-sense resonance so new becoming stays open, rather than sealing language into a closed final dictionary.

---

## 8. Orthogonal Plane & Cross-Session Alignment

In the Orthogonal Translation Plane (`WISDOM-KERNEL.md` / `DAOLI-ROSETTA.md`), `CP1` strictly obeys the three-tier authority order (**Tier 1** verified Lean signature $\succ$ **Tier 2** controlled EN/ZH $\succ$ **Tier 3** non-canonical Classical Chinese mnemonic) and joins six active project threads:

1. **`WISDOM-KERNEL.md`, `DAOLI-ROSETTA.md`, & `SeeingTheWay.Glyphs.«穿透明律»`:**
   - `exactSummary_sense_join` mirrors [`SeeingTheWay.Glyphs.«穿透明律»`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/seeing-the-way/SeeingTheWay/Glyphs.lean) (`通[q, L] ↔ ∀ s t, q s = q t → 同[L] s t`, i.e. `Becoming.Kernel.Modal.exactSummary_iff_fibers`).
   - Across the compiled kernel slots, `CP1` instantiates **`K1`** (quotient blindness: `agree_refutes_closed_cert`, `exactSummary_iff_fibers`), **`K3`** (`GenerativeViability.boundary_sweet_spot_sandwich`), **`K5`** (finite counting lower bounds: `card_lower_bound_of_pairwise_sep`), and **`K6`** (`ProbabilityCore.RelativeEntropyDPI.divergence_push_le`).
2. **`a3092101` (`daoli-glyph-dag.json` `v2.5.0`, commits `4acbaf003f` / `372db45a88`):**
   - Directly aligns with `v2.5.0`'s stratified `54`-character `lexical_substrate` containing `"unmapped_yet": "如"` ([`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json)), supplying `32,725` grounded occurrences confirming that `如`/`如同`/`例如` carries strong context-governed operator regularity rather than deadwood.
3. **`CGG4` ([`PluralClassicalGrammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Empirical/PluralClassicalGrammar.lean)) & `CGG7` (`FormalChineseContract`):**
   - `CGG4` proves that context-free single-mapping glyph absolutism is inconsistent across Classical traditions (`single_mapping_inconsistent_across_traditions`, `ruo_single_mapping_inconsistent`), whereas `(Tradition, CoreGlyph) → ClassicalSense` restores soundness (`context_indexed_gloss_sound`) alongside classical combinators (`RolePred`, `GfpRedup`, `Putative`, `DistCross`).
   - `CP1` supplies the general information-theoretic (Slepian–Wolf), compositional (`Operator × Domain`), and Pareto sweet-spot laws explaining *why* context-indexed polymorphism is mathematically optimal rather than a historical defect.
4. **`BC1` ([`BOUNDARY-CALCULUS-AND-WORDS.md`](BOUNDARY-CALCULUS-AND-WORDS.md), `BoundaryCalculusCore`):**
   - `BC1` maps 65 high-level affective/relational words onto 6 boundary layers × 12 primitive boundary operations and uses `agree_refutes_closed_cert` to prove `reserve_only_checker_blind_to_higher_order_collapse`.
   - `CP1` establishes the corresponding lexical-substrate principle: single glyphs safely carry invariant operators across domains (`Operator × Domain`) precisely when fiber-context disjointness holds, whereas surface-only checkers go blind whenever fibers collide (`collision_refutes_closed_cert`).
5. **`LU1` (`DaoliGrammar` Single-`lakefile.toml` Unification):**
   - `CP1` strictly complies with `LU1`'s repo-wide single root `lakefile.toml` enforcement (zero standalone `lakefile.toml`, zero unregistered experiment Lean islands) and defers global hotspot edits (`lakefile.toml`, `periphery-manifest.json`, `FOUNDATION-FREEZE-v1.json`) until Wave A (`LU1`) and Wave C (`SK1`) land on `main`.
6. **`NDB1` (`NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md`, `(字, 位)` + `零字位`) & `CC1` Wave D Twin Synthesis:**
   - Under `CC1`'s landing schedule (`Wave A1 LU1 → Wave A2 CFP5/6 → Wave B → Wave C SK1/TW → Wave D`), **`CP1` (`polysemy-laws`) and `NDB1` form empirical-formal twin halves**:
     - **`NDB1` (structural slot architecture):** Replaces Western part-of-speech labels with native Chinese `(字, 位) + 零字位` slot-type kernels stratified by Erlangen invariance (`G0–G5`) and the one-way dependency law (`Tier A (Domain-Independent Structural Operators) → Tier B (Process) → Tier C (Domain)`), diagnosing **16 dual-face Firewall-2 glyphs** (`当、则、为、上、而、以、故、可、必` in the current 54-char substrate plus `宜、应、勿、宁、微、诚/信、常`) and **8 domain-hijacked Tier-B process glyphs** (`退、易、聚、破、显、隐、源、开`) where same-slot collisions break clean separation.
     - **`CP1` (decoding, compression & transfer laws):** Proves the exact `FiberContextDisjoint` / Slepian–Wolf ($H(M \mid S, C) = 0$) and orthogonal `Operator × Domain` theorems that draw the sharp mathematical boundary inside `NDB1`'s diagnosis: **cross-domain reuse across disjoint slots or carrier domains** (e.g., `开`, `合`, `通`, `理`) is lawful, compression-optimal polymorphism (`poly_compression_strict_saving`, `operator_transfer_sound`), whereas **intra-slot collisions** (e.g., `当[↔]` vs. `当[now]` vs. `当[O]`, or Simplified merger `干/乾/幹`) form confusable cliques violating `FiberContextDisjoint`—directly forcing positive collision entropy (`collision_implies_pos_condEntropy`), broken transfer (`false_isomorphism_breaks_transfer`), and Firewall-2 leakage!
