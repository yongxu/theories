# Cognitive Grammar Spec v1 (`CGG2`): A Generative Algebra of Dynamics, Derived Structure, and Bounded Re-Entry

> **Status & Epistemic Scope (`AGENTS.md` Rule 1):** This document is the formal design specification for **Row `CGG2`** (in `.claude/worktrees/cgg2-grammar-spec-dissection/experiments/cognitive-grammar-dissection/`), harmonizing with sibling implementation row `CGG1` (`02195a9c`), `PRC1`, `PRC2`, and `daoli-wasm`. Every mathematical boundary cited below (`Closed`, `Gfp`, `ContextEq`, `merged_reads_alike`, `exactSummary_iff_fibers`, `Kernel.Diagonal.gap_unsaid`, `ParamIndep.not_entails`, `PremiseRecognition`, `SymbolicFlow`, `OperationalSpace`, `ConstructiveSynthesis`) refers to machine-checked Lean 4 theorems already verified in the repository; the **6-Sort type system, 5-Combinator algebra, and Obligation propagation calculus** constitute the formal Cognitive IR specification evaluated empirically against all `74` `strict_glue` characters and all `61` `DaoliNative` theorems in Track B (yielding Spec v1.1 back-propagation in §9).

---

## 1. Foundational Thesis: Dissolving the Noun–Verb Dualism

Classical surface grammars (both Western part-of-speech taxonomies and surface ASTs that treat `Noun` and `Verb` as disjoint base categories) mistake **role-in-utterance** for **ontological primitive**. Under the immanent relational unfolding (`Becoming.Grammar`, `01-ROOT.md`, `08-METHOD.md`):

1. **Dynamics is primary; structure is derived or stabilized role.** A mountain is a slow-changing structural invariant; a river is a macroscopic continuity class (`续 = 缘 ⊓ 类`) maintained through constant molecular flux; a living system is a guarded greatest fixed point (`核[守步]` / `Gfp`) regenerating its own conditions.
2. **Nominalization is NOT one operation — it bifurcates strictly into two operations with opposite epistemic risks:**
   - **Coarse-graining / Quotienting (`C3_QUOTIENT`):** Collapsing micro-differences via a summary $\pi : \alpha \to S$ to form a manipulable macro-noun. *Inherent risk:* **quotient blindness** (`Kernel.Modal.merged_reads_alike`, `exactSummary_iff_fibers`).
   - **Higher-Order Reification / Lifting (`C4_REIFY`):** Turning a morphism $f : A \to B$, rule $R$, or policy $\pi$ into a higher-order carrier so meta-dynamics $F : f \to g$ can act on it. *Inherent risk:* **Lawvere diagonal incompleteness** (`Kernel.Diagonal.gap_unsaid`) and **endogenous self-refit lock** (`RuleCapture`, `SymbolicFlow.Tripartite` `pure_self_refit_freezes_judgment_under_drift`).
3. **Immanent 3-Level Protocol (Reality / Cognition / Language):** Rather than assuming three parallel worlds with a magic isomorphism, cognition and language are **higher-order subsystems growing inside the single interconnected causal flow**:
   - *Reality's generative grammar:* bare causal transitions, conservation/dissipation balances, and attractors.
   - *Cognition's generative grammar:* bounded sub-systems performing quotienting (`C3`) + condensation (`C2`) + higher-order re-entry (`C4`) through finite read interfaces (`S4_CONTEXT`).
   - *Language's generative grammar:* an inter-agent routing protocol aligning coarse-grained structures and combinators across minds/AI (`SYMBOLIC-FLOW-AND-LIVE-DUALITY.md`), where shared symbols remain viable only while coupled to sustaining ground (`writeWeight` caps and residual pass-through $1 - \lambda > 0$).

---

## 2. The Six Orthogonal Cognitive Sorts (`S0..S5`)

Traditional parts of speech (Noun, Verb, Adjective, Adverb, Preposition, Conjunction, Pronoun, Quantifier, Negation, Modal) collapse cleanly into **6 orthogonal sorts** plus **5 bridge combinator algebras**:

| Sort ID | Zh | En | Replaces Surface POS | Formal Domain (Lean 4 Anchor Class) | Compiler Typing Rule |
|---|---|---|---|---|---|
| `S0_CARRIER` | 位 / 态 | Carrier / State | Concrete/indexical nouns | $\alpha$, `State`, `Fin n`, `Trace`, or lifted `(A → B)` | Base substrate of distinction; no essence apart from relations. |
| `S1_DYNAMICS` | 际 / 化 | Dynamics / Transition | Verbs, adverbs, action nominals | $R : \alpha \to \alpha \to \mathrm{Prop}$, `Process`, `KrausChannel`, $f : A \to B$ | Primary generative sort. Adverbs become transitions/constraints on `S1`. |
| `S2_STRUCTURE` | 界 / 形 | Derived Structure / Boundary | Common/abstract nouns, adjectives, prepositions | $P : \alpha \to \mathrm{Prop}$, `类`, `界`, `核` (`Gfp`), `储 ≤ R` | **Never freestanding**: every `S2` term carries provenance `(combinator, source_dynamics, obligations)` in its AST metadata. |
| `S3_SCALE` | 量 / 序 | Scale / Order / Measure | Degree quantifiers, comparatives, metric nouns | `OrderedScale`, `QuasiDist`, `BaseNormSpace`, simplex `率`, KL `熵`, `耗/补/储` | Proved necessary in `01-ROOT.md` & `KERNEL.md`: pure relational grammar cannot express cancellation or balance. |
| `S4_CONTEXT` | 境 / 窗 | Immanent Context / Horizon | Pronouns, tense/aspect, evidentials | `ctx`, finite window `窗[T]`, readout `读`, local fiber `内` | Enforces Rule 2 & immanence: no unanchored God's-eye predicate. |
| `S5_ORIENTATION` | 愿 / 义 `[∅_dyn]` | Stratum-3 Normative Offer | Deontic "ought", value imperatives | `生`, `计`, `愿` (strictly `anchors == []`) | **Firewall-2 Type Lock**: zero inference rules derive `S5` from `S0..S4`. |

---

## 3. The Five Bridge Combinator Algebras (`C1..C5`)

### 3.1 `C1_PROJ` — Endpoint & Relational Projection (Lossless Slicing)
$$\text{能}[R] := \lambda x.\,\exists y,\, R(x,y) \quad (\mathrm{S1} \to \mathrm{S2})$$
$$\text{所}[R] := \lambda y.\,\exists x,\, R(x,y) \quad (\mathrm{S1} \to \mathrm{S2})$$
$$\text{逆}[R] := R^\smile \quad (\mathrm{S1} \to \mathrm{S1}), \qquad \text{者}[P] := \{x \mid P(x)\} \quad (\mathrm{S2} \to \mathrm{S0}), \qquad \text{自}[R] := \lambda x.\, R(x,x) \quad (\mathrm{S1} \to \mathrm{S2})$$
- *Classical Chinese realization:* `能生` (agentive producer class), `所生` (patient/generated class), `化者` (that which transforms), `自化` (reflexive orbit). Zero new primitive glyphs needed for noun/verb pairs.

### 3.2 `C2_CONDENSE` — Invariance & Fixed-Point Condensation (Process → Stabilized Object)
$$\text{闭}[R]\,(P) := \forall x,\, P(x) \to \forall y,\, R(x,y) \to P(y)$$
$$\text{核}[F]\,(x) := \exists K,\, (\forall u,\, K(u) \to F(K)(u)) \wedge K(x) \qquad (\text{Knaster–Tarski }\mathrm{Gfp})$$
$$\text{及}[R] := R^+ \text{ (transitive reach)}, \qquad \text{所闭}[R] := R^* \text{ (reflexive-transitive reach)}, \qquad \text{守步}[R, G]\,(K)(x) := G(x) \wedge \mathrm{Box}_R(K)(x)$$
- **`AA` Reduplication Algebra:** Reduplicated words are typed condensation combinators rather than lexical idioms:
  - `步步` (`step-by-step`): inductive path lift over `及[R]` / `历` (`«历之定前»`)
  - `代代` (`generation-by-generation`): per-cohort invariant summation over lineage `LineageInflow`
  - `阶阶` (`scale-by-scale`): inductive tree recursion over `SealTree`
  - `缓缓` (`gradual damping`): parameter limit approaching boundary (`Tendsto`)
  - `生生` (`self-renewing continuation` — Stratum 3 ethical reading separated from `Becoming.Grammar`'s `«生生»` `Gfp` unfolding under `C2`!)

### 3.3 `C3_QUOTIENT` — Coarse-Graining & Summary Packaging (Lossy Micro → Macro)
$$\text{界}[\pi] := \lambda x\, y.\, \pi(x) = \pi(y), \qquad \text{同}[L]\,(s, t) := \text{ContextEq } L\; s\; t, \qquad \text{分}[\pi]\,(s) := \{x \mid \pi(x) = s\}$$
- **Mandatory Obligation `OBL_QUOTIENT_BLINDNESS`:** Whenever a compiler term constructs an `S2_STRUCTURE` via `C3_QUOTIENT`, the typing context automatically attaches `OBL_QUOTIENT_BLINDNESS`:
  $$\Gamma \vdash \pi : \mathrm{S0} \to S \quad \Longrightarrow \quad \Gamma \vdash \text{界}[\pi] : \mathrm{S2}_{\{\text{OBL\_QUOTIENT\_BLINDNESS}\}}$$
  Downstream judgments reading through $\pi$ cannot assert separation of $\pi$-merged fibers unless an explicit exactness premise (`拟确[L, π]`, `exactSummary_iff_fibers`) discharges the obligation.

### 3.4 `C4_REIFY` — Higher-Order Lifting & Meta-Re-Entry (Dynamics → Higher-Order Carrier)
$$\text{升}[f : A \to B] : \mathrm{S0}_{\text{ho}}(A \to B), \qquad \text{律}[d, v] : \mathrm{S1}_{\text{ho}}, \qquad \text{策}[G] : \mathrm{History/Belief} \to \mathrm{Act}$$
$$\text{指}[\psi] : A \to (A \to \mathrm{Prop}), \qquad \text{移}[f] : \mathrm{Prop} \to \mathrm{Prop}$$
- **Dual Mandatory Obligations:**
  1. `OBL_DIAGONAL_INCOMPLETENESS`: triggered whenever `指[ψ]` + negation/shift `移[f]` closes a self-referential naming family (`Kernel.Diagonal.gap_unsaid`).
  2. `OBL_SELF_REFIT_LOCK`: triggered whenever a higher-order update `策` or `律` modifies itself solely through its own prior summary/output without an explicit ground pass-through term $1 - \lambda > 0$ (`RuleCapture`, `pure_self_refit_freezes_judgment_under_drift`).

### 3.5 `C5_COMPOSE_MODAL` — Coupling, Composition & Tri-Split Modality
- **Coupling:** sequential `而[R, S]` ($R ; S$), conjunctive/parallel `合[R, S]` ($R \sqcap S$ or product), cyclic/mutual `相[R]` (triggers `OBL_CYCLIC_GAIN_DISSIPATIVITY`: requires neutral balance `耗 ≤ 补` or quadratic small-gain $\gamma_1\gamma_2 \le 1$).
- **Tri-Split Modality (eliminating natural-language modal ambiguity):**
  1. **Dynamic Necessity (`必[R]`):** $\mathrm{Box}_R(P)(x) \equiv \forall y,\, R(x,y) \to P(y)$.
  2. **Open-Future Reachability (`返[P, T]`):** `AG EF` (`OpenFuture P T s`: after every reachable finite trace, target `T` remains reachable).
  3. **Empirical Finite-Window Monitor (`验[M, T]`):** `PremiseMonitor` over `窗[T]`; strictly emits `Refuted | Undecided` (`OBL_FIREWALL1_NO_ETERNAL`), never `EternalValid`.
- **Firewall-2 Gate (`独[律]`):** `ParamIndep law` (`∀ d v v', law d v → law d v'`), emitting `OBL_FIREWALL2_NO_ENTAILS`.

---

## 4. Typing Judgments, Cost/Obligation Propagation & Double Firewall Locks

Let $\Gamma$ be a typed context binding `S0..S5` terms, and let $\Omega \subseteq \mathcal{O}$ be the propagated obligation set tracked on every judgment $\Gamma \vdash e : \tau \mid \Omega$:

1. **Monotonic Obligation Propagation (Anti-Laundering Rule):**
   $$\frac{\Gamma \vdash e_1 : \tau_1 \to \tau_2 \mid \Omega_1 \qquad \Gamma \vdash e_2 : \tau_1 \mid \Omega_2}{\Gamma \vdash e_1(e_2) : \tau_2 \mid \Omega_1 \cup \Omega_2}$$
   Obligations cannot be silently dropped across composition; an obligation $\omega \in \Omega$ is discharged ONLY by a matching structural premise (e.g., `拟确[L, π]` discharges `OBL_QUOTIENT_BLINDNESS` for property $L$; `1 - λ > 0` ground anchor + drift bound discharges `OBL_SELF_REFIT_LOCK`; `耗 ≤ 补` or `γ₁γ₂ ≤ 1` discharges `OBL_CYCLIC_GAIN_DISSIPATIVITY`).
2. **Firewall 1 Soundness Lock (`OBL_FIREWALL1_NO_ETERNAL`):**
   $$\frac{\Gamma \vdash M : \text{窗}[T] \to \{\text{拒}, \text{未决}\}}{\Gamma \not\vdash \text{必}_{\infty}(P) \mid \Omega \quad (\text{unless } \text{OBL\_FIREWALL1\_NO\_ETERNAL} \text{ explicitly marks non-certification})}$$
3. **Firewall 2 Sort Isolation (`S5_ORIENTATION`):**
   - No elimination or introduction rule connects $\mathrm{S1\_DYNAMICS}$ / $\mathrm{S2\_STRUCTURE}$ / $\mathrm{S3\_SCALE}$ / $\mathrm{S4\_CONTEXT}$ into $\mathrm{S5\_ORIENTATION}$ without an explicit non-dynamical offer declaration (`愿` / `[∅_dyn]`).
   - Any theorem claiming `[S1]` purity whose signature contains `S5` glyphs (`生`, `计`, `愿`) triggers a hard type error (mirroring `check_daoli_native.py` Check 17).

---

## 5. `74`-Glue Dissection Principle (From Untyped Glue to Typed Combinators)

In `daoli-glyph-dag.json`, `strict_glue` (`74` characters) was previously treated as an undifferentiated grammatical bucket (`≤ 75`). Spec v1 partitions all `74` characters into 4 disjoint classes (`glue_74_anatomy.json`, `GLUE-74-ANATOMY.zh.md`):
- **`Class_I_CognitiveCombinator`:** First-class IR combinators (`所`, `能`, `相`, `自`, `者`, `而`, `与`, `或`, `非`, `不`, `无`, `必`, `可`, `凡`, `有`, `既`, `未`, `互`, `皆`, `单`, `全`, `各`, `每`, `常`).
- **`Class_II_BindingAndContext`:** Variable/anaphora/locus binders (`之`, `其`, `为`, `于`, `以`, `从`, `由`, `在`, `至`, `如`).
- **`Class_III_QuantityOrderTemporal`:** Numerals, order comparators, and temporal-aspect anchors (`一`, `二`, `三`, `四`, `六`, `两`, `上`, `下`, `高`, `低`, `大`, `小`, `多`, `少`, `先`, `后`, `早`, `晚`, `已`, `方`, `仍`, `更`, `终`, `足`).
- **`Class_IV_RhetoricalSurface`:** Classical Chinese stylistic sugar desugaring losslessly (`乃`, `亦`, `仅`, `则`, `即`, `唯`, `当`, `得`, `故`, `然`, `虽`, `若`, `假`, `且`, `真`, `众`).

---

## 6. `AB` Compounding & Canonical Surface Mapping

- **`AB` Compounding Rules:**
  - `C1 + S1` (`所生`, `能生`): yields `S2_STRUCTURE` (patient/agent domain).
  - `C5(相) + S1` (`相生`, `相化`): yields symmetric/cyclic `S1` carrying `OBL_CYCLIC_GAIN_DISSIPATIVITY`.
  - `S1 + S1` (`化生`, `止戈`): serial/guarded transition composition (`而` / guard composition).
  - `S2 + S2` (`晦锁`, `枯锁`): composite failure regime (`S2 × S2` conjunction of lock + blindness/depletion).
- **Four-Channel Surface Projection (`PRC1`/`PRC2` compatible):**
  - Channel ①: `S1`/`S2`/`C1..C5` Chinese glyphs
  - Channel ②: Mathematical/logical symbols (`⊢`, `⊩`, `∀`, `∃`, `≤`, `→`, `↔`)
  - Channel ③: Typed carrier/state binders (`x`, `y`, `S`, `R`, `P`)
  - Channel ④: Quantitative scale/context parameters (`ε`, `δ`, `θ`, `τ`, `λ`)

---

## 7. Compiler Iteration Architecture (Macro Table → Cognitive IR)

1. **Stage 0 (Current `DaoliL2`):** Flat macro table (`233` glyphs + `74` untyped glue + `52` `@[app_unexpander]`).
2. **Stage 1 (`CGG2` Spec v1 + `PRC2` `zh_grammar.py`):** Promote `Class_I` glue to typed combinators; annotate every `S2` nominal with its `C1/C2/C3` provenance and `OBL_*` tags.
3. **Stage 2 (`CGG1` `daoli-cgg` + `daoli-wasm`):** Lower Cognitive IR directly to `daoli-kernel` `Term` + `TaintEffect` (checking `S5_ORIENTATION` isolation and `OBL_*` propagation prior to `.dcert` Lean replay).

---

## 8. Open Questions Ahead of Empirical Stress Testing

Before running Track B (`61` `DaoliNative` theorems), Spec v1 explicitly marks four structural stress points to test against real Lean code:
1. How well do point-free combinators survive multi-binder dependent telescopes (`W1`)?
2. Can `C2`/`C3`/`C5` parameterize smoothly over Mathlib `ℝ` limits/KL/exponentials (`W2`) and non-commutative quantum operators (`W3`)?
3. How do multi-agent infinite-horizon game equilibria (`W4`) and stochastic supermartingales/stopping times (`W5`) register in `S1..S4`?
4. Do concrete finite witness theorems (`W7`) and meta-conjunctions (`W8`) compress, or do they require explicit witness/meta combinators in Spec v1.1?

---

## 9. Empirical Stress-Test & Spec v1.1 Back-Propagation *(Verified From Track B)*

Dissecting all **`74/74`** `strict_glue` glyphs (`glue_74_anatomy.json`) and all **`61/61`** `DaoliNative` theorems (`dissection_61_theorems.json`, verified via `verify_cgg_dissection.py` with `0` Firewall 2 violations) yielded exact empirical counts and **8 concrete Spec v1.1 upgrades**:

### 9.1 Verified Empirical Metrics
- **`74` Glue Anatomy:** `Class_I_CognitiveCombinator = 28` (`37.8%`), `Class_II_BindingAndContext = 10` (`13.5%`), `Class_III_QuantityOrderTemporal = 29` (`39.2%`), `Class_IV_RhetoricalSurface = 7` (`9.5%`, all `7` have `native_signature_preview_count == 0`).
- **`61` Native Theorems Breakdown:**
  - `DaoliNativeKernel.lean` (`41`, `0` axioms): **`16` `FULLY_COMPRESSED`** (`39.0%`), **`10` `PARTIALLY_COMPRESSED_WITH_SCALE_OR_CONTEXT`** (`24.4%`), **`15` `STRUCTURALLY_RESIDUAL_WALL`** (`36.6%`).
  - `DaoliNativePeriphery.lean` (`10`, Mathlib `3` axioms): **`0` `FULLY_COMPRESSED`**, **`2` `PARTIALLY_COMPRESSED`**, **`8` `STRUCTURALLY_RESIDUAL_WALL`** (`80.0%`).
  - `DaoliNativeSynthesis.lean` (`10`, Mathlib `3` axioms): **`0` `FULLY_COMPRESSED`**, **`1` `PARTIALLY_COMPRESSED`**, **`9` `STRUCTURALLY_RESIDUAL_WALL`** (`90.0%`).
- **Obligations Triggered:** `OBL_QUOTIENT_BLINDNESS` (`18`), `OBL_CYCLIC_GAIN_DISSIPATIVITY` (`11`), `OBL_FIREWALL1_NO_ETERNAL` (`8`), `OBL_DIAGONAL_INCOMPLETENESS` (`5`), `OBL_FIREWALL2_NO_ENTAILS` (`4`), `OBL_SELF_REFIT_LOCK` (`1`).
- **Wall Histogram (Multi-Label Across `32` Walled Theorems):** `W1_DEPENDENT_TELESCOPE` (`14`), `W2_ANALYTIC_CONTINUUM` (`14`), `W7_WITNESS_CONSTRUCTION` (`13`), `W8_META_CONJUNCTION_OR_BRIDGE` (`7`), `W3_OPERATOR_NONCOMMUTATIVE` (`4`), `W4_GAME_EQUILIBRIUM` (`3`), `W5_STOCHASTIC_MEASURE` (`3`), `W6_MULTISTEP_CATALYTIC` (`3`), `W_OTHER` (`3`: `#25` clock-race + non-anticipativity, `#28` `GF` recurrence + open inflow, `#35` linear-system sheaf gluing).

### 9.2 Spec v1.1 Back-Propagation Matrix (`U1..U8`)
1. **`U1` (`C5 × S4` Temporal & Clock Operators):** Add `几[τ_obs + τ_sw < min(τ_fail)]` (deadline race), `屡[P]` (`GF` infinitely-often recurrence), `穿障[V, U]` (hitting event), and causal non-anticipativity on `策[G]`.
2. **`U2` (`C2 × S4` Stride, Catalytic & Freshness Operators):** Parameterize `步步[k]` / `借复块[D, σ, B]` for catalytic epoch strides (`#33–#34`, `#51`) and add `序读` vs `陈读` snapshot freshness (`#29`).
3. **`U3` (`S3_SCALE` Algebraic Polymorphism):** Stratify `S3_SCALE` across `OrderedScale` → `AbelianGroup / Module ℝ` (linear-system sheaf gluing `全合`/`抵证`, `#35`) → `BaseNormSpace` (`渠[Φ] : S3₁ → S3₂`, `#42`).
4. **`U4` (`S0/S1/C1` Tensor & Non-Commutative Operators):** Add `合态[A, B]`, partial traces `迹左/迹右`, commutator `易[A, B]`, and prior-indexed adjoint recovery `挽[q, K]` generalizing `逆[R]` (`#43–#46`).
5. **`U5` (`S3 × C2` Stochastic & Continuum Limits):** Add `FinDist`/`MarkovKernel`, cylinder probability `阶率[K, T]`, KL `熵`, exponential tilt `倾[π, ℓ, θ]`, and `趋[f, x₀, target]` (`Filter.Tendsto`, `#46–#49`, `#57–#61`).
6. **`U6` (`C4 × C5` Multi-Agent Game Operators):** Add player-indexed policy profiles `众策[Fin n]`, unilateral deviation `单偏[σ, i, σᵢ']`, and self-generating set `自复[G]` (`#54–#56`).
7. **`U7` (Witness Stratification):** Add explicit `见证[T]` (`Concrete Witness`) carrier metadata so `Fin n` / inductive countermodels (`W7`, `13` theorems) are never misclassified as failed compressions of universal laws.
8. **`U8` (`C5` Meta-Packaging & Elaborator Telescopes):** Add `合包[T₁, ...]` (with `半支`), bijection pullback `互逆拉回[f, g]`, and elaborator-level dependent-telescope sugar `显束[...]` in `daoli-elab` (`W1`, `W8`).
*(Full per-theorem evidence and citations: [`THEOREMS-61-DISSECTION-REPORT.zh.md`](THEOREMS-61-DISSECTION-REPORT.zh.md).)*
