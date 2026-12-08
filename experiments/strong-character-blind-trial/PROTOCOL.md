# Pre-Registered Protocol: Strictly-Local Blind Held-Out Trial of the Strong Character Hypothesis (`SCH1`)

- **Track:** `SCH1` (`用 ▷`, Empirical Contact; ZERO Lean)
- **Target Hypothesis:** `theories/becoming/chapters/06-CLASSICAL-TEXTS.md` L665 (*汉字之较强假说*) & L574 (*四级验收*), originating in `theories/becoming/history/HANZI-AND-THEORY-TREE-2026-10-23.md` (§4–§5).
- **Pre-Registration Status:** Locked **before** computing any held-out L1–L4 metrics.
- **Deterministic Seed:** `SEED = 20261208` (`random.Random(20261208)`).
- **Runtime Constraints:** Pure Python 3 stdlib (`python3 -B -O` safe, zero `assert`, zero network, zero paid APIs, zero modifications to `theories/becoming/results/data/daoli-glyph-dag.json`, `daoli/`, or `06-CLASSICAL-TEXTS.md`).
- **Epistemic Status Policy (`AGENTS.md` Rule 2):** `overall_certification` is permanently locked to `"NEVER_CERTIFIED_BY_FINITE_LOGS"`. Every `DEFEATED` failure wall and every occurrence of `如` (`unmapped_yet`) is preserved without smoothing.

---

## 1. Frozen Design Artifact vs. Zero-Leakage Held-Out Split

### 1.1 Frozen Structural Lexicon (Read-Only)
- **Source:** `theories/becoming/results/data/daoli-glyph-dag.json` (`schema_version = "3.1.0"`).
- **Closed Core + Substrate (`431` glyphs):** `roots` (`30`) + `derived` (`239`) + `lexical_substrate` (`162`, including `unmapped_yet = "如"` and `normative_modals_fw2 = "勿应宜欲敢"`).
- **Orthogonal Syntax & Crosswalk Layers:** `syntactic_fibers.heads` (`18`), `classical_wisdom_map` (`203`, `181` outside core `431`), `cp1_fiber_table` (`4` explicit entries + syntactic heads), `fw2_dual_guard` (`16` slots / `17` glyphs), `three_tier_boundary_law` (`Tier A -> B0 -> B1 -> C`), `compounds` (`reduplicatives`, `structural_compounds`, `algebra_schema` `K_1..K_5 + K_6a/b/c`, `idiom_drift`).

### 1.2 Excluded (Design-Contaminated / Cited) Material
To ensure **zero leakage** from DAG design and chapter drafting:
1. **Round-1 OU0 Design Corpora (EXCLUDED IN FULL):** `xici.tsv`, `laozi.tsv`, `zhonglun.tsv` (chs. 1/2/7/21), `qixinlun.tsv`, `jinshizizhang.tsv`, `zhuangzi-yangshengzhu.tsv`.
2. **All Cited Unit IDs (EXCLUDED):** Every unit ID referenced anywhere in `06-CLASSICAL-TEXTS.md`, `classify/REPORT.md`, `review/recoding/SHEET.tsv`, `results/THEORY-GRAPH.md`, `results/data/theory-graph.json`, or `daoli-glyph-dag.json`.
3. **Exact Substring / Quotation Overlap (EXCLUDED):** Any clause matching a string in `daoli-glyph-dag.json` (`treatise_40`, `theorems`, `compounds`) or the three `waizhuan-5` sentences quoted in `REPORT.md` L32 / `xici.tsv` (`相類相續而後成乎其章`, `繼之則善矣`, `不繼則不善矣`).
4. **Structural Headers (EXCLUDED):** Title lines (`unit_type == "题"`) and wikitext/markdown section headings.

### 1.3 Blind Held-Out Corpora (6 Texts, 2 Tiers)
- **Tier-1 Primary Strictly Unseen Corpora** (zero mentions in `daoli-glyph-dag.json`, absent from Round-1 OU0):
  1. `zhonglun-2`: `_process/.../corpus/zhonglun-2.tsv` — Round-2 《中论》第10/17/19/24品 (`觀燃可燃品第十`, `觀業品第十七`, `觀時品第十九`, `觀四諦品第二十四`), uncited units only.
  2. `chengweishi`: `_process/.../corpus/chengweishi.tsv` — Round-2 《成唯识论》(`卷第一`–`卷第四`), uncited units only.
  3. `wujiaozhang-liuxiang`: `_process/.../corpus/wujiaozhang-liuxiang.tsv` — Round-2 《华严五教章》六相圆融义 (`卷第四`), uncited units only.
  4. `waizhuan-5`: `sources/zhouyi-yizhuan/commentary/waizhuan-5.json` — Raw Wikisource 《周易外传》卷五 (王夫之), segmented by sentence terminators `[。！？；\n]+`, excluding headings and the 3 quoted clauses.
- **Tier-2 Secondary Unseen Sections of Partially Referenced Texts:**
  5. `xunzi-zhengming_unseen`: `_process/.../corpus/xunzi-zhengming.tsv`, uncited units only.
  6. `mojing_unseen`: `_process/.../corpus/mojing.tsv`, uncited units only.

---

## 2. Four-Level Verification Ladder (`四级验收`) & Falsification Thresholds

### Level L1: Naming & Coverage (`命名一致与覆盖`)
- **Measurement:**
  - Token-level and type-level coverage of CJK Hanzi characters against `dag_core_431` and `dag_extended` (`630` chars), reported in **two explicit modes**:
    1. **`raw_glyph` (strict Unicode codepoint match):** no script conversion.
    2. **`trad_norm` (frozen 1-to-1 Traditional-to-Simplified orthographic map):** context-free standard CJK character normalization frozen prior to execution (never alters `如`).
  - **OOV Ledger:** explicit OOV token rate, OOV type rate, and top OOV types by frequency.
  - **`unmapped_yet` (`如`) Ledger:** exact occurrence count across all corpora; `如` MUST be tagged `UNMAPPED_YET` (`100%` preservation, `0` silent rewrites).
- **Pre-Registered Falsification Thresholds:**
  - `L1_RAW_PASS` iff `raw_core_token_coverage >= 0.70` (explicitly tests whether Traditional script breaks unnormalized DAG lookup).
  - `L1_NORM_PASS` iff `trad_norm_extended_token_coverage >= 0.70` AND `trad_norm_core_token_coverage >= 0.55` AND `unmapped_yet_preservation == 1.00`.

### Level L2: Sense Faithfulness & CP1 Fiber Disambiguation (`义项忠实与纤维消歧`)
- **Target Homographs (`6` bare glyphs):** `当`, `用`, `读`, `生`, `息`, `体` (normalized from `當/讀/體` under orthographic tracking).
- **`idiom_drift` Targets (`T1`–`T4`):** `东西` (`東西`), `马上` (`馬上`), `左右`, plus non-compositional classical compounds where literal `K_1..K_5` composition fails (`所以`, `自然`, `众生`/`眾生`).
- **Evaluation Design (Non-Circular):**
  - **Test Set L2a (`classify` `terms`-Disambiguated Set):** Every uncited held-out unit in `classify/*.tsv` whose independent OU0 `terms` annotation explicitly assigns a contextual sense to one of `{当, 用, 读, 生, 息, 体}`.
  - **Test Set L2b (Stratified Contextual Probe Set, `N <= 180`, `SEED = 20261208`):** Deterministic stratified sample across `{当, 用, 读, 生, 息, 体}` occurrences in the 6 held-out corpora, where independent contextual fiber ground truth distinguishes:
    - Entity/nominal compound (`众生`, `生命`, `自体`, `法体`, `体用`, `作用`, `功用`) vs. Process operator (`生起/产生/从缘生`, `作用/行用`, `止息/息灭`) vs. FW2/Deontic/Modal (`应当/当为`, `当[↔]`, `当[now]`) vs. `UNRESOLVED_BARE` (bare occurrence lacking local syntactic disambiguator).
  - **Test Set L2c (`idiom_drift` Probe):** All held-out occurrences of `东西/馬上/左右` plus non-compositional classical compounds (`所以`, `自然`, `众生`).
- **Comparator:**
  - **Naive Monosemous Baseline:** assigns each glyph its single primary DAG slot (`当 -> 未split/即`, `用 -> TierB0_ProcessOp`, `读 -> DomainRoot_Expr`, `生 -> NormativeAnchor_S3`, `息 -> Grammar_Cessation`, `体 -> TierB0_Carrier`).
  - **Frozen CP1 `FiberContextDisjoint` Disambiguator:** uses ONLY `daoli-glyph-dag.json` (`cp1_fiber_table`, `fw2_dual_guard`, `syntactic_fibers`, `domain_hijack_registry`, `compounds.idiom_drift`) and local collocation frames; abstains (`ABSTAIN_BARE`) when no syntactic frame resolves the fiber.
- **Pre-Registered Falsification Thresholds:**
  - `L2_CP1_PASS` iff `cp1_accuracy >= 0.75` AND `cp1_accuracy >= naive_accuracy + 0.15`.
  - `L2_BARE_COLLISION_WALL`: if naive bare collision rate >= `0.25` OR CP1 abstention/unresolved rate on bare homographs >= `0.15`, trigger explicit `DEFEATED` wall for unannotated bare homographs.
  - `L2_IDIOM_DRIFT_PASS` iff `idiom_drift_f1 >= 0.80` (if opaque classical compounds evade T1–T4 holistic tagging, trigger `DEFEATED` `idiom_drift` wall).

### Level L3: Relational & Erlangen Tier Preservation (`关系与层级保留`)
- **Tier Mapping (`daoli-glyph-dag.json` `three_tier_boundary_law`):**
  - `Tier A (G0-G4)`: `lexical_substrate` (excluding `normative_modals_fw2` & `unmapped_yet`) + structural roots (`际合分界入步态序律同`).
  - `Tier B0`: `化反成坏体用立`.
  - `Tier B1`: `b1_process_duals`, `non_cwm_process_complement`, and remaining non-C `derived` process glyphs.
  - `Tier C`: `tier_c_domain_axiom_roots` (`C1`–`C4`, excluding `S3`-isolated `生`/`义` which anchor `G5/FW2`).
  - `FW2 / S3 (G5)`: `normative_modals_fw2` (`勿应宜欲敢`), bare `当` (`FW2-01`), `生`/`义` (`S3` anchor), and evaluative predicates (`善/恶/吉/凶/过失/功德`).
- **Audits:**
  1. **L3a Internal DAG Audit:** Verify `0` `normative_modals_fw2` or bare `当` in `derived[].def_expr`, and `0` upward-tier leaks in `three_tier_boundary_law.upward_leakage_audit`.
  2. **L3b Held-Out Compositional Tier Ordering (`甲/乙/丙一` structural clauses):** Check whether antecedent/subject -> consequent/predicate composition preserves `Tier A -> B0 -> B1 -> C` dependency order without ungrounded category jumps or `S3 -> S1` inversion.
  3. **L3c Held-Out Firewall-2 (`FW2`) Isolation Audit:** Measure how often held-out clauses mix `S1/Tier A-C` dynamical antecedents directly into `S3` normative consequents without an explicit stance declaration (`FW2` smuggling rate), comparing structural clauses (`甲/乙/丙一`) vs. evaluative clauses (`丁`).
- **Pre-Registered Falsification Thresholds:**
  - `L3_DAG_INTEGRITY_PASS` iff `dag_fw2_leaks == 0` AND `dag_upward_leaks == 0`.
  - `L3_HELD_OUT_TIER_PASS` iff `held_out_tier_preservation >= 0.80` AND `held_out_fw2_isolation >= 0.85` (classical normative-bridging clauses are expected to expose `S3` smuggling if unguarded!).

### Level L4: Compositional Operational-Dependency Prediction (`盲测组合操作依存预测`)
- **7 Operational Classes (Frozen from `06-CLASSICAL-TEXTS.md` L665 & `HANZI-AND-THEORY-TREE`):**
  1. `产生` (Generate / Arise / Supply)
  2. `保留` (Preserve / Continue / Hold Invariant)
  3. `反复` (Recur / Alternate / Return / Cycle)
  4. `识别` (Identify / Observe / Discriminate / Name)
  5. `选择` (Select / Take / Execute / Prefer)
  6. `修订` (Revise / Transform / Refute / Repair)
  7. `扣留` (Withhold / Inhibit / Cease / Block)
- **Independent Ground Truth:** Derived deterministically from the pre-existing OU0 `classify/*.tsv` (`class`, `form`, `terms`) annotations on uncited held-out clauses (`zhonglun-2`, `chengweishi`, `wujiaozhang-liuxiang`, `xunzi-zhengming_unseen`, `mojing_unseen`) that have a non-empty `form` reconstruction and an unambiguous operational role. The parser NEVER accesses `classify/` (`form`, `class`, `terms`, `commentary`, `note`).
- **Frozen Structural Parser (`StrongCharStructuralParser`):**
  - Constructed solely from `daoli-glyph-dag.json` (`roots`, `derived`, `lexical_substrate`, `compounds`, `cp1_fiber_table`, `three_tier_boundary_law`).
  - Applies `K_1..K_5` compositional rules: clause boundary routing (`若…则…` / `故` / `乃` / `谓之` / `曰` / `:=`), head-final modifier precedence (`C1_Modify` `A ▷ B`, `所 ∘ V`, `能 ∘ V`, `V ∘ 者`), negation polarity flipping (`不/非/无/未/勿`), `idiom_drift` holistic blocking, and `如` (`unmapped_yet`) uncertainty flagging.
- **Baselines (`SEED = 20261208`):**
  1. `majority_class` (predicts modal operational role).
  2. `matched_frequency` (random draw matching gold class marginal distribution).
  3. `random_glyph_permutation_null` (`2,000` Monte Carlo permutations shuffling the glyph-to-operation lexicon while keeping `K_1..K_5` parser combinators fixed).
- **Statistics:** Exact Macro-F1, Overall Accuracy, Per-Operation P/R/F1, `2,000`-resample paired bootstrap `95%` CIs, and exact one-sided permutation p-value `p = (1 + #{null >= obs}) / (1 + 2000)`.
- **Pre-Registered Falsification Thresholds:**
  - `L4_PASS` iff `macro_f1 >= 0.45` AND `accuracy >= 0.50` AND `macro_f1 >= matched_freq_macro_f1 + 0.15` AND `perm_p < 0.01` AND `bootstrap_ci_low > matched_freq_macro_f1`.
  - **Pre-Registered Failure-Wall Slice Audits (`DEFEATED` if `accuracy < 0.45` or `macro_f1 < 0.40`):**
    1. `ellipsis_clauses` (short or anaphoric clauses <= 10 chars or lacking explicit subject/verb)
    2. `bare_homograph_clauses` (clauses containing unannotated `{当, 用, 读, 生, 息, 体}`)
    3. `idiom_drift_clauses` (clauses containing opaque compounds)
    4. `unmapped_yet_ru_clauses` (clauses containing `如`)
    5. `technical_compound_clauses` (clauses containing domain-specific multi-char technical terms such as `燃可燃`, `阿賴耶識`, `五取蘊`, `六相`, `辟支佛`, `大衍`)
