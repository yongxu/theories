# Blind Held-Out Trial Results: Strong Character Hypothesis (`SCH1`)

- **Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`AGENTS.md` Rule 2)
- **Evaluated Artifact (Read-Only):** `theories/becoming/results/data/daoli-glyph-dag.json` (`schema_version = 3.1.0`, SHA-256 `e26ff17b0e69645c87d2823e4db6ed819984ba95bee4917cd3f03f3337e2e634`, `431` core+substrate glyphs, `628` extended glyphs across core + `18` `syntactic_fibers` + `203` `classical_wisdom_map`).
- **Deterministic Seed:** `20261208`
- **Receipt:** `experiments/strong-character-blind-trial/results/blind_trial_receipt.json`
- **Protocol:** `experiments/strong-character-blind-trial/PROTOCOL.md`

---

## 1. Zero-Leakage Blind Held-Out Corpus Summary

All Round-1 design corpora (`xici`, `laozi`, `zhonglun` 1/2/7/21, `qixinlun`, `jinshizizhang`, `zhuangzi-yangshengzhu`), all `831` unit IDs cited in `06-CLASSICAL-TEXTS.md` / `REPORT.md` / `SHEET.tsv` / `THEORY-GRAPH.md` / `theory-graph.json` / `daoli-glyph-dag.json` (which excluded all `甲/乙/丙一/戊/己` units already ingested by `theory-graph.json`), all `132` DAG/quoted substrings, and all title headers were excluded prior to evaluation:

| Held-Out Corpus | Tier | Raw / Total | Excluded | Held-Out Units | CJK Tokens |
|---|---|---:|---:|---:|---:|
| `zhonglun-2` (Round-2 《中论》10/17/19/24) | Primary Unseen | 578 | 330 | 248 | 2,552 |
| `chengweishi` (Round-2 《成唯识论》) | Primary Unseen | 410 | 158 | 252 | 4,135 |
| `wujiaozhang-liuxiang` (Round-2 《华严五教章》六相) | Primary Unseen | 131 | 82 | 49 | 553 |
| `waizhuan-5` (《周易外传》卷五) | Primary Unseen | — | 191 | 1,141 | 19,627 |
| `xunzi-zhengming_unseen` (《荀子·正名》) | Secondary Unseen | 196 | 70 | 126 | 1,884 |
| `mojing_unseen` (《墨经》) | Secondary Unseen | 267 | 198 | 69 | 540 |
| **Total** | | | | **1,885** | **29,291** |

---

## 2. Four-Level Verification Ladder (`四级验收`) Outcomes

### Level L1: Naming & Coverage (`命名一致与覆盖`)
| Metric | Raw Unicode (`raw_glyph`) | Trad→Simp Normalized (`trad_norm`) | Threshold | Verdict |
|---|---:|---:|---|---|
| Core (`431`) token coverage | `0.536718` (`53.67%`) | `0.658974` (`65.90%`) | `>= 0.70` raw / `>= 0.55` norm | Raw: **`DEFEATED`** / Norm: `PASS` |
| Extended (`628`) token coverage | `0.601960` (`60.20%`) | `0.748592` (`74.86%`) | `>= 0.70` norm | **`PASS`** (norm) |
| Extended (`628`) type coverage | — | `0.286628` (`28.66%` of `1,720` types) | — | — |
| OOV token rate (Extended) | `0.398040` (`39.80%`) | `0.251408` (`25.14%`) | — | — |
| `如` (`unmapped_yet`) preservation | `129 / 129` (`100%`) | `129 / 129` (`100%`) | `100%` | **`PASS` (`PRESERVED_HONEST_GAP`)** |

- **Top OOV types (normalized):** `天` (276), `人` (208), `阴` (172), `说` (171), `阳` (159), `地` (141), `心` (99), `性` (89), `种` (76), `夫` (72), `坤` (72), `圣` (70).
- **Finding:** Unnormalized Simplified DAG lookup fails on Traditional classical editions (`53.67% < 70%`). Standard 1-to-1 orthographic normalization raises extended token coverage to `74.86%`, while `25.14%` of tokens (`71.34%` of unique types) remain OOV cosmological/doctrinal vocabulary, and all `129` occurrences of `如` stay strictly `UNMAPPED_YET`.

### Level L2: Sense Faithfulness & CP1 Fiber Disambiguation (`义项忠实与纤维消歧`)
- **6 Target Homographs across all 1,885 held-out units:** `生` (234), `用` (124), `体` (105), `当` (18), `息` (6), `读` (0).
- **L2b Stratified Contextual Sample (`N = 114`):**
  - **Naive monosemous baseline accuracy:** `0.157895` (`15.79%`; `47.06%` collision rate on resolved non-bare items).
  - **Frozen CP1 `FiberContextDisjoint` disambiguator accuracy:** `0.894737` (`89.47%`) -> **`PASS`** (`>= 0.75` and `+73.68 pp` over naive).
  - **L2a `classify/` `terms`-annotated subset (`N = 5`):** naive `0.0000` (`100%` collision) vs. CP1 `0.2000` (`4/5` abstained because bare `生`/`体` lacked local 1-char collocation frames).
- **Unannotated Bare Homograph Wall:** Across all `487` occurrences of `{当, 用, 读, 生, 息, 体}`, CP1 abstained on `324` (`0.665298` = `66.53% >= 0.15`) -> **`DEFEATED`** (`unannotated_bare_homograph_wall`).
- **`idiom_drift` Audit (L2c):**
  - DAG canonical targets (`东西`, `马上`, `左右`): `3` occurrences in `waizhuan-5`, `100%` detected (`PASS`).
  - Including uncatalogued opaque classical compounds (`所以`: 24, `自然`: 9, `众生`: 6 = `39` occurrences): combined recall `3 / 42 = 0.0714`, F1 `0.133333` -> **`DEFEATED`** (`uncatalogued_classical_idiom_drift_wall`).

### Level L3: Relational & Erlangen Tier Preservation (`关系与层级保留`)
- **L3a Internal DAG Integrity (`daoli-glyph-dag.json`):** `0` `normative_modals_fw2` / bare `当` leaks in `derived[].def_expr`; `0` unresolved upward-tier leaks -> **`PASS`**.
- **L3b Held-Out Erlangen Tier Ordering (`N = 400` structural conditional clauses):** `242 / 400 = 0.605000` (`60.50% < 80%`) -> **`DEFEATED`** (`158` inversions or `S1 -> S3` bridges).
- **L3c Held-Out Firewall-2 (`FW2`) Isolation (`N = 1,885` clauses):** `1,469` isolated (`0.779310` = `77.93% < 85%`) vs. `416` mixed/smuggled (`0.220690` = `22.07%`, including `37.76%` in `丁` evaluative units, `23.61%` in `庚` units, and `20.07%` in `waizhuan-5`) -> **`DEFEATED`** (`natural_text_fw2_smuggling_wall`).

### Level L4: Compositional Operational-Dependency Prediction (`盲测组合操作依存预测`)
Evaluated on `N = 109` uncited held-out clauses with independent OU0 `classify/` operational gold labels (`7` clauses with non-operational `form` excluded):

| Model / Baseline | Accuracy | Macro-F1 | 95% Bootstrap CI (Acc / F1) | Permutation p-value |
|---|---:|---:|---|---|
| **Frozen `StrongCharStructuralParser` (`K1..K5`)** | **`0.431193`** | **`0.393670`** | `[0.339450, 0.522936]` / `[0.286424, 0.484037]` | `p = 0.0005` (`1 / 2001`) |
| Majority class baseline (`修订`) | `0.284404` | `0.063265` | — | — |
| Matched-frequency random (`2,000` draws) | `0.184037` | `0.143197` | Delta F1 95% CI: `[+0.143227, +0.340840]` | — |
| Random-glyph-permutation null (`2,000` perms) | `0.145115` | `0.118771` | — | `p = 0.0005` |

- **Per-Operation F1 (`N = 109`):** `识别` `0.640` (`n=20`), `保留` `0.500` (`n=15`), `选择` `0.429` (`n=19`), `扣留` `0.364` (`n=13`), `修订` `0.316` (`n=31`), `产生` `0.308` (`n=7`), `反复` `0.200` (`n=4`).
- **Pre-Registered L4 Overall Threshold (`Macro-F1 >= 0.45`, `Acc >= 0.50`):** **`DEFEATED`** as a standalone universal classical parser, despite **highly significant structural signal above random-glyph permutation null (`p = 0.0005`, `delta F1 95% CI [+0.143, +0.341] > 0`)**.
- **Per-Corpus Breakdown:** `mojing_unseen` (`n=7`: Acc `0.571`, F1 `0.629`), `xunzi-zhengming_unseen` (`n=14`: Acc `0.500`, F1 `0.557`), `zhonglun-2` (`n=50`: Acc `0.440`, F1 `0.438`), `chengweishi` (`n=32`: Acc `0.406`, F1 `0.319`), `wujiaozhang-liuxiang` (`n=6`: Acc `0.167`, F1 `0.250`).

### Failure-Wall Slice Breakdown (`L4`)
| Slice | `n` | Accuracy | Macro-F1 | Pre-Registered Verdict |
|---|---:|---:|---:|---|
| `clean_compositional_clauses` | 36 | `0.500000` | `0.380952` | `DEFEATED` (F1 `< 0.40`) |
| `ellipsis_clauses` | 32 | `0.468750` | `0.424664` | `PASS` |
| `unmapped_yet_ru_clauses` | 25 | `0.400000` | `0.401538` | **`DEFEATED`** |
| `bare_homograph_clauses` | 26 | `0.269231` | `0.195639` | **`DEFEATED`** |
| `technical_compound_clauses` | 8 | `0.250000` | `0.333333` | **`DEFEATED`** |
| `idiom_drift_clauses` | 2 | `0.500000` | `0.500000` | `PASS` (tiny `n=2`) |

---

## 3. Synthesis: What the Blind Trial Establishes and Refutes

1. **Significant Real Structural Signal (`p = 0.0005`):** The `daoli-glyph-dag.json` character-to-operation bindings and `K_1..K_5` compositional rules carry genuine cross-corpus structural signal well above matched-frequency (`0.143` F1) and random-glyph-permutation (`0.119` F1) nulls, especially on Pre-Qin analytical texts (`mojing_unseen` `0.629` F1, `xunzi-zhengming_unseen` `0.557` F1) and explicit `CP1` contextual frames (`89.47%` vs. `15.79%` naive).
2. **Explicit Failure Walls of the Strong Character Hypothesis (`DEFEATED`):**
   - **Script Orthography (`raw_core = 53.67%`):** Unnormalized Simplified DAG lookup fails on Traditional texts without an explicit orthographic layer.
   - **Unannotated Bare Homographs (`66.53%` abstention; `26.92%` L4 slice accuracy):** Without explicit `CP1` syntactic fiber framing, bare glyphs (`生/用/体/当/息`) collapse or force abstention.
   - **Domain Technical Compounds (`25.00%` L4 slice accuracy) & Uncatalogued Classical `idiom_drift` (`13.33%` combined F1):** Multi-character doctrinal compounds (`阿赖耶/燃可燃/六相/所以/自然/众生`) cannot be decoded by character-level `K_1..K_5` composition alone.
   - **`如` (`unmapped_yet`, `129` occurrences; `40.00%` L4 slice accuracy):** Preserving `如` as `UNMAPPED_YET` exposes an honest blind spot in analogical/similative clauses.
   - **Natural-Text `FW2` Mixing (`22.07%` smuggling rate; `60.50%` tier ordering):** Classical prose routinely mixes `S1` causal claims with `S3` normative/evaluative predicates (`应/当/善/恶/过`), confirming why `FW2` isolation must be enforced by a compiler/guard rather than assumed of natural classical Chinese.
