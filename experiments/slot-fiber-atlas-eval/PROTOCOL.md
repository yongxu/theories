# Pre-Registered Protocol: Slot-Driven CP1 Fiber Dispatch Evaluation (`WENLI5` Track 3)

- **Track:** `python-eval` (WENLI5 Track 3 — `slot_fiber_dispatch.py` & Empirical Corpus Evaluation)
- **Pre-Registration Status:** Locked **prior to** computing any aggregate accuracy, abstention, or FW2 metrics on either evaluation dataset.
- **Deterministic Seed:** `SEED = 20261208`
- **Runtime & Arithmetic Constraints:**
  - Pure Python 3.11+ standard library only (`python3 -B -O` safe: ZERO bare `assert` statements).
  - ZERO `float` literals in `daoli/semantic_compiler/slot_fiber_dispatch.py`; all aggregate rates in `run_eval.py` and `results/slot_eval_receipt.json` are represented as exact integer counts, `fractions.Fraction`, and integer basis points (`bps`, where `10000 bps = 100.00%`).
  - Strictly read-only with respect to all corpora (`experiments/character-polymorphism/sense_annotations.json`, `experiments/strong-character-blind-trial/`, `_process/.../corpus/`, `sources/`).
- **Epistemic Status Policy (`AGENTS.md` Rule 2 & `独 ⊭`):**
  - `overall_certification` is permanently locked to `"NEVER_CERTIFIED_BY_FINITE_LOGS"`.
  - Bare/unframed `如` MUST preserve Rule 2 (`?op_如` / `unmapped_yet`); zero silent erasures or speculative guessing.
  - `FW2` (`S3` / `U`): `forbid_lean_anchors == true` and `lean_anchors == []` are enforced unconditionally.
  - Every misclassified, abstained, or out-of-atlas failure wall is recorded openly in `RESULTS.md` and `results/slot_eval_receipt.json`.

---

## 1. System Under Test vs. Pre-Registered Baselines

### 1.1 Candidate (`After`): `slot_fiber_dispatch` (`spec/slot_fiber_atlas.json`)
- Loads the canonical 28-glyph Slot-Fiber Atlas (`schema_version = "wenli-slot-fiber-atlas-v1"`):
  - **13 structural function words:** `如, 以, 为, 之, 而, 所, 者, 于, 自, 则, 即, 乃, 故`
  - **10 content/noun-verb operators:** `生, 定, 观, 度, 量, 节, 衡, 界, 化, 行`
  - **5 CP1/FW2 boundary words:** `当, 常, 用, 引, 反`
- Applies:
  1. Traditional-to-Simplified 1-to-1 normalization (`norm0_wenli`, never mutating `如`).
  2. Longest-match atomic compound guards (`如实, 如是, 假如, 所以, 自然, 众生, 生命, 生生, 自强, 自证`, plus safe `S1` exclusions such as `定义`, `自由`, `非常`, `相当`, etc.).
  3. Deterministic syntactic slot tagging (`CondHead`, `RelPred`, `ExemplarHead`, `AdverbMod`, `TypeAnn`, `TransformTarget`, `BearerSlot`, `ProjField`, `AnaphorObj`, `SubjPredNom`, `ClauseJoin`, `ReflexiveSource`, `DeclHead`, `TacticHead`, `RegisterTag`, `ActionVerb`, `CarrierNoun`, `DomainOp`, `NormativeHead`).
  4. Honest fallback: unframed/bare `如` -> `unmapped_yet:?op_如`; ambiguous bare `当`/`常` -> `MetaFork`; `S3`/`U` -> `forbid_lean_anchors = true`.

### 1.2 Context-Free Unslotted Baseline (`Before`)
To measure the exact delta introduced by orthogonal syntactic slots:
1. **`如` Context-Free Baseline (`before_ru_baseline`):** treats every occurrence of `如` as globally `unmapped_yet` (`?op_如`), performing **zero** syntactic slot disambiguation (`0` resolved senses across `CondHead`, `RelPred`, `ExemplarHead`).
2. **Monosemous Primary-Sense Baseline (`before_monosemous_baseline`):** assigns each of the 28 glyphs a single context-free primary sense from the atlas (always picking the first/canonical non-slot-filtered reading, without syntactic slot matching, atomic compound guards, or `MetaFork` abstention on bare `当`/`常`/`生`/`用`).
3. **Naive Substring FW2 Baseline (`before_fw2_naive`):** flags `S3`/`U` via raw unmasked single-character presence without atomic safe-compound masking (`定义`, `非常`) or slot-aware `当` disambiguation.

---

## 2. Evaluation Suites (Read-Only)

### Suite A: `experiments/character-polymorphism/sense_annotations.json`
1. **A1 (`如` Boundary Probe, `N = 24` instances):**
   - Ground-truth labels (`8` each):
     - `simile_structural_likeness` <-> atlas `RelPred` (or atomic simile framing `如同` / `如...`)
     - `conditional_hypothetical` <-> atlas `CondHead` (or guarded `假如`)
     - `exemplification_citation` <-> atlas `ExemplarHead`
   - Evaluation extracts a local clause window around `char_offset_in_snippet` (bounded by Chinese sentence/clause punctuation `[。！？；，、：「」『』（）\n>]`) and runs `dispatch_clause`.
   - Measures:
     - **Rule 2 Integrity Rate (`bps`):** fraction of instances that either resolve to a valid slot/guard or honestly emit `?op_如` (must be `10000 bps`).
     - **Resolution Rate (`bps`):** fraction of the `24` instances receiving a non-abstained `如` sense.
     - **Accuracy on Resolved (`bps`):** fraction of resolved instances matching the gold `如` sense.
     - **Overall Strict Accuracy (`bps`):** fraction of all `24` instances whose dispatched sense matches the gold `如` sense (abstained `?op_如` counts as honest abstention in integrity, but NOT as resolved match in strict accuracy!).
2. **A2 (`target_characters`, `N = 265` instances across `11` glyphs):**
   - **In-Atlas Subset (`生`, `24` instances):** `generate_produce_arise`, `living_vitality_existence`, `raw_nascent_scholar` evaluated against `slot_fiber_dispatch` (`ActionVerb`/`DomainOp`, `CarrierNoun`/`生命`/`众生`, `S3` `生生`, vs. honest `ABSTAIN_BARE` when unslotted, and out-of-domain sense `raw_nascent_scholar` e.g. `书生`/`先生` which is outside the 3-fiber mathematical/process atlas!).
   - **Out-of-Atlas Control Subset (`通, 理, 打, 开, 合, 道, 花, 白, 干, 别`, `241` instances):** verifies `0 bps` false in-atlas glyph claims (`10000 bps` out-of-atlas abstention).
3. **A3 (`failure_boundaries`, `10` passages):** qualitative boundary verification (superposition, poetic resonance, `如` preservation).

### Suite B: `experiments/strong-character-blind-trial/` Held-Out Classical Corpora
Loaded strictly read-only via `run_blind_trial.load_held_out_corpora` (`1,885` zero-leakage units across `zhonglun-2`, `chengweishi`, `wujiaozhang-liuxiang`, `waizhuan-5`, `xunzi-zhengming_unseen`, `mojing_unseen`):
1. **B1 (Held-Out `如` Resolution & Rule 2 Preservation):**
   - Evaluates every unit containing `如` across the 6 held-out corpora.
   - Reports exact count of `如` occurrences, breakdown by dispatched slot (`CondHead`, `RelPred`, `ExemplarHead`, `AdverbMod`, atomic guard `如实`/`如是`/`假如`, vs. bare `?op_如`), and verifies `10000 bps` Rule 2 preservation (no `如` silently dropped or overwritten).
2. **B2 (Bare-Homograph Abstention & Context-Free vs. Slot-Driven Disambiguation):**
   - Evaluates the `SCH1` L2b deterministic stratified sample (`SEED = 20261208`) for the atlas-covered homographs `{当, 生, 用}`, comparing:
     - **Before:** `before_monosemous_baseline` (zero abstention, high bare-homograph collision rate).
     - **After:** `slot_fiber_dispatch` (slot-driven resolution + `MetaFork` / `ABSTAIN_BARE` abstention on unslotted bare occurrences).
   - Also measures global bare-homograph abstention counts across all occurrences of the 28 glyphs in the `1,885` held-out units.
3. **B3 (`FW2` Stratum Isolation & Detection Audit):**
   - Compares `before_fw2_naive` vs. `slot_fiber_dispatch` across all `1,885` held-out units (segmented by `classify_class`: structural `甲/乙/丙一` vs. evaluative `丁` vs. unannotated `waizhuan-5`).
   - Checks:
     - `10000 bps` `forbid_lean_anchors == true` enforcement on every `S3`/`U` dispatch.
     - False-positive reduction on `S1` safe compounds (`定义`, `非常`, `相当`, `生命`, `众生`).
     - Detection of genuine `S3` triggers (`应当`, `应该`, `仁`, `义`, `欲`, `敢`, `勿`, `宜`, `生生`, `自强`) and bare `当`/`常` `MetaFork` ambiguities.

---

## 3. Pre-Registered Falsification Thresholds & Failure Walls

| Gate ID | Condition (in `bps`, `10000 = 100.00%`) | Failure Wall Tag if Violated |
|---|---|---|
| `T1_RU_INTEGRITY` | `ru_rule2_preservation_bps == 10000` on both Suite A (`24`) and Suite B (all held-out `如`) | `DEFEATED_RULE2_VIOLATION` (Hard Fail) |
| `T1_RU_PROBE_ACC` | On `sense_annotations.json` `如` (`24`): `strict_accuracy_bps >= 6500` AND `resolved_accuracy_bps >= 7500` AND `strict_accuracy_bps > before_strict_bps + 5000` | `DEFEATED_RU_PROSE_WALL` (openly recorded wall for free-form prose / multi-clause `如`) |
| `T2_OUT_OF_ATLAS` | `out_of_atlas_abstention_bps == 10000` across the `241` non-atlas instances in Suite A2 | `DEFEATED_ATLAS_LEAK` (Hard Fail) |
| `T2_SCH1_HOMOGRAPH` | On `SCH1` L2b `{当, 生, 用}`: `after_accuracy_bps >= 7500` AND `after_accuracy_bps >= before_accuracy_bps + 2000`; AND if global held-out bare abstention rate `>= 1500 bps` | `DEFEATED_BARE_HOMOGRAPH_WALL` (expected honest ceiling on bare classical prose) |
| `T3_FW2_ISOLATION` | `fw2_forbid_lean_anchors_bps == 10000` (`0` Lean anchor leaks across all `1,885` units + Suite A) | `DEFEATED_FW2_ANCHOR_LEAK` (Hard Fail) |
| `T4_CERT_LOCK` | `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"` | Hard Fail |
