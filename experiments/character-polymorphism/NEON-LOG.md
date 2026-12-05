# CP1 M2 Empirical Extraction & Confounder Audit Log (`NEON-LOG.md`)

**Milestone:** M2 — Reproducible Empirical Extraction Pipeline & Tests (`CP1: Mathematical & Empirical Laws of Chinese Character Polysemy / Polymorphism`)  
**Date:** 2026-12-05  
**Seed:** `20261205` (`window=5`, `dim=32`, `min_domain_count=5`)  
**Rule 7 Hygiene:** Relative repository paths only; zero local-home absolute paths embedded.

---

## 0. Gemini 4 Neon (`neon`) Session Record

- **Conversation ID:** `ef83c10b-36a4-42f4-af8c-bcbbf1f30046`
- **Model / Effort Tier:** `gemini-4-neon-high` (`desktop new high`)
- **Prompt Scope:** End-to-end M2 design, grounded corpus extraction & annotation verification, pure Python `3.11.2` stdlib (`-B -O`-safe, zero bare `assert`s, zero network, `--seed 20261205`), dual-script (`開->开`, `別->别`, `{乾,幹}->干` + `干/乾/幹` confounder ablation), Rule 2 `min_domain_count = 5` `unmapped_yet` boundary (`打`, `花`, `如`/`如同` aligned with `daoli-glyph-dag.json` `v2.5.0`), Prediction 1 (5-fold/LOO CV + spherical k-means conditional entropy + shuffled null + window ablation $w \in \{1,2,5,10\}$), Prediction 2 (domain-residual $\rho_1$, $\tilde{\rho}_1$, SVD-32 $\tilde{\rho}_1$, mean pairwise cosine, LODO transfer cosine, parallel-shift alignment, domain/frequency-matched null), exact $\binom{11}{4}=330$ permutation & Mann–Whitney U tests, and honest negative/failure-boundary logging.
- **Neon Verdict:** `PASSED` (`RUN_STATE_IDLE` after `193` steps) — all 12 `-B -O` unit tests pass, `extract_polysemy.py --check` exits 0 (`675` documents, `4,015,937` CJK characters, `265` target instances + `24` `如` instances + `10` failure-boundary passages, 100% verbatim-verified), Prediction 1 confirms Law 1 symmetry (`p = 0.9152`), Prediction 2 separates polymorphic operators from accidental homonyms on SVD-32 $\tilde{\rho}_1$ (`p = 0.0030`, $r = +1.000$) and `parallel_shift_alignment` (`p = 0.0091`, $r = +0.857$) while retaining significance in the matched-frequency `m=5` subset (`p = 0.0119`), and unprojected sparse-PPMI borderline/negative results (`p = 0.1030`–`0.2697`) and partial frequency correlation (`Spearman = +0.8818` on `parallel_shift_alignment`) are logged openly.

---

## 1. Verified Local Runtime & Corpus Environment Probe

Probed directly via `python3 -B -O experiments/character-polymorphism/corpus_loader.py --corpus-root .`:

| Check | Verified Value |
|---|---|
| Python version | `3.11.2` (`optimize_flag = 1` under `-B -O`) |
| `numpy` | `absent` |
| `torch` | `absent` |
| `transformers` | `absent` |
| `sklearn` | `absent` |
| `scipy` | `absent` |
| Stdlib-only verified | `true` (zero third-party imports, zero network calls, zero bare `assert`s) |
| Total local documents loaded | `675` |
| Total CJK characters loaded | `4,015,937` |
| Domain breakdown | `classical_philosophy`: `302` docs (`2,876,061` CJK); `classical_medicine_history`: `110` docs (`545,831` CJK); `classical_poetry_lit`: `50` docs (`170,368` CJK); `modern_formal_alignment`: `69` docs (`359,047` CJK); `vernacular_dialogue`: `144` docs (`64,630` CJK) |
| Grounded verbatim annotations | `265` target instances across 11 chars (`>= 24`/char, `>= 3` senses/char, `>= 5`/sense) + `24` `如` boundary-probe instances + `10` verbatim failure-boundary passages (100% machine-verified as exact substrings of their cited local corpus files) |

---

## 2. Session Review & Confounder Audit

### 2.1 Audit of Annotation Grounding & Leakage Hygiene
- **Zero fabricated text:** Every annotated snippet in `sense_annotations.json` (`299` total passages) is machine-verified by `test_character_polymorphism.py` to occur verbatim inside its cited local corpus file (`corpus_file`).
- **False-boundary regex audit (caught & fixed during curation):** Initial regex mining produced four cross-word false-boundary matches (`十分理會` matching `分理`, `天理事理` matching `理事`, `分别人品` matching `别人`, and `如得慈親`/`誠如所疑` entering conditional `如`). All four patterns were tightened with explicit compound boundaries and negative lookbehinds, and duplicate snippets across overlapping editions (`R5BU001.txt` vs `FO1-S-CY.txt`, `chuanxilu-shang.json` vs `RU2-S-S10.txt`) were eliminated via core-substring deduplication.
- **MediaWiki hygiene catch:** `傷寒論.json` contained MediaWiki language-conversion markup (`-{朮}-`, `-{斗}-`) and two scraped files (`V4MO003.txt`, `V4SO005.txt`) contained CSS/navigation headers. Both were stripped deterministically in `corpus_loader.py` before feature extraction.
- **Zero label leakage in Prediction 1:** Instance context vectors use only unsupervised corpus IDF weights and unsupervised per-character Gram SVD (`dim <= 32`); stratified 5-fold and LOO classifiers build centroids/neighbors strictly inside each training fold.

### 2.2 Prediction 1 Audit (Contextual Side-Information Decoding — Law 1)
- **Main finding:** All 11 target characters (`通, 理, 生, 打, 开, 合, 道, 花, 白, 干, 别`) and `如` substantially outperform their context-shuffled null on stratified 5-fold CV (`0.458`–`0.833` vs null `0.272`–`0.349`).
- **Pre-registered Law 1 symmetry confirmed:** Polymorphic ($n=7$, mean 5-fold acc `0.6607`, LOO `0.6607`) and Accidental Homonym ($n=4$, mean 5-fold acc `0.6700`, LOO `0.6800`) do **not** separate on Prediction 1 (exact 330-split two-sided perm $p = 0.9152$ on 5F acc, $p = 0.6091$ on LOO acc, $p = 0.2848$ on $\hat{H}_{\text{norm}}$).
- **Honest window-ablation finding ($w \in \{1, 2, 5, 10\}$):** Mean 5-fold CV accuracy is slightly higher at narrow lexical-compound windows (`w=1: 0.6756`, `w=2: 0.6712`) than wide windows (`w=5: 0.6338`, `w=10: 0.6305`), reflecting that Chinese disambiguation is heavily concentrated in immediate adjacent characters (`L1/R1`, `L2/R2`) while wider bag-of-character windows in terse Classical prose add topical dilution. Conversely, truncated-context collisions remain real on symmetric frames such as `自开自落` (`FB08`, where `w=1` sees only `自_自`).
- **Honest clustering caveat:** On `n = 24` sparse snippets per character, unsupervised spherical k-means achieves strong entropy drop on sharply lexicalized items (`打`: $\hat{H}_{\text{norm}} = 0.504$ vs null `0.913`; `花`: `0.652` vs `0.849`; `白`: `0.660` vs `0.885`), but remains near null on high-frequency philosophical terms (`道`: `0.964`, `理`: `0.936`) whose senses co-occur in the same philosophical register (consistent with Failure Boundary 4 / superposition).

### 2.3 Prediction 2 Audit (Shared Low-Rank Operator Axis — Law 2) & Frequency Confounder Check
Exact $\binom{11}{4} = 330$ permutation and Mann–Whitney U comparison of Polymorphic ($n=7$) vs. Homonym ($n=4$):

| Metric | Poly ($n=7$) | Hom ($n=4$) | Exact Perm $p$ (1-sided) | MWU $U$ / 28 | Rank-Biserial $r$ | Verdict |
|---|---:|---:|---:|---:|---:|---|
| `rho_tilde_1_svd32` (Jacobi SVD-32) | `0.2845` | `0.1655` | `0.0030` | `28.0` | `+1.0000` | **Strong separation** (1/330 exact) |
| `parallel_shift_alignment` | `0.1003` | `0.0438` | `0.0091` | `26.0` | `+0.8571` | **Strong separation** (3/330 exact) |
| `rho_tilde_1` (unprojected sparse PPMI) | `0.0523` | `0.0385` | `0.1030` | `17.0` | `+0.2143` | **Honest negative/borderline** ($p \ge 0.05$) |
| `excess_rho_tilde_1_over_null` (sparse) | `0.0168` | `0.0118` | `0.1636` | `15.0` | `+0.0714` | **Honest negative** ($p \ge 0.05$) |
| `mean_pairwise_cosine` (sparse) | `0.0391` | `0.0325` | `0.2030` | `16.0` | `+0.1429` | **Honest negative** ($p \ge 0.05$) |
| `lodo_transfer_cosine` (sparse) | `0.0707` | `0.0612` | `0.2697` | `14.0` | `+0.0000` | **Honest negative** ($p \ge 0.05$) |

**Why unprojected sparse PPMI fails while SVD-32 & parallel-shift succeed:**
- Across 2,000+ years of register shift (Pre-Qin Classical `於/之/也` vs Modern Alignment `的/与/通过`), surface character collocates in 1,200-dimensional sparse PPMI space are nearly orthogonal across eras (`mean_pairwise_cosine` in `0.013`–`0.055`), drowning out cross-domain operator alignment.
- Projecting onto the shared `dim=32` global Jacobi SVD subspace (`rho_tilde_1_svd32`: $p = 0.0030$, $r = +1.000$) or comparing paired domain shifts against background register shifts (`parallel_shift_alignment`: $p = 0.0091$, $r = +0.857$) removes surface register orthography and cleanly separates polymorphic operators from accidental homonyms.

**Frequency-confounder audit (critical check):**
- Across all 11 targets, Spearman correlation with `log(corpus_count)` is:
  - `rho_tilde_1` (sparse): `-0.1455`
  - `mean_pairwise_cosine` (sparse): `-0.0455`
  - `lodo_transfer_cosine` (sparse): `-0.0091`
  - `rho_tilde_1_svd32`: `+0.4727`
  - `parallel_shift_alignment`: `+0.8818`
- **Matched-frequency sensitivity test (`count >= 1,500`, `m_domains = 5` for all 9 chars: Polymorphic $n=6$ `{通,理,生,开,合,道}` vs Homonym $n=3$ `{白,干,别}`):**
  - `rho_tilde_1_svd32`: `poly6 = 0.2777` vs `hom3 = 0.2074`, $U = 18/18$, $r = +1.000$, exact permutation $p = 1/84 = 0.0119$.
  - `parallel_shift_alignment`: `poly6 = 0.1085` vs `hom3 = 0.0521`, $U = 18/18$, $r = +1.000$, exact permutation $p = 1/84 = 0.0119$.
  - `rho_tilde_1` (unprojected sparse): `poly6 = 0.0484` vs `hom3 = 0.0461`, $U = 7/18$, $r = -0.222$, $p = 0.4048$.
- Furthermore, low-frequency polymorphic `打` (`247` hits, `m=3`) still exceeds all four homonyms on `rho_tilde_1_svd32` (`0.3256` vs max homonym `0.2293`), and mid-frequency `开` (`1,997` hits) beats higher-frequency homonyms `白` (`3,969`) and `别` (`4,772`) on both `rho_tilde_1_svd32` and `parallel_shift_alignment`.
- **Audit conclusion:** Frequency contributes estimation-variance smoothing to `parallel_shift_alignment` (Spearman `+0.8818`, logged honestly as a partial confounder), **yet** within the matched-frequency `m=5` subset both `rho_tilde_1_svd32` and `parallel_shift_alignment` retain perfect rank separation ($p = 0.0119$, $r = +1.000$).

### 2.4 Dual-Script & Rule 2 Boundary Audits
1. **`干` / `乾` / `幹` Script-Merger Ablation:** Unmerging canonical `干` (`1,756` hits, `m=5`) reveals severe register skew: raw `乾` (`883` hits) has `0` hits in `vernacular_dialogue` (`unmapped_yet`, `m=4`, $\tilde{\rho}_1 = 0.0358$), raw `幹` (`187` hits) has `0` hits in both `modern_formal_alignment` and `vernacular_dialogue` (`unmapped_yet`, `m=3`, $\tilde{\rho}_1 = 0.0293$), while raw `干` (`686` hits, `m=5`) absorbs all three etymons in modern Simplified text.
2. **`打` & `花` Sparse-Stratum Rule 2 Check:** `打` has `0` hits in `classical_medicine_history` and `1` hit in `classical_poetry_lit`; `花` has `1` hit in `vernacular_dialogue`. All three strata are explicitly tagged `unmapped_yet` (`依然未知`) with zero division-by-zero errors and zero 1-token centroid extrapolations.
3. **`如` (`v2.5.0 unmapped_yet`) Boundary Probe:** `32,704` occurrences across all 5 domains, highest Prediction 1 accuracy (`0.833` vs null `0.326`), `parallel_shift_alignment = 0.1307`, `rho_tilde_1_svd32 = 0.2580` — empirically corroborating `daoli-glyph-dag.json` v2.5.0's refusal to mark `如` as "deadwood".

---

## 3. Verification Receipts

- `python3 -B -O experiments/character-polymorphism/extract_polysemy.py --corpus-root . --annotations experiments/character-polymorphism/sense_annotations.json --out-json experiments/character-polymorphism/results/polysemy_empirical_results.json --out-md experiments/character-polymorphism/results/SUMMARY.md --window 5 --dim 32 --seed 20261205 --check` -> **EXIT 0**
- `python3 -B -O -m unittest experiments/character-polymorphism/test_character_polymorphism.py -v` -> **12 tests, OK (EXIT 0)**
- Rule 7 zero local-home path leak check across all 8 M2 files -> **PASSED (0 leaks)**

---

## 4. M3 Full-Picture Placement & Cross-Session Synthesis Record

- **Milestone:** M3 — Full-Picture Placement Documentation & Cross-Session Synthesis (`CP1`)
- **Date:** 2026-12-05
- **Conversation ID:** `eb36c9a6-007b-415f-9922-4b7ce7bc1087`
- **Exclusive M3 Targets Written:**
  - `theories/becoming/CHARACTER-POLYMORPHISM.md` (new bilingual English placement doc)
  - `theories/becoming/CHARACTER-POLYMORPHISM.zh.md` (new bilingual Chinese placement doc)
  - `experiments/character-polymorphism/NEON-LOG.md` (strictly appended Section 4; M2 lines 1–94 preserved byte-for-byte)
- **Safety & Isolation Verification:**
  - Zero `lean` or `lake` commands executed (respecting `CC1`/`MC1` host swap throttling; live Lake build & receipt generation deferred to M4).
  - Zero writes outside the isolated APFS CoW worktree; zero edits to frozen kernel paths, `lakefile.toml`, or global hotspots.
  - Rule 7 local-home path leak check across all 3 M3 targets (`CHARACTER-POLYMORPHISM.md`, `CHARACTER-POLYMORPHISM.zh.md`, `NEON-LOG.md`): **0 leaks** (relative repository links only).
- **Verbatim Cross-Check Audit Summary:**
  - **M1 Lean 4 declarations verified verbatim** against `CharacterPolymorphism/Core.lean` (`21` expected core theorems, `0`-axiom `Init` + `Becoming.*` + `GenerativeViability.Core`), `CharacterPolymorphism/InformationBounds.lean` (`10` expected info-bound theorems over Mathlib + `OperationalSpace.RelativeEntropyDPI` + `Becoming.FreeEnergy`), `CharacterPolymorphism.lean` (`MasterSynthesisWitness`, `character_polymorphism_master_synthesis`), and `check_character_polymorphism.py` (Gates 2/3a/3b/4).
  - **M2 empirical metrics & failure boundaries verified verbatim** against `results/polysemy_empirical_results.json`, `results/SUMMARY.md`, and `NEON-LOG.md` §§0–3: `675` docs, `4,015,937` CJK chars, `265` target + `24` `如` + `10` failure-boundary verbatim passages (`FB01`–`FB10`), P1 symmetry (`0.6607` vs `0.6700`, 2-sided $p = 0.9152$), P2 separation (`rho_tilde_1_svd32`: `0.2845` vs `0.1655`, $p = 0.0030$, $U = 28/28$, $r = +1.000$; `parallel_shift_alignment`: `0.1003` vs `0.0438`, $p = 0.0091$, $U = 26/28$, $r = +0.857$; matched-frequency `m=5` subset `poly6` vs `hom3` $p = 1/84 = 0.0119$, $r = +1.000$), sparse-PPMI negative/borderline results ($p = 0.1030$–`0.2697`), window ablation ($w=1$ `0.6756` $\ge$ $w=5$ `0.6338`), `干/乾/幹` ablation (`1,756` vs `686`/`883`/`187`), `打`/`花` `unmapped_yet` strata, and `如` probe (`32,704` hits, `cv5_accuracy = 0.833`, `parallel_shift_alignment = 0.1307`, `rho_tilde_1_svd32 = 0.2580`).
  - **Cross-session alignment verified** across `WISDOM-KERNEL.md` / `DAOLI-ROSETTA.md` (`K1`, `K3`, `K5`, `K6`), `SeeingTheWay.Glyphs.«穿透明律»`, `a3092101` (`daoli-glyph-dag.json` `v2.5.0`, `"unmapped_yet": "如"`), `CGG4` (`PluralClassicalGrammar.lean`: `context_indexed_gloss_sound`, `single_mapping_inconsistent_across_traditions`, `ruo_single_mapping_inconsistent`, `RolePred`/`GfpRedup`/`Putative`/`DistCross`), `CGG7` (`FormalChineseContract`), `BC1` (`BoundaryCalculusCore` 6×12 + 65 words + `reserve_only_checker_blind_to_higher_order_collapse`), `LU1` (`DaoliGrammar` single-`lakefile.toml` unification), and `NDB1` (`NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md`, `(字, 位)` + `零字位`, `Erlangen G0–G5`, `Tier A → B → C`, 16 dual-face FW2 glyphs & 8 domain-hijacked Tier-B process glyphs) as empirical-formal twin halves for **CC1 Wave D**.


---

## 5. M1 Lean 4 Formalization & Verification Receipt Record

- **Milestone:** M1 — Lean 4 Formalization (`CharacterPolymorphism`), Hardened `-O`-Safe Verifier & Tamper Suite (`CP1`)
- **Date:** 2026-12-05
- **Conversation ID:** `b33d462b-eff9-4b7b-9500-3ceaadc2feac`
- **Model / Effort Tier:** `gemini-4-neon-xhigh` (`desktop new xhigh`)
- **Formalization & Verifier Artifacts:**
  - `experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism/Core.lean` (`32` authored theorem constants, `86` authored defs/types, `0` authored axioms `[]`, `Init` + `Becoming.*` + `GenerativeViability.Core` only, zero Mathlib in transitive closure)
  - `experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism/InformationBounds.lean` (`28` authored theorem constants, Mathlib + `OperationalSpace.RelativeEntropyDPI` + `Becoming.FreeEnergy`, standard `[Classical.choice, Quot.sound, propext]` only)
  - `experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism.lean` (`7` authored theorem constants including `character_polymorphism_master_synthesis` and `MasterSynthesisWitness`, standard `[Classical.choice, Quot.sound, propext]` only)
  - `experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/check_character_polymorphism.py` & `test_character_polymorphism_tampers.py`
  - `experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/character-polymorphism-verification.json`
- **Verification Receipts:**
  - Single-slot `lake +leanprover/lean4:v4.30.0-rc2 build CharacterPolymorphism`: **PASSED** (`3457` jobs, `0` errors, `0` warnings, `0` `sorry`).
  - `python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/check_character_polymorphism.py --with-tampers`: **PASSED** (`12/12` tamper tests passed; `status: "passed"`, `tampers_checked: true`, `67` authored theorems / `166` authored declarations; Gate 2, Gate 3a, Gate 3b, Gate 4 compliant).
  - `python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/check_character_polymorphism.py --check-only`: **PASSED** (`utc: 20261204T221549.678846Z`, `frozen_paths_checked_untouched: true`).
  - Rule 7 local-home path leak check across M1/M3 docs and verification log: **0 leaks**.
