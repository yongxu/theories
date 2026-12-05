# CP1 Empirical Results Summary: Chinese Character Polysemy / Polymorphism

- **Schema:** `character-polymorphism-empirical/1`
- **Parameters:** `window=5`, `dim=32`, `seed=20261205`, `min_domain_count=5`
- **Runtime Environment:** Python `3.11.2` (`-O=1`), stdlib-only verified (`True`): `numpy=absent`, `torch=absent`, `transformers=absent`, `sklearn=absent`, `scipy=absent`
- **Local Corpus Loaded:** `685` documents, `4,037,074` CJK characters across 5 domains (zero network access).
- **Grounded Annotations:** `265` verbatim instances across 11 target characters + `24` instances for `如` (`v2.5.0 unmapped_yet`) + `10` verbatim failure-boundary passages.

## 1. Local Corpus Coverage & Rule 2 `unmapped_yet` (`依然未知`) Audit

| Domain | Documents | CJK Chars |
|---|---:|---:|
| `classical_philosophy` | 302 | 2,876,061 |
| `classical_medicine_history` | 110 | 545,831 |
| `classical_poetry_lit` | 50 | 170,368 |
| `modern_formal_alignment` | 76 | 379,126 |
| `vernacular_dialogue` | 147 | 65,688 |

### Rule 2 Sparse / Zero-Hit Strata (`count < 5` -> `unmapped_yet`, never deadwood)

- `打` in `classical_medicine_history`: count = `0` -> `unmapped_yet` (依然未知 (0 hits in local corpus stratum; Rule 2 prohibits deadwood inference))
- `打` in `classical_poetry_lit`: count = `1` -> `unmapped_yet` (insufficient_sample / unmapped_yet (count=1 < min_domain_count=5))
- `花` in `vernacular_dialogue`: count = `1` -> `unmapped_yet` (insufficient_sample / unmapped_yet (count=1 < min_domain_count=5))

## 2. Prediction 1 — Contextual Separability & Conditional Entropy (Law 1)

*Pre-registered note:* Law 1 predicts contextual separability and low conditional entropy for **both** surviving polymorphic characters and accidental homonyms; Prediction 2 is the primary separator between true polymorphism and accidental homonymy.

| Char | Group | N | Senses | 5-Fold Acc | 5-Fold F1 | LOO Acc | Null 5F Acc | $H_{\text{marg}}$ (bits) | $\hat{H}(M\mid s,C)$ | $\hat{H}_{\text{norm}}$ | Null $\hat{H}_{\text{norm}}$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `通` | polymorphic | 24 | 3 | 0.750 | 0.750 | 0.708 | 0.340 | 1.585 | 1.410 | 0.890 | 0.900 |
| `理` | polymorphic | 24 | 3 | 0.625 | 0.627 | 0.583 | 0.340 | 1.585 | 1.484 | 0.936 | 0.908 |
| `生` | polymorphic | 24 | 3 | 0.750 | 0.743 | 0.750 | 0.349 | 1.585 | 1.277 | 0.806 | 0.918 |
| `打` | polymorphic | 24 | 3 | 0.708 | 0.706 | 0.708 | 0.311 | 1.585 | 0.723 | 0.456 | 0.911 |
| `开` | polymorphic | 24 | 3 | 0.625 | 0.593 | 0.625 | 0.303 | 1.585 | 1.386 | 0.875 | 0.899 |
| `合` | polymorphic | 24 | 3 | 0.708 | 0.706 | 0.708 | 0.299 | 1.585 | 1.436 | 0.906 | 0.917 |
| `道` | polymorphic | 24 | 3 | 0.458 | 0.471 | 0.542 | 0.336 | 1.585 | 1.422 | 0.897 | 0.909 |
| `花` | homonym | 25 | 4 | 0.680 | 0.698 | 0.720 | 0.271 | 1.987 | 1.252 | 0.630 | 0.853 |
| `白` | homonym | 24 | 3 | 0.708 | 0.698 | 0.667 | 0.336 | 1.585 | 1.021 | 0.644 | 0.888 |
| `干` | homonym | 24 | 3 | 0.625 | 0.598 | 0.625 | 0.340 | 1.585 | 1.358 | 0.857 | 0.921 |
| `别` | homonym | 24 | 3 | 0.625 | 0.626 | 0.708 | 0.325 | 1.585 | 1.488 | 0.939 | 0.895 |
| `如` | probe (`v2.5.0`) | 24 | 3 | 0.833 | 0.838 | 0.750 | 0.325 | 1.585 | 1.294 | 0.817 | 0.907 |

### Context-Window Ablation ($w \in \{1, 2, 5, 10\}$)

| Window $w$ | Mean 5F Acc (All 11) | Mean 5F Acc (Poly $n=7$) | Mean 5F Acc (Hom $n=4$) | Mean $\hat{H}_{\text{norm}}$ (All 11) |
|---:|---:|---:|---:|---:|
| `1` | 0.6756 | 0.6667 | 0.6913 | 0.7529 |
| `2` | 0.6712 | 0.6607 | 0.6896 | 0.7324 |
| `5` | 0.6414 | 0.6250 | 0.6700 | 0.8200 |
| `10` | 0.6229 | 0.6131 | 0.6400 | 0.8129 |

## 3. Prediction 2 — Shared Low-Rank Operator Direction Across Domains (Law 2)

Domain-residual vectors $\tilde{v}_{s, d_k} = \text{unit}(\mu(s, d_k) - \mu_{\text{bg}}(d_k))$ over all eligible domains (`count >= 5`), controlling mechanical $1/m$ inflation via $\tilde{\rho}_1 = (\rho_1 - 1/m)/(1 - 1/m)$.

| Char | Group | Corpus Hits | $m_{\text{dom}}$ | Raw $\rho_1$ | Excess $\tilde{\rho}_1$ | Null $\tilde{\rho}_1$ | Mean Pair Cos | LODO Transfer Cos | Parallel Shift Cos | $\tilde{\rho}_1$ (SVD-32) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `通` | polymorphic | 4,447 | 5 | 0.2343 | 0.0429 | 0.0308 | 0.0329 | 0.0632 | 0.0995 | 0.2950 |
| `理` | polymorphic | 8,511 | 5 | 0.2325 | 0.0406 | 0.0295 | 0.0374 | 0.0710 | 0.0994 | 0.2778 |
| `生` | polymorphic | 26,670 | 5 | 0.2445 | 0.0557 | 0.0302 | 0.0326 | 0.0633 | 0.1268 | 0.2844 |
| `打` | polymorphic | 251 | 3 | 0.3776 | 0.0664 | 0.0545 | 0.0497 | 0.0697 | 0.0507 | 0.3164 |
| `开` | polymorphic | 2,040 | 5 | 0.2383 | 0.0479 | 0.0299 | 0.0324 | 0.0625 | 0.0949 | 0.2355 |
| `合` | polymorphic | 5,508 | 5 | 0.2336 | 0.0420 | 0.0316 | 0.0347 | 0.0662 | 0.1073 | 0.2621 |
| `道` | polymorphic | 15,519 | 5 | 0.2338 | 0.0423 | 0.0308 | 0.0403 | 0.0762 | 0.1087 | 0.3299 |
| `花` | homonym | 222 | 4 | 0.2620 | 0.0159 | 0.0135 | 0.0133 | 0.0227 | 0.0190 | 0.0394 |
| `白` | homonym | 3,974 | 5 | 0.2343 | 0.0429 | 0.0313 | 0.0411 | 0.0778 | 0.0399 | 0.1730 |
| `干` | homonym | 1,768 | 5 | 0.2355 | 0.0444 | 0.0309 | 0.0411 | 0.0776 | 0.0550 | 0.2208 |
| `别` | homonym | 4,790 | 5 | 0.2346 | 0.0433 | 0.0307 | 0.0318 | 0.0613 | 0.0594 | 0.2385 |
| `如` | probe (`v2.5.0`) | 32,725 | 5 | 0.2398 | 0.0498 | 0.0297 | 0.0309 | 0.0599 | 0.1297 | 0.2525 |

## 4. Exact Statistical Tests: Polymorphic ($n=7$) vs. Accidental Homonym ($n=4$)

All tests enumerate all $\binom{11}{4} = 330$ exact splits (no asymptotic normal approximation).

| Metric | Dir | Poly Mean | Hom Mean | Diff (Poly − Hom) | Exact Perm $p$ (1-sided) | Exact Perm $p$ (2-sided) | MWU $U$ | Rank-Biserial $r$ | Exact MWU $p$ (1-sided) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `prediction_1_cv5_accuracy` | `greater` | 0.6607 | 0.6596 | +0.0011 | 0.4848 | 1.0000 | 17.0 | +0.2143 | 0.3485 |
| `prediction_1_loo_accuracy` | `greater` | 0.6607 | 0.6800 | -0.0193 | 0.7121 | 0.6091 | 12.0 | -0.1429 | 0.6727 |
| `prediction_1_H_norm_k_matched` | `less` | 0.8236 | 0.7674 | +0.0562 | 0.7212 | 0.5606 | 17.0 | +0.2143 | 0.7364 |
| `prediction_2_rho_tilde_1` | `greater` | 0.0483 | 0.0366 | +0.0116 | 0.1061 | 0.1788 | 17.0 | +0.2143 | 0.3242 |
| `prediction_2_raw_rho_1` | `greater` | 0.2564 | 0.2416 | +0.0148 | 0.4879 | 0.8515 | 11.0 | -0.2143 | 0.7364 |
| `prediction_2_mean_pairwise_cosine` | `greater` | 0.0371 | 0.0318 | +0.0053 | 0.2182 | 0.4303 | 16.0 | +0.1429 | 0.3939 |
| `prediction_2_lodo_transfer_cosine` | `greater` | 0.0674 | 0.0599 | +0.0076 | 0.3030 | 0.5636 | 14.0 | +0.0000 | 0.5364 |
| `prediction_2_parallel_shift_alignment` | `greater` | 0.0982 | 0.0433 | +0.0549 | 0.0091 | 0.0091 | 26.0 | +0.8571 | 0.0121 |
| `prediction_2_excess_rho_tilde_1_over_null` | `greater` | 0.0144 | 0.0100 | +0.0044 | 0.1606 | 0.2788 | 15.0 | +0.0714 | 0.4636 |
| `prediction_2_rho_tilde_1_svd32` | `greater` | 0.2859 | 0.1679 | +0.1179 | 0.0061 | 0.0061 | 27.0 | +0.9286 | 0.0061 |

## 5. Confounder Ablations

### 5.1 `干` / `乾` / `幹` Traditional-vs-Simplified Script-Merger Ablation

| Form | Total Raw Hits | $m_{\text{dom}}$ | Raw $\rho_1$ | Excess $\tilde{\rho}_1$ | Mean Pair Cos | LODO Transfer Cos | `unmapped_yet` Strata |
|---|---:|---:|---:|---:|---:|---:|---|
| `干` (canonical merged) | 1,768 | 5 | 0.2355 | 0.0444 | 0.0411 | 0.0776 | [] |
| `干` (raw) | 698 | 5 | 0.2355 | 0.0444 | 0.0405 | 0.0766 | [] |
| `乾` (raw) | 883 | 4 | 0.2776 | 0.0367 | 0.0342 | 0.0575 | ['vernacular_dialogue'] |
| `幹` (raw) | 187 | 3 | 0.3526 | 0.0290 | 0.0271 | 0.0379 | ['modern_formal_alignment', 'vernacular_dialogue'] |

### 5.2 `打` Sparse-Stratum Check & `如` (`v2.5.0 unmapped_yet`) Boundary Probe

- **`打`:** `m_domains = 3` (`['classical_philosophy', 'modern_formal_alignment', 'vernacular_dialogue']`); excluded strata (`classical_medicine_history` count=0, `classical_poetry_lit` count=1) are explicitly tagged `unmapped_yet` (`依然未知`) under Rule 2.
- **`如` (`v2.5.0 unmapped_yet`):** Occurs `32,725` times across all 5 domains (`m_domains = 5`), achieving Prediction 1 5-fold CV accuracy `0.833` (null `0.325`), $\hat{H}_{\text{norm}} = 0.817$, and Prediction 2 $\tilde{\rho}_1 = 0.0498$ (null `0.0297`), LODO transfer cosine `0.0599` — empirically confirming that `如`/`如同`/`例如` carries strong structured context-governed regularity rather than 'deadwood'.

## 6. Failure Boundaries & Honest Negative Findings (Rule 2)

- Pre-registered Law 1 expectation confirmed (no poly-vs-hom gap on P1): Prediction 1 5-fold CV accuracy does not separate polymorphic vs homonym controls (two-sided exact perm p=1.0000); both groups achieve contextual disambiguation.
- Honest negative/borderline result on Prediction 2 rho_tilde_1: one-sided exact permutation p=0.1061 (>= 0.05 at n=7 vs n=4).
- Honest negative/borderline result on Prediction 2 mean pairwise cosine: one-sided exact permutation p=0.2182 (>= 0.05 at n=7 vs n=4).
- Honest negative/borderline result on Prediction 2 LODO transfer cosine: one-sided exact permutation p=0.3030 (>= 0.05 at n=7 vs n=4).
- Rule 2 sparse-stratum boundary for polymorphic '打': m_domains=3, unmapped_yet strata=['classical_medicine_history', 'classical_poetry_lit'] (never treated as deadwood).
- Rule 2 sparse-stratum boundary for homonym '花': m_domains=4, unmapped_yet strata=['vernacular_dialogue'] (never treated as deadwood).
- Honest window-ablation finding: w=1 mean 5-fold CV accuracy (0.676) is >= w=5 (0.641) on compound-anchored Chinese expressions where immediate adjacent characters (L1/R1) carry most disambiguation signal, while wider windows (w=10: 0.623) introduce background context dilution.

### Verbatim Failure-Boundary Passages

| ID | Char | Failure Type | Domain | Corpus File | Verbatim Snippet |
|---|---|---|---|---|---|
| `FB01_classical_superposition_daokedao` | `道` | `controlled_high_dim_superposition` | `classical_philosophy` | `sources/wenli-shengsheng-v0.4/research/corpus/corpus.json` | 道可道，非常道，名可名，非常名；無名，天地之始，有名，萬物之母。故常無 |
| `FB02_classical_superposition_heshanggong` | `道` | `controlled_high_dim_superposition` | `classical_philosophy` | `sources/chinese-classical-texts/yidao-v1.3/evidence/texts/LC-HS-UP.txt` | 〈谓经术政教之道也。〉 |
| `FB03_poetic_philosophical_flower_mind` | `花` | `poetic_multi_sense_resonance` | `classical_philosophy` | `sources/wang-yangming/chuanxilu-xia.json` | 先生曰：「你未看此花時，此花與汝心同歸於寂；你來看此花時，則此花顏色一時明白起來。便知此花不在你的 |
| `FB04_classical_life_boundary_zhuangzi` | `生` | `controlled_high_dim_superposition` | `classical_poetry_lit` | `sources/chinese-classical-texts/atlas-v9.1/evidence/texts/DS06.txt` | 吾生也有涯，而知也无涯。以有涯随无涯，殆已。已而为知者，殆而已矣。为善无近名， |
| `FB05_simplified_merger_gan_qian` | `干` | `script_merger_homonym_collision` | `classical_philosophy` | `sources/chinese-classical-texts/yidao-v1.3/evidence/texts/YD-HX01.txt` | 大哉干元，萬物資始，乃統天。雲行雨施，品物流形。大明終始，六位時成。時乘六 |
| `FB06_simplified_merger_gan_trunk` | `干` | `script_merger_homonym_collision` | `classical_philosophy` | `sources/chinese-classical-texts/yidao-v1.3/evidence/texts/YD-OW-WY.txt` | 之會也。利者，義之和也。貞者，事之干也。」 |
| `FB07_false_isomorphism_white_horse` | `白` | `false_isomorphism_conceptual_boundary` | `classical_philosophy` | `sources/chinese-classical-texts/atlas-v9.1/evidence/texts/IS21.txt` | “白马非马，可乎？”曰：“可。”〈夫阐微言，明王道，莫不立宾主，致 |
| `FB08_truncated_context_open_close` | `开` | `context_underdetermination_w1` | `classical_philosophy` | `sources/wang-yangming/chuanxilu-xia.json` | 外之物：如此花樹在深山中自开自落，於我心亦何相關？」 |
| `FB09_unmapped_yet_ru_simile_cond` | `如` | `v250_unmapped_yet_boundary` | `classical_philosophy` | `sources/chinese-classical-texts/atlas-v9.1/evidence/texts/BS01.txt` | 如是我聞： |
| `FB10_unmapped_yet_ru_rutong` | `如` | `v250_unmapped_yet_boundary` | `modern_formal_alignment` | `theories/becoming/ALIGNMENT-FOUNDATION.zh.md` | 经验接触与对齐护轨器）的落地——把如同素数一样本来就在那里的延续、盲区、暗耗 |
