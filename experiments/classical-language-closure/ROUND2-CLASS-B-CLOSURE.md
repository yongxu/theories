# 第二輪語料 181 條乙類候選逐條核審總結（Track CLF1）

對應 `theories/becoming/chapters/06-CLASSICAL-TEXTS.md` §四與「未决」（L658）：補齊《成唯識論》（36 條）、《華嚴五教章・六相圓融義》（51 條）、《中論》第十／十七／十九／二十四品（94 條）合計 **181 條** 乙類候選之形式核審，並將可形式化結構收斂至 `Init`-only、零公理（`[]`）模組 [`DaoliGrammar.ClassicalClosure`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/ClassicalClosure.lean)。

## 一、總計數（按文本 × 去處）

| 文本 | 候選總數 | 無條件定理 | 須前提 Z (丙一) | 反模型駁倒 | 歸丁評價 | 須延伸/不表 | 誤歸定義 (甲) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 《成唯識論》T1585 | 36 | 8 | 12 | 3 | 2 | 10 | 1 |
| 《華嚴五教章》T1866 | 51 | 3 | 40 | 3 | 0 | 3 | 2 |
| 《中論》T1564（第二輪） | 94 | 8 | 67 | 3 | 8 | 7 | 1 |
| **合計** | **181** | **19** | **119** | **9** | **10** | **20** | **4** |

## 二、六類去處與主要結論

- **`unconditional_grammar_theorem`（19 條）**：無條件文法定理（歸乙成立）。
- **`conditional_premise_Z`（119 條）**：須外顯前提 Z（實際轉入丙一）。
- **`countermodel_refuted`（9 條）**：反模型駁倒（無條件不成立）。
- **`evaluative_ding`（10 條）**：實屬丁類評價（苦樂、罪福、三寶、厭求）。
- **`inexpressible_needs_extension`（20 條）**：基礎文法不表（須 CoPresent / 體用 / 相即 / 空等延伸）。
- **`misclassified_def`（4 條）**：實屬甲類定義（誤歸乙）。

## 三、按結構家族分布

| 結構家族 | 條數 | 代表出處 |
|---|---:|---|
| `CLF-Huayan-六相` | 38 | `WJZ-P1-035, WJZ-P1-037, WJZ-P1-038, WJZ-P1-039, WJZ-P1-048, WJZ-P1-050, WJZ-P1-053, WJZ-P1` |
| `G16-定性与常` | 35 | `CWS-P1-023, CWS-P5-008, ZL-17-131, ZL-24-059, ZL-24-060, ZL-24-061, ZL-24-066, ZL-24-068, ` |
| `G17/Modal.Closed` | 16 | `ZL-24-121, ZL-24-122, ZL-24-123, ZL-24-125, ZL-24-127, ZL-24-128, ZL-24-129, ZL-24-131, ZL` |
| `G13-不断不常` | 12 | `CWS-P1-027, CWS-P2-032, CWS-P4-014, CWS-P4-023, CWS-P5-007, ZL-17-041, ZL-17-043, ZL-17-04` |
| `G08-缘起之设` | 12 | `WJZ-P1-049, WJZ-P1-083, WJZ-P1-090, WJZ-P1-103, WJZ-P1-116, WJZ-P1-127, ZL-24-085, ZL-24-0` |
| `F-Corr-相待` | 6 | `WJZ-P1-111, ZL-10-068, ZL-10-080, ZL-19-005, ZL-19-045, ZL-24-171` |
| `Def-甲定义` | 4 | `CWS-P3-023, WJZ-P1-070, WJZ-P1-071, ZL-24-098` |
| `G09-依则离无` | 4 | `CWS-P3-031, WJZ-P1-114, ZL-24-042, ZL-24-135` |
| `G10-相由俱有` | 4 | `CWS-P3-076, CWS-P6+P7+P8-012, CWS-P6+P7+P8-052, CWS-P6+P7+P8-054` |
| `Ding-罪福道德` | 4 | `ZL-24-157, ZL-24-158, ZL-24-159, ZL-24-161` |
| `G17-显隐随类` | 3 | `CWS-P1-012, CWS-P1-013, CWS-P4-056` |
| `CLF-Huayan/G16` | 3 | `CWS-P1-022, CWS-P3-015, ZL-17-120` |
| `G18-标与其补` | 3 | `CWS-P4-052, CWS-P4-054, CWS-P4-055` |
| `Ext-体用依持` | 2 | `CWS-P1-016, CWS-P1-017` |
| `CLF-CoPresent/现在实有` | 2 | `CWS-P3-019, CWS-P6+P7+P8-083` |
| `CLF-Huayan/相即自在` | 2 | `WJZ-P1-026, WJZ-P1-027` |
| `G19-三时相待` | 2 | `ZL-19-053, ZL-19-058` |
| `Ext-空与世俗` | 2 | `ZL-24-174, ZL-24-175` |
| `G16/F-Corr` | 2 | `ZL-24-177, ZL-24-178` |
| `Ding-功德苦尽` | 2 | `ZL-24-187, ZL-24-188` |
| `G16-无定性` | 1 | `CWS-P1-008` |
| `Ding-评价/厌求` | 1 | `CWS-P1-028` |
| `Ext-假实/现量` | 1 | `CWS-P1-037` |
| `Ext-实有/本事` | 1 | `CWS-P1-038` |
| `Ding-评价/漂溺` | 1 | `CWS-P4-018` |
| `CLF-CoPresent/灭生同时` | 1 | `CWS-P4-032` |
| `Ext-假施设/离言` | 1 | `CWS-P4-042` |
| `G10/F-Prec-一念二时` | 1 | `CWS-P4-050` |
| `G13/G16-生灭并立` | 1 | `CWS-P4-051` |
| `Ext-体用同一` | 1 | `CWS-P4-057` |
| `Ext-体与现在` | 1 | `CWS-P4-058` |
| `CLF-CoPresent/CLF-Huayan` | 1 | `WJZ-P1-029` |
| `G09/«续含于缘»` | 1 | `ZL-10-052` |
| `CLF-CoPresent/空与不失` | 1 | `ZL-17-097` |
| `Ext-颠倒/虚妄` | 1 | `ZL-17-103` |
| `G15-前际后际` | 1 | `ZL-17-116` |
| `CLF-CoPresent` | 1 | `ZL-19-010` |
| `Ext-二谛/无生` | 1 | `ZL-24-044` |
| `Ext-空亦复空` | 1 | `ZL-24-057` |
| `G08+G16-缘起与无定性` | 1 | `ZL-24-079` |
| `Ext-四句/非有非无` | 1 | `ZL-24-084` |
| `Ding-苦义评价` | 1 | `ZL-24-093` |
| `Ding-三宝自破` | 1 | `ZL-24-193` |

## 四、關鍵反模型與新收束定理（錨定 `DaoliGrammar.ClassicalClosure`）

1. **華嚴六相之強依待剝離（`CLF-Huayan`）**：二粒度模型 `(R, E_coarse, E_fine)` 自身證出總/同/成與別/異/壞並存無矛盾（`clf1_huayan_six_aspects_compatible`），但法藏「秖由異故，所以同耳」（`WJZ-P1-093`）及「秖由不作故，舍得成」（`WJZ-P1-107`）須顯式前提 `CoarseDependsOnFineSep`（`clf1_huayan_tong_of_yi_conditional`）；去該前提則 `E_coarse = E_fine = 一` 給出反模型（`clf1_huayan_tong_not_necessarily_yi`，駁 `WJZ-P1-094`/`102` 之無條件讀法）。去一椽無好舍而粗類破舍仍存（`WJZ-P1-053`、`WJZ-P1-058`）由 `clf1_huayan_remove_rafter_breaks_whole` 與 `clf1_huayan_broken_house_persists_coarse` 證出。
2. **唯識與中觀之無條件反讀（`CWS-P1-022`/`P3-015`、`ZL-17-116`/`120`、`ZL-19-010`）**：「常法無能生用」（`CWS-P3-015`/`ZL-17-120`）被自緣環反模型駁倒（`clf1_unchanging_self_loop_countermodel`），須補入 `不自緣` 前提始成立（`clf1_yogacara_productive_requires_change_conditional`）；「以不生因緣故則不滅」（`ZL-17-116`）被 `Bool` 兩點線反模型駁倒（`clf1_madhyamaka_zl17_116_unborn_not_necessarily_endless`）；青目「隨所因處有法成，是處應有是法」（`ZL-19-010`）正觸中觀第二角，無 `CoPresent` 則不成立（`clf1_yin_mie_er_xu_without_copresent`）。
3. **同在（`CoPresent`）獨立性與唯識空缺再現（L659）**：`CoPresent` 對 `(R, E)` 具 Padoa 獨立性（`clf1_copresent_padoa_independent`）；同在且因滅則緣網為空（`clf1_madhyamaka_second_horn_empty`）；無中介載體 `M` 時，僅憑粗類 `E` 之空缺後再現無法區分相續與新生（`clf1_bare_reappearance_cannot_separate_xu_from_xinsheng`）。

逐條完整核審表見 [`ROUND2-CLASS-B-AUDIT.tsv`](ROUND2-CLASS-B-AUDIT.tsv)，可由 `python3 -B -O audit_round2_class_b.py` 確定性重現與校驗。
