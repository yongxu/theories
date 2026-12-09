# Pre-Registered Evaluation Results: Slot-Driven CP1 Fiber Dispatch (`WENLI5` Track 3)

- **Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`AGENTS.md` Rule 2)
- **Protocol:** [PROTOCOL.md](PROTOCOL.md) (locked prior to evaluation)
- **Receipt:** [results/slot_eval_receipt.json](results/slot_eval_receipt.json)
- **Atlas Audit:** `28` glyphs, `19` slots, `83` senses (`SHA-256: e13dab2caf51f645...`)
- **Deterministic Seed:** `20261208` (zero floats; all metrics in exact counts & `bps`)

---

## 1. Before (Context-Free Unslotted) vs. After (`slot_fiber_dispatch`)

| Suite / Metric | Before (Context-Free) | After (`slot_fiber_dispatch`) | Threshold / Gate | Verdict |
|---|---:|---:|---|---|
| **A1 `如` (`24` probes) Rule 2 integrity** | `24/24` (100.00% (10000 bps)) | `24/24` (100.00% (10000 bps)) | `== 10000 bps` | `PASS` |
| **A1 `如` (`24` probes) resolution rate** | `0/24` (`0.00%`) | `18/24` (75.00% (7500 bps)) | — | `6` honest `?op_如` |
| **A1 `如` (`24` probes) strict accuracy** | `0/24` (`0.00%`) | `14/24` (58.33% (5833 bps)) | `>= 6500 bps` | `DEFEATED_RU_PROSE_WALL` |
| **A1 `如` resolved accuracy** | `—` | `14/18` (77.78% (7778 bps)) | `>= 7500 bps` | `DEFEATED_RU_PROSE_WALL` |
| **A2 `生` (`24` probes) accuracy (incl. honest abstain)** | `8/24` (33.33% (3333 bps)) | `5/24` (20.83% (2083 bps)) | — | `15` abstained |
| **A2 Out-of-atlas (`241` probes) abstention** | `—` | `241/241` (100.00% (10000 bps)) | `== 10000 bps` | `PASS` |
| **B1 Held-out `如` (`129` occ.) Rule 2** | `100.00%` (`0` slotted) | `129/129` (100.00% (10000 bps)) | `== 10000 bps` | `63` slotted/guarded, `66` `?op_如` |
| **B2 `SCH1` L2b `{当,生,用}` (`78` items)** | `15/78` (19.23% (1923 bps)) | `61/78` (78.21% (7821 bps)) | `>= 7500 bps` & `+2000` | `PASS` |
| **B2 Global `{当,常,生,用}` bare abstention** | `0/416` (`0.00%`) | `243/416` (58.41% (5841 bps)) | `< 1500 bps` else wall | `DEFEATED_BARE_HOMOGRAPH_WALL` |
| **B3 `FW2` `forbid_lean_anchors` (`5` S3/U hits)** | naive flags `220` units | `0` leaks (100.00% (10000 bps)) | `== 10000 bps` | `105` safe S1 rescued |

---

## 2. Open Failure Walls & Misclassified / Abstained Cases

### 2.1 Suite A1 `如` Probe Breakdown (`24` instances)
- `simile_structural_likeness`: `6/8` strict correct, `6` resolved, `2` honest `?op_如` abstained.
- `conditional_hypothetical`: `4/8` strict correct, `8` resolved, `0` honest `?op_如` abstained.
- `exemplification_citation`: `4/8` strict correct, `4` resolved, `4` honest `?op_如` abstained.

**Misclassified `如` cases (recorded verbatim):**
- `如_conditional_hypothetical_02` (`gold=conditional_hypothetical` -> `expected=CondHead`, `got=RelPred` via `slot_rel_pred_simile_np`): `若土之敬天也；可謂有行人矣。五行之隨，各如其序；五行之官，各致其能。是故木居東方而`
- `如_conditional_hypothetical_06` (`gold=conditional_hypothetical` -> `expected=CondHead`, `got=RelPred` via `slot_rel_pred_simile_np`): `，直三百。令縣官銷半兩錢，更鑄三銖錢，文如其重。盜鑄諸金錢罪皆死，而吏民之盜鑄白金`
- `如_conditional_hypothetical_07` (`gold=conditional_hypothetical` -> `expected=CondHead`, `got=RelPred` via `slot_rel_pred_simile_np`): `其處之不宜，適足以輔偽飾非，伎藝之眾，不如其寡也。故有野心者，不可借便勢；有愚質者`
- `如_conditional_hypothetical_08` (`gold=conditional_hypothetical` -> `expected=CondHead`, `got=RelPred` via `slot_rel_pred_simile_np`): `不歸，亦不敢怨。」遂收拾行李托室買田種作如其願。`

**Honest `?op_如` abstained `如` cases (recorded verbatim):**
- `如_simile_structural_likeness_03` (`gold=simile_structural_likeness`, `reason=unframed_bare_ru`): `一一窮理。而各知其當然之則。則臨時應接。如鏡照物。不動其中。東應西答。而心體自如。`
- `如_simile_structural_likeness_08` (`gold=simile_structural_likeness`, `reason=unframed_bare_ru`): `眼盲矣。若見我不歸，必死。」語未終，淚下如雨。居士正色不顧，宜人亦知終不能迕也，收`
- `如_exemplification_citation_02` (`gold=exemplification_citation`, `reason=unframed_bare_ru`): `夏命其卒’。”湯謂伊尹曰：“若告我曠夏盡如詩。”湯與伊尹盟，以示必滅夏。伊尹又復往`
- `如_exemplification_citation_03` (`gold=exemplification_citation`, `reason=unframed_bare_ru`): `爲善。可矣。勿憂其爲荀卿也。道孤之說。誠如下諭。深恨深恨。但愚意恨無朋友講磨相長之`
- `如_exemplification_citation_06` (`gold=exemplification_citation`, `reason=unframed_bare_ru`): `其後令帶奉祠候神物。復還泰山，修五年之禮如前，而加禪祠石閭。石閭者，在泰山下阯南方`
- `如_exemplification_citation_07` (`gold=exemplification_citation`, `reason=unframed_bare_ru`): `面『治國平天下』處，皆於『新』字無發明。如云『君子賢其賢而親其親，小人樂其樂而利其`

### 2.2 Suite A2 In-Atlas `生` (`24` instances) Failures & Abstentions
- `生_generate_produce_arise_01` (`gold=generate_produce_arise` -> `expected=ActionVerb`, `got=None`, `kind=abstain_bare`): `同苦樂，趨時若猛獸摯鳥之發。故曰：「吾治生產，猶伊尹、呂尚之謀，孫吳用兵，商鞅行法`
- `生_generate_produce_arise_03` (`gold=generate_produce_arise` -> `expected=ActionVerb`, `got=None`, `kind=abstain_bare`): `？余是以益懼不類，而切倚仗於君焉。吾聞君生長劍門，既壯而仕，經太華，而獨觀昭曠於衡`
- `生_generate_produce_arise_04` (`gold=generate_produce_arise` -> `expected=ActionVerb`, `got=None`, `kind=abstain_bare`): `再生产、积累和正反馈本身没有预定的价值方向…`
- `生_generate_produce_arise_05` (`gold=generate_produce_arise` -> `expected=ActionVerb`, `got=None`, `kind=abstain_bare`): `就来自于这种奉献……／那你意思说，你给它生物奴隶编程？／不不不不不，这只是它的一种`
- `生_generate_produce_arise_06` (`gold=generate_produce_arise` -> `expected=ActionVerb`, `got=None`, `kind=abstain_bare`): `得橐中裝，賣千金，分其子，子二百金，令其生產。陸生常安車駟馬，從歌舞琴瑟侍者十人，`
- `生_generate_produce_arise_07` (`gold=generate_produce_arise` -> `expected=ActionVerb`, `got=None`, `kind=abstain_bare`): `之大數畢於十旬，旬天地之間，十而畢反，旬生長之功，十而畢成，十者，天數之所止也。古`
- `生_generate_produce_arise_08` (`gold=generate_produce_arise` -> `expected=ActionVerb`, `got=None`, `kind=abstain_bare`): `合而凝。干道成男。坤道成女。二氣交感。化生萬物。萬物生生。而變化無窮焉。惟人也得其`
- `生_living_vitality_existence_01` (`gold=living_vitality_existence` -> `expected=CarrierNoun`, `got=ActionVerb`, `kind=slotted`): `，為陰絕。此皆不治，決死也。若計其餘命死生之期，期以月節剋之也。`
- `生_living_vitality_existence_02` (`gold=living_vitality_existence` -> `expected=CarrierNoun`, `got=None`, `kind=abstain_bare`): `窺之于堂；有殊弗知慎者。夫弗知慎者，是死生存亡可不可，未始有别也。未始有别者，其所`
- `生_living_vitality_existence_03` (`gold=living_vitality_existence` -> `expected=CarrierNoun`, `got=None`, `kind=abstain_bare`): `席之誠乎。國家之命脈。其不在此歟。百萬蒼生。在漏船之上。其命懸於一人。而一人之成德`
- `生_living_vitality_existence_04` (`gold=living_vitality_existence` -> `expected=CarrierNoun`, `got=None`, `kind=abstain_bare`): `2 生物读解）：** 在形式模型中，交叉生态情境反驳任何**单一语境无关全序**或`
- `生_living_vitality_existence_05` (`gold=living_vitality_existence` -> `expected=CarrierNoun`, `got=ActionVerb`, `kind=slotted`): `太空的方式，来给整个地球降温。而人类只能生活在一些小的泡泡的温室里面。然后这就是`
- `生_living_vitality_existence_06` (`gold=living_vitality_existence` -> `expected=CarrierNoun`, `got=None`, `kind=abstain_bare`): `懷公從晉來。享國四年。葬櫟圉氏。生靈公。諸臣圍懷公，懷公自殺。`
- `生_living_vitality_existence_07` (`gold=living_vitality_existence` -> `expected=CarrierNoun`, `got=ActionVerb`, `kind=slotted`): `之，帝王之功，聖人之餘事也，非所以完身養生之道也。今世俗之君子，危身棄生以徇物，彼`
- `生_living_vitality_existence_08` (`gold=living_vitality_existence` -> `expected=CarrierNoun`, `got=ActionVerb`, `kind=slotted`): `兩，不生於一，明矣。而又謂一能生二，迎能生氣，太極能生兩儀，何歟？夫厥初生人，惟是`
- `生_raw_nascent_scholar_02` (`gold=raw_nascent_scholar` -> `expected=OUT_OF_ATLAS_ABSTAIN`, `got=ActionVerb`, `kind=slotted`): `鉅子腹𪏆，居秦，其子殺人。秦惠王曰：「先生之年長矣，非有他子也，寡人已令吏弗誅矣，`
- `生_raw_nascent_scholar_04` (`gold=raw_nascent_scholar` -> `expected=OUT_OF_ATLAS_ABSTAIN`, `got=ActionVerb`, `kind=slotted`): `反应式开放未来失败而先行式安全且开放；陌生者不蕴含；一个未异化配置与三个隔离失效配`
- `生_raw_nascent_scholar_05` (`gold=raw_nascent_scholar` -> `expected=OUT_OF_ATLAS_ABSTAIN`, `got=NormativeHead`, `kind=atomic_guard`): `## 继续推进陌生生活的辨认`
- `生_raw_nascent_scholar_07` (`gold=raw_nascent_scholar` -> `expected=OUT_OF_ATLAS_ABSTAIN`, `got=ActionVerb`, `kind=slotted`): `田贊衣補衣而見荊王。荊王曰：“先生之衣何其惡也？”田贊對曰：“衣又有惡於此`

### 2.3 Suite B1 Held-Out `如` Slot Breakdown (`1,885` units)
- `atomic_guard:AdverbMod`: `37`
- `atomic_guard:RelPred`: `2`
- `bare_unmapped_yet:?op_如`: `66`
- `slotted:CondHead`: `8`
- `slotted:ExemplarHead`: `8`
- `slotted:RelPred`: `8`

### 2.4 Suite B2 `SCH1` L2b Mismatches (`{当, 生, 用}`) & Bare-Homograph Wall
- Global bare-homograph counts: `{'当': 18, '常': 41, '生': 233, '用': 124}`, abstained: `{'当': 12, '常': 35, '生': 119, '用': 77}`.
- L2b mismatches recorded: `17`.
- `xunzi-zhengming_unseen/XZ-ZM-111` (`当`: `gold=FW2_01_Deontic_应`, `got_slot=None`, `kind=meta_fork`): `彼正其名，当其辞，以务白其志义者也。`
- `waizhuan-5/WZ5-0598` (`当`: `gold=BARE_AMBIGUOUS`, `got_slot=CondHead`, `kind=slotted`): `當其為道之時，同也共也，而不可概之相繼以相授而善焉者也`
- `zhonglun-2/ZL-17-073` (`当`: `gold=FW2_01_Deontic_应`, `got_slot=None`, `kind=meta_fork`): `「今當復更說，順業果報義，諸佛辟支佛，賢聖所稱歎。」`
- `waizhuan-5/WZ5-0597` (`当`: `gold=BARE_AMBIGUOUS`, `got_slot=CondHead`, `kind=slotted`): `當其繼善之時，有相猶者也，而不可概之已成乎人之性也，則曰「天地與我同根，萬物與我共命」亦可矣`
- `waizhuan-5/WZ5-0339` (`用`: `gold=BARE_AMBIGUOUS`, `got_slot=ActionVerb`, `kind=slotted`): `故能用者少而有餘，不用者多而不足`
- `waizhuan-5/WZ5-1091` (`用`: `gold=BARE_AMBIGUOUS`, `got_slot=ActionVerb`, `kind=slotted`): `若夫懸道於器外以用器，是缊與表裡異體，設器而以道鼓動於中，是表裡真而縊者妄矣`
- `waizhuan-5/WZ5-0078` (`生`: `gold=BARE_AMBIGUOUS`, `got_slot=ActionVerb`, `kind=slotted`): `人受天地之中以生，而不能分秩乎《幹》《坤》，則知能固以相混淆，健順固以相困矣`
- `waizhuan-5/WZ5-1004` (`生`: `gold=BARE_AMBIGUOUS`, `got_slot=ActionVerb`, `kind=slotted`): `太極生兩儀，兩儀生四象，四像生八卦，固有之則生，同有之則俱生矣`
- `waizhuan-5/WZ5-0108` (`生`: `gold=BARE_AMBIGUOUS`, `got_slot=ActionVerb`, `kind=slotted`): `天地慎重以生人，人之形開神發，亦遲久而始成`
- `waizhuan-5/WZ5-0529` (`生`: `gold=BARE_AMBIGUOUS`, `got_slot=ActionVerb`, `kind=slotted`): `動者靈以生明，以晰天下而不塞`
- `waizhuan-5/WZ5-0235` (`生`: `gold=BARE_AMBIGUOUS`, `got_slot=ActionVerb`, `kind=slotted`): `故天可以生六子，而必不能生地`
- `waizhuan-5/WZ5-0186` (`生`: `gold=BARE_AMBIGUOUS`, `got_slot=ActionVerb`, `kind=slotted`): `釋氏曰“應無所住而生其心”，則能廢矣`
- `waizhuan-5/WZ5-1122` (`生`: `gold=BARE_AMBIGUOUS`, `got_slot=ActionVerb`, `kind=slotted`): `故聰明者耳目也，睿知者心思也，仁者人也，義者事也，中和者禮樂也，大公至正者刑賞也，利用者水火金木也，厚生者谷蓏絲麻也，正德者君臣父子也`
- `waizhuan-5/WZ5-0044` (`生`: `gold=BARE_AMBIGUOUS`, `got_slot=CarrierNoun`, `kind=slotted`): `無憂無慮而思慮之所自徹，塊然委然而不逆以資物之生，則不可以知名而固為知，不見其能而能著矣`
- `waizhuan-5/WZ5-1006` (`生`: `gold=BARE_AMBIGUOUS`, `got_slot=ActionVerb`, `kind=slotted`): `是生」者，立於此而生，非待推於彼而生之，則明魄同輪而源流一水也`
- *(and 2 more recorded in `results/slot_eval_receipt.json`)*
