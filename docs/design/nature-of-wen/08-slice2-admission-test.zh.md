# 切片 2 实证报告：开放古汉语 24 则原典的零模板带洞准入测试（`ONE-WEN` 规则 8 停机判决）

> **所属研究线：** [总综合 §5 切片 2](../../../history/design-archive/nature-of-wen/SYNTHESIS.zh.md#L121) · 依据 [《一个〈文〉》规则 8](../wen-unification/ONE-WEN.zh.md#L113) 与 [06 §4.2](../../../history/design-archive/nature-of-wen/06-neural-and-wen-bridge.zh.md#L96) 预设停机线执行。  
> **红线声明（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)、[`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)、[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)）：**  
> 1. 严禁古汉语本质主义（`DE-23`）：文言不是更高级的形式逻辑语言，高商压缩与零标点/零显式参数使其离开外部先验即发生歧义与盲区；  
> 2. 严禁自证空壳（`DE-27`/`DE-28`/`DE-31`）：本测试不使用任何人工模板兜底、不注入逐条手写先验 `Prior₀` 或对照槽 `Alt(w_t)`，全程以只读真输入实测仓库现役 WASM 引擎与静态词表，如实汇报全部卡死与异常现象。

---

## 一、预设停机判决（Pre-Registered Stop-Rule Verdict）

**最终判决：`STOP`（停止向开放自然古汉语推广方案 D，退回受控窄入口与方案 C 实证基线）。** `[实证锚点]`

对照 [总综合 §5 切片 2](../../../history/design-archive/nature-of-wen/SYNTHESIS.zh.md#L123) 事前登记的停机/证伪线：
> 「若离开逐条手写路由后，绝大多数普通无标点文言句卡死在 `缺`/`未` 无法推进，或在 `B3`/`B4` 上因盲区继续给出假 `定`，即停止向开放自然古汉语推广方案 D，老实退回受控窄入口。」

在全部 **24 则真实先秦至宋代传世古汉语原典**（[04](./04-classical-text-anatomy.zh.md) `A1`–`A4`、`B1`–`B4` 共 8 则 + 归档 `archive/v1-final` `CGG4 F5` 语料 `CC01`–`CC16` 共 16 则）上：
1. **现役实测引擎（`node --no-maglev wen/scripts/sitop_cli.mjs abduce <text> --json`）：** **`0 / 24`（`0.0%`）** 落地为 `定`，**`24 / 24`（`100.0%`）** 卡死在 `epistemic = "缺"`（`fiber_kind = "QueV"`, `sketch_origin = "S2_UNTRUSTED_SKETCH"`）；无 `定` 即无假 `定`（`0 / 24`），但同时暴露出 `A3`、`CC10`、`CC14` 触发关键词匹配后塌缩为 `prose_normative_s3` 且清空 `unmapped_tokens` 的静默吞词缺陷。
2. **严格零模板带洞准入审计（`ONE-WEN` 规则 8）：** **`0 / 24`（`0.0%`）** 落地为 `定`，**`24 / 24`（`100.0%`）** 诚实卡死在 `未+缺`（若仅计核心算子词表，**`21 / 24 = 87.5%`** 含未映射字符 `未`；即便并入 `daoli_lexicon.json` 的全部 330 个单字词条，仍有 **`16 / 24 = 66.7%`** 含未映射字符 `未`、**`24 / 24 = 100.0%`** 无法进入任何 `wen_op_v0` EBNF 句型、`23 / 24 = 95.8%`** 缺 `Prior₀` 多义消歧、**`1 / 24`** 触发无标点多覆盖裂纤 `B1`、**`24 / 24`** 缺少 `Alt(w_t)` 对比槽）。即便放宽到仅查字表且借用 `daoli_lexicon.json`（不查 EBNF 句法与 `Alt(w_t)`），仍有 **`0 / 24`（`0.0%`）** 落地为 `定`（`15` 条 `未+缺`、`8` 条 `缺`、`1` 条 `未`）。
3. **历史对照与反事实假 `定` 风险：** 归档 `CGG4 F5`（`bf1_nl_results.json`）在人工编写简化近似式 `cgg_surface_attempt` 时曾放行 **`13 / 16`（`81.25%`）** 为 `wasm_ok = true`（`12` 条 `S1` + `1` 条 `S3`），然而这 `13` 条中 **`13 / 13`（`100.0%`）** 实际需要逃生舱（`12` 条）或存在跨学派字义扭曲（`8` 条，`glyph_divergence = true`，如 `CC12` 将墨经物理「止，以久也」强读成 `止戈 与 非(马)`）。若在零模板开放入口撤除 `Cover`/`Prior₀`/`Alt(w_t)` 防火墙，则 `B1`/`B3`/`B4` 将直接以 **`3 / 3`（`100.0%`）** 给出假 `定`，全集 24 则均暴露于 `extractorBlindspotWall` 或 `FiberSplit` 失真。

因此，停机线**已被 100% 触发**：开放自然古汉语绝不能作为 `ONE-WEN` 方案 D 的直接准入层；「文」的形式化核必须严格守在**显式带类型受控窄入口**（`境`/`器`/`者`/声明 `Prior₀` 与 `Alt(w_t)`），而自由自然文本的探索与提取只能留在非信任 `S2` 侧（方案 C：`mirror/` × `wen/`）按 `验 ⊭` 纪律运行。

---

## 二、检验设计与仓库词表核查

### 2.1 语料构成（24 则真实文献原典）

- **解剖台 8 则（`A1`–`A4`, `B1`–`B4`）：** 逐字提取自 [`04-classical-text-anatomy.zh.md`](./04-classical-text-anatomy.zh.md)（其中 `A1` 与 `CC01` 同为《道德经》第一章「道可道，非常道；名可名，非常名。」；`B2` 合并《白马论》与《墨子·小取》两段原典以「／」分隔；`B3` 合并《墨经》《左传》三段原典以「／」分隔，且分别在 `CC12`/`CC15`/`CC13` 单独复测；`B4` 取《春秋》9 字经文「夏五月，郑伯克段于鄢。」以检验缺失《左传》外境 `Alt(w_t)` 时的盲区）。
- **`CGG4 F5` 16 则（`CC01`–`CC16`）：** 直接从只读归档 `archive/v1-final:experiments/cgg-empirical-falsification/bf1_nl_corpus.json` 读取，并与同目录 `bf1_nl_results.json` 逐条对照。

### 2.2 仓库现役词表核实（`wen/spec/` 与 `wen/wen-core/`）

经实际文件核查（共 8 份相关 JSON）：
- **路径校正：** 提示中提及的 `skin_map.json` 并不在 `wen/spec/` 下，而位于 [`wen/wen-core/skin_map.json`](../../../wen/wen-core/skin_map.json)（含 `1,275` 条 Lean↔中文表层符号映射）。
- **核心算子与文法词表（Tier 1，共 `290` 个单字词条、`1,272` 个多字词条）：**
  - [`wen/spec/wen4_canon_05.json`](../../../wen/spec/wen4_canon_05.json)（16 个 L0 纯原子 + L0+/量子/微积分/演进算子）；
  - [`wen/spec/wen_atoms.json`](../../../wen/spec/wen_atoms.json)（19 个无歧义词头、`220` 个古典原子、4 个固化成语 `severed_idioms`、34 个 `B0` 原语）；
  - [`wen/spec/wen_op_v0.json`](../../../wen/spec/wen_op_v0.json)（14 个多字关键字、51 个单字虚词、12 条 `Clause` EBNF 产生式）；
  - [`wen/spec/surface_keywords.json`](../../../wen/spec/surface_keywords.json)（`unified_wen_keywords`、`cp1_fiber_table`）；
  - [`wen/spec/wen4_grammar_v1.json`](../../../wen/spec/wen4_grammar_v1.json)（合法标点集合 `allowed_punctuation`）；
  - [`wen/spec/wenli_sitop_v1.json`](../../../wen/spec/wenli_sitop_v1.json)（已核查：系 SitOp 图与 WASM ABI 的 JSON Schema 契约，非表层词典）；
  - [`wen/wen-core/skin_map.json`](../../../wen/wen-core/skin_map.json)（1,275 条核符号汉名）。
- **旧 `daoli-spec` 散文扩充词表（Tier 2，[`wen/spec/daoli_lexicon.json`](../../../wen/spec/daoli_lexicon.json)）：** 含 `371` 条 `canonical_entries`（其中 `330` 个单字词条，预先收录了 `CGG4 F5` 语料中出现的 `君/臣/父/子/老/幼/马/白/蛙/鹑` 等普通名词，以及 `polysemous_glyphs`、`fw2_splits` 与 `idiom_drift_lexicon`）。为避免偏袒或过严，下文审计同时报告 **Core（Tier 1）** 与 **Extended（Tier 1 + `daoli_lexicon`）** 两项精确数字。

### 2.3 两项实证检验规则

1. **检验 1（现役引擎 `sitop_cli.mjs`）：** 对每条原文执行 `node --no-maglev wen/scripts/sitop_cli.mjs abduce <text> --json`（已核实 [`wen/scripts/sitop_cli.mjs`](../../../history/wen-legacy-archive-20261226/scripts/sitop_cli.mjs#L455-L470) 参数：自由文本流经 `daoli_cgg_wasm.wasm` Op 18 `prose_s2`），记录 `unit_id`、`epistemic`、`fiber_kind`、`ops`、`carriers`/`debts` 数、`unmapped_tokens`、`dropped_terms` 与是否给出 `定`。
2. **检验 2（严格零模板 `ONE-WEN` 规则 8 准入审计）：** 使用确定性左至右最长匹配分词（`split_wen_op_word` 风格，无回溯、无模板、无外加 `Prior₀` 或 `Alt(w_t)`），依次判定：
   - **(a) 无歧义类型映射（`未`）：** 存在未入表非结构词元，或整句无法解析为任何 `wen_op_v0` EBNF 类型化子句（`0` 条 EBNF 子句）；
   - **(b) 无标点多覆盖（`缺`）：** 标点数 `punct_count == 0` 且长度 `>= 4` 字（容许多个断句切分）；
   - **(c) 无 `Prior₀` 跨学派多义（`缺`）：** 命中仓库已登记的多义/多纤维词条（`92` 个跨派/多义字，来源为 `daoli_lexicon.polysemous_glyphs`、多义 `senses`、`wen_atoms.multi_fiber_note`/`allowed_shifts`、`surface_keywords.cp1_fiber_table` 及 `daoli_lexicon` 与 `skin_map` 跨表冲突如 `子: NOUN vs ScaleUnit`），或同字在同句内以不同词性/角色重现（如 `道可道`、`君君`、`老吾老`）；
   - **(d) 缺失对比槽 `Alt(w_t)` 盲区标记：** 开放文本输入均未声明 `Alt(w_t)`；凡依赖未出场对比、隐含维或跨派语义却被强行接受为 `定` 者，记为 [`extractorBlindspotWall`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L121) 假 `定` 风险。

---

## 三、24 则真实文本实测总表

> 表中缩略：`Live` = `sitop_cli.mjs abduce`（`unmap_open` = `prose_open_unmapped`，`s3_col` = `prose_normative_s3`）；`未(Core/Ext)` = 剥除标点后未映射单字数（仅核心词表 / 并入 `daoli_lexicon`）；`多义` = 命中的多义字数（`+重` 表示存在同字异位重复）；`Rule8` = 严格零模板裁决（`TokOnly` 为放宽 EBNF 与 `Alt` 仅查含 `daoli_lexicon` 字表的最宽口径）；`CGG4 F5` = 归档 `bf1_nl_results.json` 原记录（`ok/esc/div` 分别指 `wasm_ok`、`escape_hatch_required`、`glyph_divergence`；`A1` 同 `CC01`，`B3` 含 `CC12/CC15/CC13`）。

| ID | 原文摘要（与出处） | Live `sitop_cli` (`unit_id` / 裁决 / `debts` / `unmapped`) | 未 (Core / Ext) | EBNF / 标点 | 多义 (`Prior₀` 缺) | Rule 8 (`TokOnly`) | 盲区 / `Alt(w_t)` 风险说明 | 归档 `CGG4 F5` 对照 (`ok/esc/div`) |
|---|---|---|---|---|---|---|---|---|
| `A1` | 道可道，非常道；名可名，非常名。（《道德经》） | `unmap_open` / **缺** / `d=2` / `unmap=1` | `0 / 0` | `0/2` / 有 | `4` +重(`道,可,非,常,名`) | **未+缺** (`缺`) | `道/名` 名动转换与元语言折叠 | 同 `CC01` (`F / T / T`) |
| `A2` | 夫战，勇气也。一鼓作气，再而衰，三而竭…（《左传》） | `unmap_open` / **缺** / `d=9` / `unmap=1` (`drop=夫,也`) | `11 / 8` | `0/3` / 有 | `4` +重(`气,竭`) | **未+缺** (`未+缺`) | 零回指主语漂移（`气`←`鼓`←`齐师`） | — |
| `A3` | 古之欲明明德于天下者，先治其国……（《礼记·大学》） | **`s3_col`** / **缺** / `d=1` / **`unmap=0`** *(静默吞词)* | `14 / 10` | `0/7` / 有 | `4` +重(`欲,明,天下…`) | **未+缺** (`未+缺`) | 107 字被 `欲` 触发折叠为单条 `愿向目标` | — |
| `A4` | 告子曰：『性犹湍水也……』孟子曰：『……』（《孟子》） | `unmap_open` / **缺** / `d=19` / `unmap=1` (`drop=也`) | `15 / 10` | `0/4` / 有 | `7` +重(`东西` 误中漂移表) | **未+缺** (`未+缺`) | 隐藏垂直梯度 `Alt(上下 vs 东西)`；`东西` 实为直义对举非成语漂移 | — |
| `B1` | 民可使由之不可使知之（《论语·泰伯》） | `unmap_open` / **缺** / `d=3` / `unmap=1` | `1 / 0` | `0/1` / **无(0)** | `2` +重(`可,使`) | **未+缺** (`缺`) | **无标点 `PrefixSplit`**：两套合法断句极性全反 | — |
| `B2` | 马者，所以命形也……白马非马／盗，人也……（《公孙龙子》/《墨子》） | `unmap_open` / **缺** / `d=14` / `unmap=1` (`drop=也`) | `7 / 4` | `0/10` / 有 | `3` +重(`非,白,马,人…`) | **未+缺** (`未+缺`) | 局部顺滑掩盖内涵/外延与比例/法权纤维跳变 | — |
| `B3` | 止，以久也……／夫武……止戈为武／化，征易也。若蛙为鹑（《墨经》/《左传》） | `unmap_open` / **缺** / `d=21` / `unmap=1` (`drop=夫,也`) | `21 / 13` | `0/5` / 有 | `9` +重(`止,久,武`) | **未+缺** (`未+缺`) | **跨派冲突**：`止`（物理久 vs 停战）、`若`（条件 vs 举证） | 含 `CC12/CC15/CC13` |
| `B4` | 夏五月，郑伯克段于鄢。（《春秋·隐公元年》） | `unmap_open` / **缺** / `d=5` / `unmap=1` | `7 / 7` | `0/1` / 有 | `0` (`Prior₀` 未命中) | **未+缺** (`未`) | **`extractorBlindspotWall`**：`Alt`（郑庄公/弟段/杀逐/出奔）定褒贬 | — |
| `CC01` | 道可道，非常道；名可名，非常名。 | `unmap_open` / **缺** / `d=2` / `unmap=1` | `0 / 0` | `0/2` / 有 | `4` +重(`道,可,非,常,名`) | **未+缺** (`缺`) | `道/名` 名动双关与元语言层切换 | `F / T / T` (`E-CGG-SYNTAX`) |
| `CC02` | 反者道之动，弱者道之用。 | `unmap_open` / **缺** / `d=3` / `unmap=1` | `1 / 0` | `0/1` / 有 | `6` +重(`道`) | **未+缺** (`缺`) | `者` 作抽象话题标记非施事承载者；`反` 为循环复归 | `T(S1) / T / T` *(伪绿)* |
| `CC03` | 天下万物生于有，有生于无。 | `unmap_open` / **缺** / `d=1` / `unmap=1` | `0 / 0` | `0/1` / 有 | `2` +重(`生`) | **未+缺** (`缺`) | `于` 源头介词与道家 `有/无` 非布尔语义 | `F / T / F` (`E-CGG-SYNTAX`) |
| `CC04` | 彼亦一是非，此亦一是非。果且有彼是乎哉？…… | `unmap_open` / **缺** / `d=2` / `unmap=1` (`drop=哉`) | `3 / 0` | `0/2` / 有 | `1` +重(`彼,亦,一,是,非,果,且`) | **未+缺** (`缺`) | `是非` 复合评价词、`果且…乎哉` 反诘消解真值二元 | `F / T / T` (`E-CGG-SYNTAX`) |
| `CC05` | 罔两问景曰：曩子行，今子止；曩子坐，今子起；何其无特操与！ | `unmap_open` / **缺** / `d=7` / `unmap=1` | `9 / 7` | `0/3` / 有 | `2` +重(`曩,子,今`) | **未+缺** (`未+缺`) | `子` 冲突（对话「您」vs `skin_map:ScaleUnit`）、反讽寓言 | `T(S1) / T / F` *(需逃生舱)* |
| `CC06` | 狙公赋芧，曰：朝三而暮四……名实未亏而喜怒为用。 | `unmap_open` / **缺** / `d=14` / `unmap=1` | `9 / 8` | `0/5` / 有 | `5` +重(`狙,朝,三,暮,四…`) | **未+缺** (`未+缺`) | 同指称商对称等价 `3+4=4+3` 下的情绪框架效应 | `T(S1) / T / F` *(需逃生舱)* |
| `CC07` | 君君，臣臣，父父，子子。 | `unmap_open` / **缺** / `d=4` / `unmap=1` | `3 / 0` | `0/1` / 有 | `1` +重(`君,臣,父,子`) | **未+缺** (`缺`) | 零动词名作动规范祈使、`子` 跨表冲突 (`NOUN` vs `ScaleUnit`) | `T(S1) / T / T` *(伪绿)* |
| `CC08` | 老吾老，以及人之老；幼吾幼，以及人之幼。 | `unmap_open` / **缺** / `d=5` / `unmap=1` | `4 / 0` | `0/2` / 有 | `2` +重(`老,吾,及,人,幼`) | **未+缺** (`缺`) | `老₁/幼₁` 意动用法与 `以及` 作用域外推 | `T(S1) / T / T` *(伪绿)* |
| `CC09` | 民为贵，社稷次之，君为轻。 | `unmap_open` / **缺** / `d=6` / `unmap=1` | `7 / 3` | `0/1` / 有 | `2` (`为,之`) | **未+缺** (`未+缺`) | 儒家显式价值序位（`独 ⊭`），不可作 `S1` 命题 | `T(S3) / T / F` *(需逃生舱)* |
| `CC10` | 生生之谓易。 | **`s3_col`** / **缺** / `d=1` / **`unmap=0`** *(伪见证 `谓易`)* | `1 / 1` | `0/1` / 有 | `2` +重(`生`) | **未+缺** (`未+缺`) | `之谓` 定义系词；现役引擎误将 `谓易` 核销为 `之` 指代 | `T(S1) / F / T` *(伪绿)* |
| `CC11` | 形而上者谓之道，形而下者谓之器，化而裁之谓之变。 | `unmap_open` / **缺** / `d=9` / `unmap=1` | `3 / 1` | `0/1` / 有 | `7` +重(`形,谓`) | **未+缺** (`未+缺`) | `形而上/下` 空间抽象轴与 `化而裁之` 指向回指 | `T(S1) / T / F` *(需逃生舱)* |
| `CC12` | 止，以久也。无久之不止，当牛非马。 | `unmap_open` / **缺** / `d=4` / `unmap=1` (`drop=也`) | `3 / 1` | `0/2` / 有 | `4` +重(`止,久`) | **未+缺** (`未+缺`) | 墨经物理定义 `止`（跨时持续）；`当牛非马` 反例结构 | `T(S1) / T / T` *(强读 `止戈` 伪绿)* |
| `CC13` | 化，征易也。若蛙为鹑。 | `unmap_open` / **缺** / `d=4` / `unmap=1` (`drop=也`) | `4 / 2` | `0/2` / 有 | `3` (`化,若,为`) | **未+缺** (`未+缺`) | `若` 作举证算子（譬如），非条件蕴涵 `若…则…` | `T(S1) / T / T` *(伪绿)* |
| `CC14` | 循名而责实，按法而治官，则臣不敢为非。 | **`s3_col`** / **缺** / `d=1` / **`unmap=0`** *(静默吞词)* | `6 / 4` | `0/1` / 有 | `6` (`循,名,而,则,敢,为`) | **未+缺** (`未+缺`) | `敢` 触发 S3 折叠吞掉 `循名责实/治官` 全句；法家 `Prior₀` | `T(S1) / T / T` *(伪绿)* |
| `CC15` | 夫武，禁暴、戢兵、保大、定功、安民、和众、丰财者也……故文，止戈为武。 | `unmap_open` / **缺** / `d=13` / `unmap=1` (`drop=夫,也`) | `14 / 10` | `0/1` / 有 | `4` +重(`武`) | **未+缺** (`未+缺`) | 左传政论 `止戈为武` 词源定义 vs 墨经 `止` | `T(S1) / T / F` *(需逃生舱)* |
| `CC16` | 若是，孰能御之？／不以物喜，不以己悲。 | `unmap_open` / **缺** / `d=4` / `unmap=1` | `5 / 2` | `0/2` / 有 | `4` (`若,能,之,以`) | **未+缺** (`未+缺`) | 反问句 `孰能御之` 与无情动因介词 `以` | `T(S1) / T / T` *(伪绿)* |

---

## 四、定量汇总与历史 `CGG4 F5` 对比

### 4.1 24 则原典总计统计

| 检验口径 | 总数 | 完整落地 `定` | 诚实停机 `缺`/`未` | 实测假 `定` 率 | 关键分项指标与细目 |
|---|---:|---:|---:|---:|---|
| **检验 1：现役 `sitop_cli.mjs abduce`** | 24 | **0** (`0.0%`) | **24** (`100.0%`) | **0 / 24** (`0.0%`) | `21/24` (`87.5%`) `prose_open_unmapped`；`3/24` (`12.5%`: `A3, CC10, CC14`) 塌缩至 `prose_normative_s3` 且 `unmapped_tokens=[]` |
| **检验 2A：严格 Rule 8（全项：词表+EBNF+Cover+Prior₀+Alt）** | 24 | **0** (`0.0%`) | **24** (`100.0%`) | **0 / 24** (`0.0%`) | Core 未映射 **`21/24` (`87.5%`)**；并入 `daoli_lexicon` 后仍 **`16/24` (`66.7%`)**；EBNF 零命中 **`24/24` (`100.0%`)**；缺 `Prior₀`/异位重现 **`23/24` (`95.8%`)**；无标点多覆盖 **`1/24` (`B1`)**；缺 `Alt(w_t)` **`24/24` (`100.0%`)** |
| **检验 2B：极宽口径 `TokOnly`（仅查字表，含 `daoli_lexicon`，免除 EBNF 与 `Alt`）** | 24 | **0** (`0.0%`) | **24** (`100.0%`) | **0 / 24** (`0.0%`) | **`15/24`** 卡 `未+缺`、**`8/24`** 卡 `缺`（`A1, B1, CC01, CC02, CC03, CC04, CC07, CC08`）、**`1/24`** 卡 `未`（`B4`） |
| **反事实消融：若撤除 `Cover`/`Prior₀`/`Alt` 护栏强判 `定`** | 24 | — | — | **24 / 24** (`100.0%`) 风险 | 特别地，`B1`/`B3`/`B4` 上 **`3 / 3` (`100.0%`)** 必出结构性假 `定` |
| **归档对照：`CGG4 F5`（仅 `CC01`–`CC16`）** | 16 | `13` 放行 (`81.25%` `wasm_ok`) | `3` 语法错 (`E-CGG-SYNTAX`) | **`13 / 16` (`81.25%`)** 伪绿（占 `wasm_ok` 的 **`100.0%`**） | 13 条 `wasm_ok=true` 中：`12` 条需 `escape_hatch_required=true`，`8` 条有 `glyph_divergence=true`（其中 `CC10` 无逃生舱但仍跨派失真） |

### 4.2 三个必须诚实暴露的工程与机制发现

1. **`daoli-cgg-op18` 的 `prose_normative_s3` 静默吞词与伪回指缺陷（`A3`、`CC10`、`CC14`）：**
   虽然这 3 条在 `sitop_cli.mjs` 中仍返回 `epistemic = "缺"`（未制造假 `定`），但现役 Op 18 仅因句中出现 `欲`（`A3`）、`生`（`CC10`）或 `敢`（`CC14`），便短路落入通用模板 `境 prose_normative_s3。器 「愿向目标」。愿（「愿向目标」）。未知（?offer_S3）。`，把 `unmapped_tokens` 与 `dropped_terms` 全部清空——相当于把整段 107 字的《大学》或 16 字的《韩非子》静默丢弃；更甚者在 `CC10`（`生生之谓易。`）里输出了错误核销见证 `{"rule": "NoErasure.AnaphoraBind", "slot": "?指代_之@0", "witness": "谓易"}`（把古汉语宾语前置结构助词「之谓」误绑成了代词回指「谓易」）。这直接违反了 `wen_op_v0.json` 的透明残留披露原则与 `ONE-WEN` 不允许静默丢词的底线。
2. **「即使把字表补齐到覆盖每个汉字，照样 `0/24` 落地 `定`」：**
   表中的 `TokOnly` 口径已把专为 `CGG4 F5` 填过名词词条的 `daoli_lexicon.json`（含 `蛙`、`鹑`、`君`、`臣`、`父`、`子`、`马`、`白`、`民`）全部并入，依然有 `16/24` 缺词、`0/24` 能落地 `定`：
   - 剩下那 8 条全字入表的句子（`A1, B1, CC01, CC02, CC03, CC04, CC07, CC08`），**每一条**都被 `Cover`（`B1`）、`Prior₀` 跨派多义 / 同字词性转类（`道可道`、`君君臣臣`、`老吾老`、`反者`、`是非`、`生`）或隐含结构阻塞。这证明问题不在「词典还不够大」，而在 **无标点/无显式四元组 `(Cover, w_t, Prior₀, Alt(w_t))` 的自然古文根本不满足零模板单值准入条件**。
3. **`CGG4 F5` 与今日 `sitop_cli.mjs` 的路线代差：**
   归档 `CGG4 F5` 的 `81.25%`（`13/16`）高通过率靠的是人工为每句预写一条 `cgg_surface_attempt` 近似式（如将《墨经》「止，以久也」写成 `止戈 与 非(马)`），结果 `13/13` 全部落入逃生舱或语义漂移；今日现役 `sitop_cli.mjs` 守住了 fail-closed（`0/24` 假 `定`），代价是诚实停在了 **`0/24`（`0.0%`）落地率**——而这恰恰印证了 `ONE-WEN` 规则 8 与 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 切片 1 定理（`ablationNotBareRepresentable`）：离开显式 `Cover`、`Prior₀` 与 `Alt(w_t)`，任何不作弊的核或零模板前端都只能交回 `缺`/`未`。

---

## 五、可复现命令（Exact Reproduction Commands）

所有结果均可通过以下确定性命令在仓库根目录 `/Users/ren/theories` 100% 复现（零随机性、零裸 `assert`）：

```bash
# 1. 运行切片 2 确定性实测与零模板审计脚本（输出 24 则汇总 JSON 与明细）
python3 -B -O /Users/ren/.gemini/antigravity/brain/20655104-aed3-460e-a3f4-19b26e718a92/scratch/slice2_admission_test.py

# 2. 单条复现现役 sitop_cli.mjs 输出（例如 B1、CC10、CC12、B4）
node --no-maglev wen/scripts/sitop_cli.mjs abduce "民可使由之不可使知之" --json
node --no-maglev wen/scripts/sitop_cli.mjs abduce "生生之谓易。" --json
node --no-maglev wen/scripts/sitop_cli.mjs abduce "止，以久也。无久之不止，当牛非马。" --json
node --no-maglev wen/scripts/sitop_cli.mjs abduce "夏五月，郑伯克段于鄢。" --json

# 3. 查阅归档 CGG4 F5 原始语料与结果基线
git show archive/v1-final:experiments/cgg-empirical-falsification/bf1_nl_corpus.json
git show archive/v1-final:experiments/cgg-empirical-falsification/bf1_nl_results.json
```

---

## 六、收口建议与下一步边界

1. **执行切片 2 停机决定：** 立即停止将 `ONE-WEN` 方案 D 推广至开放自然古汉语。保留方案 D 仅作为**受控窄入口**（要求作者或桥接器显式声明 `境`/`器`/`者` 边界、显式断句 `Cover`、显式学派先验 `Prior₀` 与对比槽 `Alt(w_t)`）的长期研究候选。
2. **修补 `daoli-cgg-op18` 的 `prose_normative_s3` 静默丢词缺陷：** 当 `S2` 自由文本匹配到 `欲`/`生`/`敢` 等关键字时，仍必须把未解析子句完整保留在 `unmapped_tokens` 与 `dropped_terms` 中，并撤除 `CC10` 类误触发的 `NoErasure.AnaphoraBind` 伪核销见证。
3. **交回主线：** 与 [切片 1（`SerialStream.lean` 0 公理有限反例）](../../../history/design-archive/nature-of-wen/SYNTHESIS.zh.md#L118) 一并表明——**四元组隔离与 `缺`/`未` 诚实停机不是工程尚未写完的临时缺陷，而是开放 1D 自然符号流不可绕过的认识论边界**；工程精力应集中在方案 C 基线护栏（如切片 3 盲锁检验）与受控 `ONE-WEN` 第 0–2 步止血迁移上。
