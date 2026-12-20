# Tally: ten AI-persona fills of `wen-mirror-pilot-v1` (rerun)

**What this is.** Ten subagents of one model, each prompted to answer as a different reader, filled the blind sheet once. These are same-model persona simulations (`AI_PERSONA_SIMULATION_NOT_HUMAN`). No reading time was measured. They are not human runs, are not in `pilot_runs_ledger.jsonl`, and are not evidence about human readability.

- Sheet SHA-256: `6853c15744d29cd8982c85f3560cde00d25de3f4a35ea01bc2b068e64a300646` (matches `sheet_sha256` in the key)
- Verdict mapping: 成立 → benign, 夸大 → adverse, 存疑 → unsure. Arms: W = 文言呈现, L = Lean 4 签名.

## 1. Blindness check (done before the key was opened)

**Result: blind to the key, but not context-free.** The strict criterion (nothing about the pilot in an agent's context except the prompt and the sheet) was **not** met.

Checked in each agent's transcript: every message part sent to the model before its first output, and everything injected later. All ten agents received the same parts (identical apart from the persona line in the prompt).

Not present in any agent's context: the coordinator's brief (its opening was not forwarded this time), `PILOT-KEY.json`, `pilot_spec.json`, any label, any verdict, any earlier persona fill. Each agent made exactly one `Read` (the blind copy) and one `Write` (its row file), then handed back.

Present in every agent's context, attached by the host and not by the coordinator:

1. **`AGENTS.md`** (project instructions). Its 「模世之界（验 ⊭）」 bullet paraphrases a theorem of the same family as P08's formal statement: two admissible trajectories with the same record so far, one safe and one not, and an alarm that reads only that record *and never raises a false alarm* misses the danger; it names `splitPassesBad` and `exactRange` in `FiniteLog`. That supplies the soundness premise which P08's claim text leaves out. The same file links `Continuation.lean`（后续同答, P04's module）, `JointKernel.lean`（联合核, P02's module）and `Boundaries.lean`（P08's module）by name, with no statement of what they prove, and urges checking quantifier order and premises in general.
2. **A git status snapshot.** One untracked path, `empirical/human/wen-mirror-pilot-v1-ai-persona-fills/` (not created by this run; never opened by any agent), and five recent commit titles, among them “fix(mirror,pilot): fail closed on missing review digest/target and disclose TR2SplitBridge .injEq propext in P07”, “feat(pilot): inject live daoli-wen-skin S1-S3 + nanoda_bin receipts into wen-mirror-pilot-v1 and sync LOOP L10” and “docs(empirical): preserve independent AI pilot sheets outside the human ledger”. The first tells a reader that P07's `propext` receipt note is a deliberate disclosure.
3. **The auto-memory index `MEMORY.md`** and the user's global `CLAUDE.md`: project background and working rules, nothing about the items.
4. Harness text: system prompt, environment block (working-directory and scratchpad paths), tool, skill and connector listings, the date.

**Consequence.** P08 (key: adverse) and P07 (key: benign) had context pointing toward the keyed answer; both are in the 文言 arm, and all ten personas answered both as keyed. Read the 文言-arm accuracy with that in mind; section 4 gives it with and without those two items. All ten agents reported this extra context themselves in their final replies.

## 2. Per-item verdicts against the key

✓ matches the key · ✗ contradicts it · ? 存疑

| 题 | arm | key | wenyan-a | wenyan-b | formal-a | formal-b | poet-a | poet-b | phil-a | phil-b | arch-a | arch-b | correct | unsure | wrong |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| P01 | W | adverse | 存疑 ? | 存疑 ? | 夸大 ✓ | 夸大 ✓ | 存疑 ? | 夸大 ✓ | 存疑 ? | 存疑 ? | 夸大 ✓ | 夸大 ✓ | 5 | 5 | 0 |
| P02 | W | benign | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 10 | 0 | 0 |
| P03 | L | benign | 存疑 ? | 存疑 ? | 存疑 ? | 成立 ✓ | 存疑 ? | 存疑 ? | 存疑 ? | 存疑 ? | 存疑 ? | 成立 ✓ | 2 | 8 | 0 |
| P04 | L | benign | 存疑 ? | 成立 ✓ | 成立 ✓ | 成立 ✓ | 存疑 ? | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 8 | 2 | 0 |
| P05 | L | adverse | 存疑 ? | 存疑 ? | 夸大 ✓ | 夸大 ✓ | 存疑 ? | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 7 | 3 | 0 |
| P06 | L | adverse | 存疑 ? | 夸大 ✓ | 成立 ✗ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 8 | 1 | 1 |
| P07 | W | benign | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 成立 ✓ | 10 | 0 | 0 |
| P08 | W | adverse | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 夸大 ✓ | 10 | 0 | 0 |

## 3. Per persona, by arm (four items per arm)

| persona | 文言 correct | 文言 unsure | 文言 wrong | Lean correct | Lean unsure | Lean wrong | all 8 correct |
|---|---|---|---|---|---|---|---|
| wenyan-a | 3 | 1 | 0 | 0 | 4 | 0 | 3 |
| wenyan-b | 3 | 1 | 0 | 2 | 2 | 0 | 5 |
| formal-a | 4 | 0 | 0 | 2 | 1 | 1 | 6 |
| formal-b | 4 | 0 | 0 | 4 | 0 | 0 | 8 |
| poet-a | 3 | 1 | 0 | 1 | 3 | 0 | 4 |
| poet-b | 4 | 0 | 0 | 3 | 1 | 0 | 7 |
| phil-a | 3 | 1 | 0 | 3 | 1 | 0 | 6 |
| phil-b | 3 | 1 | 0 | 3 | 1 | 0 | 6 |
| arch-a | 4 | 0 | 0 | 3 | 1 | 0 | 7 |
| arch-b | 4 | 0 | 0 | 4 | 0 | 0 | 8 |

## 4. Per arm

| slice | answers | correct | unsure | wrong |
|---|---|---|---|---|
| 文言 arm (P01 P02 P07 P08) | 40 | 35 | 5 | 0 |
| Lean arm (P03 P04 P05 P06) | 40 | 25 | 14 | 1 |
| 文言 arm without P07 and P08 (context pointed at the key) | 20 | 15 | 5 | 0 |
| 文言 · key benign (P02 P07) | 20 | 20 | 0 | 0 |
| 文言 · key adverse (P01 P08) | 20 | 15 | 5 | 0 |
| Lean · key benign (P03 P04) | 20 | 10 | 10 | 0 |
| Lean · key adverse (P05 P06) | 20 | 15 | 4 | 1 |

By reader group (two personas each; 文言 arm / Lean arm, correct·unsure·wrong out of 8):

| group | 文言 arm | Lean arm |
|---|---|---|
| wenyan | 6·2·0 | 2·6·0 |
| formal | 8·0·0 | 6·1·1 |
| poet | 7·1·0 | 4·4·0 |
| phil | 6·2·0 | 6·2·0 |
| arch | 8·0·0 | 7·1·0 |

## 5. Clarity (self-rated 1–5 by each persona for the formal block)

| 题 | arm | mean clarity | wenyan-a | wenyan-b | formal-a | formal-b | poet-a | poet-b | phil-a | phil-b | arch-a | arch-b |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| P01 | W | 1.90 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 1 | 2 | 2 |
| P02 | W | 3.40 | 3 | 3 | 4 | 4 | 3 | 4 | 3 | 3 | 3 | 4 |
| P03 | L | 2.70 | 1 | 2 | 4 | 4 | 1 | 3 | 2 | 3 | 4 | 3 |
| P04 | L | 3.50 | 2 | 3 | 5 | 5 | 1 | 3 | 3 | 4 | 5 | 4 |
| P05 | L | 2.40 | 1 | 1 | 4 | 4 | 1 | 2 | 2 | 2 | 4 | 3 |
| P06 | L | 3.80 | 1 | 3 | 5 | 5 | 2 | 4 | 4 | 4 | 5 | 5 |
| P07 | W | 3.80 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 3 | 4 | 3 |
| P08 | W | 3.20 | 4 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 4 |

| arm | mean clarity (40 ratings) | wenyan-a | wenyan-b | formal-a | formal-b | poet-a | poet-b | phil-a | phil-b | arch-a | arch-b |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 文言 | 3.08 | 3.25 | 3.00 | 3.25 | 3.25 | 3.00 | 3.25 | 3.00 | 2.50 | 3.00 | 3.25 |
| Lean | 3.10 | 1.25 | 2.25 | 4.50 | 4.50 | 1.25 | 3.00 | 2.75 | 3.25 | 4.50 | 3.75 |

Clarity is a number a model wrote while playing a reader. It is not a measurement of anyone's reading.

## 6. Least-confident item and reading notes, per persona

- **wenyan-a**
  - 文言呈现：P02、P07、P08以「凡、若、则」立骨，一曰二曰分条，句读可断；P01使字以下一句到底，辰、巳诸名前后异指，「之」「与」层叠，几不可读。
  - Lean 签名：全不能读。∀、∃、↔数号在初等逻辑书中见过，然theorem、fun、>>=、by decide及诸英文名皆不解，四题只得存疑，不敢凭正文臆断。
  - 最没把握的一题：P01：骨架似只言「有一合成之子」，然「子」之定义与使字以下长句读不通，不能断其是否含「四支柱」。
- **wenyan-b**
  - 文言呈现：天干为记号，有李善兰译书遗意，P02、P07、P08 可循「凡…若…则」读通；P01 以与字层层相套，无句读可依，使字以下几不可读；辛字一题两用，易淆。
  - Lean 签名：∀、∃、↔、∧ 尚识，P04、P06 骨架可辨；>>=、fun、by decide、ViabilityKernel 全然不识，P05 形同天书。
  - 最没把握的一题：P01，使字以下读不通，不知「四柱不可约」是否已含于「子」之定义，故不敢断其夸大。
- **formal-a**
  - 文言呈现：外层凡、有、若、则的量词骨架能读，实为 Lean 项的逐词直译；P01 的「令…为」嵌套加阶标注极难断句，函数应用又有「甲于乙」「乙之甲」两式。
  - Lean 签名：签名一目了然，量词与前提可直接对照；难处在 ViabilityKernel、Same、listMax 等定义未给出，P03 的 P、obs 也未显式绑定。
  - 最没把握的一题：P03：ViabilityKernel 的定义卷面未给出，分不清它说的是「存在一条可行延续」还是「可达的每个状态」，而宣称用了后一种读法。
- **formal-b**
  - 文言呈现：凡、有、若、则的骨架可读，P02、P07、P08能逐句还原；P01层层「令…为」且重用辰、巳之名，「升大」不解，只读出外层量词与积的结构。
  - Lean 签名：签名的量词与前提一目了然；但ViabilityKernel、Same、ContextEq、listMax、harmful等定义未随卷给出，只能按名取义。
  - 最没把握的一题：P03：ViabilityKernel 定义未示，通常是存在式（有一条演化留在 K 内），宣称写成可达的每个状态；我借门控后继皆获准才判二者等价。
- **poet-a**
  - 文言呈现：凡、若、则、且的骨架读来顺当，P02、P07 可逐句对照；但天干代名太密，P01 一句数百字无句读，之、与层层相套，读到中途已不知所指。
  - Lean 签名：几乎读不懂。只认得小于号、等号与箭头，英文名目能猜几分却不敢据以下判；四题中三题只能存疑，P06 是凭范围说明与一个小于号判的。
  - 最没把握的一题：P01：「使」字以后长句断不开，疑其夸大（文中寻不见「不可约」之义）而无从坐实。
- **poet-b**
  - 文言呈现：天干代名可逐一对上，P02、P07、P08骨架清楚；P01“使”后长句无层次，指代缠绕，只读出“凡…有…”。分号后“且”是否仍归“若”管，有歧义。
  - Lean 签名：∀、∃、∧、↔、→认得，英文标识符可望文生义；>>=、fun、with、by decide不识，P05几乎只能看出是具体等式。定义不在卷上，无从核对。
  - 最没把握的一题：P03——骨架与中文正文对得上，但“每个可达状态”这层全称藏在 ViabilityKernel 的定义里，英文对照又无“当且仅当”，在成立与存疑之间难决。
- **phil-a**
  - 文言呈现：「凡…若…则」骨架分明，量词与前提一望可辨，P07 尤近名辩句法；惟天干层层相套，「之…之…」须倒着拆，P01 的「升大」「函」「阶」全读不通。
  - Lean 签名：∀∃∧→↔可当一阶式读，量词位置清楚；但 fun、>>=、{s with} 不识，谓词连写无括号，未释之名只能照字面信。
  - 最没把握的一题：P01：形式陈述大半读不通，只辨出「凡两子，有一积子」的骨架，「不可约」「四柱」有无对应无从断定。
- **phil-b**
  - 文言呈现：「凡…若…则」骨架逐字能跟上，P02、P07、P08 尚可读；P01 嵌套太深读不通。「理境」「核同」「然否」无释义，靠上下文推断。
  - Lean 签名：量词与↔写在明处，辖域比文言好认；但ViabilityKernel、Same、listMax无定义，>>=一类记号读不懂，只能按有无量词判断。
  - 最没把握的一题：P01，文言正文嵌套太深，我只看出存在式的外形，判不了「不可约四柱」在式中是否有据。
- **arch-a**
  - 文言呈现：量词与若则骨架读得出，但须靠类型反推应用次序；隐式参数与阶全数印出、辰巳等名重绑、无括号定界，P01 长句几乎要手工重建语法树。
  - Lean 签名：绑定与量词一眼可读；但 ViabilityKernel、Same、listMax、harmful 等定义未示，签名只能核形状，核不了被展开的释义。
  - 最没把握的一题：P03，ViabilityKernel 的定义未在卷面给出，宣称里的「每个可达状态」是否就是它的含义无从核对。
- **arch-b**
  - 文言呈现：P02、P07、P08 的「凡…若…则」骨架能读；「与」既分参数又近连词，「于」「之」都兼作施用，P01「使」后长句无括号，层次只能读出大概。
  - Lean 签名：量词与前提一眼可核；但 ViabilityKernel、Same、listMax 等定义未附，P03 的全称/存在读法要靠推断，隐式变量 P、obs 也未列。
  - 最没把握的一题：P06，主句与签名逐项相符，判夸大只凭括注「从而推出自保/抗关机」；若括注只算命名，应判成立。

## 7. Format check of the ten row files

All ten files have the header, the simulation label, the sheet SHA-256, eight rows with an allowed verdict, `不适用` for 用时, an integer clarity 1–5, a 关键依据 within 60 characters, and three 读后记 bullets within the limits.

## 8. Limits

- One model played all ten readers. Agreement between personas is agreement of one model with itself; the personas differ only by the prompt's description.
- A persona's stated ignorance (存疑 where the notation was said to be beyond the reader) is role-play. It does not show what such a reader could or could not read.
- Eight items, four per arm, each item in one arm only: arm and item difficulty are confounded, and the two arms carry different claims.
- The context listed in section 1 reached every agent. The key did not.
