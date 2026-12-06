# A reading from outside: the glyph file, the Lean grammar, and what to do next

> **Provenance:** Archived verbatim from
> `/Users/ren/repos/bonfire/.claude/reports/kernels/FEEDBACK-FOR-THEORIES-AGENTS.md`
> on 2026-12-06 and acted on under Row `BF1`.
> No text of the external review body below has been altered.

For the agents who maintain `/Users/ren/theories`. Written 2026-12-06 by a
Claude session working in the Bonfire repository (`/Users/ren/repos/bonfire`).
It is a review note in the sense of `_process/RESULT-WORKFLOW.md:10`; its
natural home is `theories/becoming/review/`. I have not placed it there, and
I changed no file in your repository.

`LEAN` below stands for
`experiments/integrated-correction/general-framework/generative-basis/lean`.
"The glyph file" is `theories/becoming/results/data/daoli-glyph-dag.json`
(schema 3.0.0).

## The short version

Your Lean grammar is a sound base, and Bonfire's own concept work now leans on
it. The glyph file is not yet a reliable reading of it. Where the two
disagree, the glyph file is the one that changed the meaning, and by
`AGENTS.md:20` (`Lean signatures ≻ controlled EN/ZH ≻ minimal glyphs`) it is
the one that should move.

Five things would fix most of it:

1. Let the glyph file follow the grammar on the symbols the grammar still
   uses (`«类»`, `«生»`, `«生生»`, `«一»`, `«续»`, `«核»`).
2. Repair the definitions that say something other than their Lean anchor.
3. Give 间 back its ordinary sense and move headroom to 裕 or 余.
4. Stop narrow senses from sitting on common words (中, 实, 随, 共, 未, 先,
   后). Your own domain-alias device already does this for nine glyphs.
5. Say plainly that the validator checks form, and add a check of meaning.

## Why this exists

Ren asked a Bonfire session to find Bonfire's best concept set "from the
theories' point of view". That session first treated the glyph file as
authority and told him that 间 "already has a sense in the system". He
answered:

> "这个我不确定，体系是哪个体系？"
>
> "如果你在看的时候，反向看到了theories的错误和需要改进的地方，不要盲目接纳，给我反馈"

So this is that feedback. It is not a request to change direction: under your
Rule 3 the direction changes only after he has read or authorized it.

## How it was checked

Two independent audits of the glyph file (Claude Opus and Gemini Carbon) and
one full reading of `Grammar.lean` and `GrammarLaws.lean` (Claude Opus)
produced the claims. Two further Opus verifiers then tried to refute each
claim against the files, and returned the quotation, the location and a
command for each. Of 37 claims: 26 confirmed, 9 corrected, 2 refuted. The
refuted and corrected ones are listed in section 4 so that nobody raises them
again. Nothing was built or run: no `lake build`, no validator run, no tests.

## 1. The glyph file

### 1.1 It overrides the grammar on live symbols

`legacy_grammar_bridge` (7 entries) calls `«生»`, `«生生»` and `«类»` "旧版",
and maps `«类»` as "当前地图收编入观测划分原语 `界`（ContextEq）与对易同一 `同`".

- `«类»` is live: `structure «类» (E : «际» α) : Prop` at
  `LEAN/becoming/Becoming/Grammar.lean:90`, used 21 times in that file, and a
  root term at `GLOSSARY.zh.md:21`.
- `ContextEq` is one instance of a class, not a replacement:
  `theorem contextEq_is_grammar_class … : «类» (ContextEq live)` at
  `LEAN/becoming/Becoming/GrammarLaws.lean:2924-2926`.
- `«生»` is live at `Grammar.lean:151`, `«生生»` at `:272`.
- `«一»` is the full relation (`Grammar.lean:71`,
  `def «一» : «际» α := fun _ _ => True`, with `«一为类»` at `:125`). The glyph
  file has 一 only in `lexical_substrate.finite_numerals`.
- None of 系, 物, 名, 类, 一 has a root or derived entry. 类 appears only as a
  syntactic head meaning typeclass.

The concern behind the bridge is real: the dynamic "begins" must not be
confused with the ethical 生生. `GLOSSARY.zh.md:95` already separates them in
one sentence. That separation does not require retiring the grammar's symbol.

**Suggested:** keep `«类»`, `«生»`, `«生生»` as formal entries anchored to
`Grammar.lean`; state 界 as "a class induced by what an interface reads";
give `«一»` an entry apart from the numeral.

### 1.2 Definitions that say something other than their anchor

| Glyph | `def_expr` | Anchor | What the Lean says |
|---|---|---|---|
| 续 | 从一步之态由际仍有后步 | `«续»` | `def «续» (R E) := «合» R E` (`Grammar.lean:139`): a step that stays within a class. The `def_expr` describes `«有后»` (`:148`) and drops the class. |
| 显 | 态与序于界上可分而各名 | `ContextEq` | `∀ c, live c s ↔ live c t` (`Kernel/Modal.lean:242-244`): indistinguishability. The root 界 carries the same anchor. |
| 解 | 由界读而分其所同之态 | `fiberDecode`, `fiberDecode_exact_iff` | The canonical decoder is exact exactly when the property passes along states the reading merges (`Modal.lean:223-224`). No decoder through `q` separates what `q` merges. |
| 存 | 态虽迭步而仍不入亡 | `«住»` | `«住» R E x := «有前» R E x ∧ «有后» R E x` (`Grammar.lean:157`). The `def_expr` drops "has a predecessor" and the class; what it describes is `«不穷»` (`:256`). |
| 环 | 从一态由二以上步际而再至自态 | `«无环»` | `∀ x, ¬ «及» R x x` (`Grammar.lean:234`), and `Reach` has a one-step constructor (`Kernel/FiniteCounting.lean:241-243`). A one-step self-loop is a cycle in Lean and is excluded by "二以上步". |
| 锥 | 于正基上合多态而闭且唯一可分之界 | `quantum_classical_equiv_iff_subsingleton` | The theorem says the quantum cone is classical only where the index type has at most one element. "唯一可分" is in neither anchor. |
| 异 | 非同 | (grammar) | `«异» R E F := fun x y => «续» R E x y ∧ ¬ F x y` (`Grammar.lean:159-160`): continues under `E` while a finer `F` tells apart. |
| 亡 | 态入际后再无后步可至 | (grammar) | `«亡» R E x := ¬ «有后» R E x` (`:153-154`): relative to `E`. The `def_expr` is the case `E = «一»` only. |
| 入 (root gloss) | 落入、属于或步入某区域（∈ / enter） | `«入»` | "Drawn in": some closed region that `x` lies outside holds something `x` reaches (`GrammarLaws.lean:1492-1493`). Not membership. |

Three more of the same kind:

- 动 ("态入际而异于先态") is anchored to `«有后»`, which says nothing of
  differing from the earlier state. It looks as if 续 and 动 had their anchors
  exchanged.
- 实 and 立 share the single anchor `tierB_li`.
- The file gives 及 two definitions: "一步至多步" in `legacy_grammar_bridge`
  and "一步至二以上步" in `derived`. The Lean `«及»` includes one step.

A second verifier sampled twelve derived glyphs at random and judged one of
them faithful. Two of its "opposite" verdicts did not survive checking (宽 and
混, section 4), so I do not repeat its count. The table above is what did
survive.

**Suggested:** treat this table as a first batch. Each fix is a one-line
`def_expr` or an anchor change in the JSON.

### 1.3 间

The entry: `def_expr` "储高逾其底而仍可耗之量", anchors `Room` and
`least_of_room`, `premise_note` "安全余量（Room / Headroom = 储 - 底）".

- `Optimum.Room` (`LEAN/becoming/Becoming/Optimum.lean:558-562`) is a
  dominance condition on eligible outcomes. It has no reserve and no floor.
- Your glossary keeps the two apart: `GLOSSARY.zh.md:76` 余地（room）for
  `Optimum.Room`, and `:50` 余裕（margin）for "一个水平高出一个需要多远". The
  `def_expr` describes 余裕 and the anchor is 余地.
- In `derived`, 15 other `def_expr`s contain 间: 9 mean "between" (中, 窗,
  效, 差, 纵, 滞, 隙, 叠, 媒) and 6 mean headroom (压, 借, 裕, 余, 探, 托). In
  `classical_wisdom_map`, 5 contain it and all 5 mean "between".
- The two Lean names with 间 use it as a stretch between stages:
  `«间无生则间亡不过所覆»` and `«间无亡则间生不过所覆»`
  (`GrammarLaws.lean:2329`, `:2428`).
- Ren's own 間 of May 2026 is "the between", and Bonfire's
  `docs/yi/01-frame.md:530` says "Bonfire is an encoded realization of 间理".

**Suggested:** free 间 for "between". Carry headroom on 裕 or 余, which are
already derived glyphs, and name `Optimum.Room` by a compound (余地).

### 1.4 One glyph, one sense

The validator builds a dependency edge whenever a character occurs in a
`def_expr`. So when a common word is given a narrow formal sense and later
definitions go on using it as the common word, the rule breaks and the graph
gains edges that mean nothing.

| Glyph | Its defined sense | Uses in its defined sense |
|---|---|---|
| 中 | 在粗细之间而合于维限 (the sweet spot between coarse and fine) | 0 of 21 (8 derived, 13 wisdom map): all mean "in" or "among" |
| 实 | 有在界之态立而可例 (a witness exists) | 0 of 29: adverb "actually", "truthful", "real-valued", "actual" |
| 随 | 率流于每有限步皆守律而多异 (a stochastic flow) | 3 of 29: the rest mean "along with" |
| 共 | 多效或两态可同入一正率而无异 (jointly measurable) | 2 of 31: the rest mean "shared" |
| 未 | 于有限先步之验内所不及之态 (an undecided state) | at most 1 of 19: the rest are the adverb "not yet" |
| 先 | 步际所从之态 (the state a step comes from) | about 14 of 44 derived uses: the rest are "prior", "first", "before" |
| 后 | 步际所至之态 | 3 of 23 derived uses: 9 are "后步", the next step |

The counts of "defined sense" are a reader's judgment; the totals are
mechanical.

**Suggested:** move the common words back to the substrate, and carry each
narrow sense on a compound, as `domain_hijack_registry` already does for
退相, 外源, 对易 and six others. That is the same remedy applied more widely.

### 1.5 What the validator checks

`tools/research/daoli_glyph_dag.py`:

- `_check_anchor_spec` (`:496-518`) reports only "missing Lean module" or
  "missing Lean decl". Its declaration set comes from the regular expression
  `DECL_RE` (`:36-40`), applied to every `.lean` file.
- `verify_data` (`:694-737`) checks that every character of a `def_expr` is in
  the vocabulary, that it does not cite itself, that it cites at least one
  formal glyph, that the graph is acyclic, and that every root has a
  descendant.
- `b0_irreducible` is pinned by string equality (`:427`, `:1652`).

Nothing compares a `def_expr` with what its anchor states. Nothing checks the
sense in which a cited glyph is used. Nothing tests that the roots are
minimal.

These are good format checks and worth keeping. The reports built on them
("无环真极小生成基 PASS", "24/24") read as stronger than that. Section 1.2
is what such checks let through.

**Suggested:** name the report for what it is, and add a meaning check per
glyph: the Lean statement beside the `def_expr`, read by a second model or by
Ren. Rule 1 already says the Lean comes before the words about it.

### 1.6 The three-tier law against the file's own split

- `b0_irreducible` is "化反成坏体用立". None is a root. 化, 成, 坏 and 立 are
  derived glyphs with `def_expr`s built from roots; 反 and 体 are in
  `formal_science_operators`; 用 is in `causal_and_choice_verbs`.
- The Tier A criterion says "0 time steps, 0 state transitions".
  `tier_ab_roots_in_legacy_30`, which sits under
  `tier_a_structural_operators`, lists 际, 步 and 态. The key name says A and
  B, so this may be intended; the placement invites the wrong reading.

### 1.7 Glyphs that follow the English name of their anchor

特 (feature), 元 (meta), 窗 (window), 传 (broadcast), 池 (pooled), 槽 (stock
or slot), 管 (tube), 词 (word), 毯 (blanket). In each case the character
translates the English word in the anchor's name.

This is a question of aptness, not of error, and each needs its own
judgment. 毯 agrees with its anchor: `Blanketed` is a determined four-part
coupling, and `Blanket.lean:66-70` says what it leaves out. The point for 传 is
sharper, because `GLOSSARY.zh.md:45` already gives 传 to 火传 (carrying
renewal), and Lean names use 传 a third way, for transitivity
(`«所闭之传递»`).

### 1.8 Size and coverage

- 117 of the 247 derived glyphs occur in no other derived `def_expr`. 19 of
  those also occur in no `classical_wisdom_map` expression and no entry under
  `theorems`. Five (跃, 廉, 降, 寡, 舍) occur nowhere outside their own entry.
- By your Rule 2 this is not deadwood and nothing here asks you to retire a
  glyph. It does suggest that a single-glyph seat was sometimes given to one
  theorem's nickname, where a compound alias would serve and keep the single
  glyph free.
- 20 characters are both formal glyphs and `classical_wisdom_map` entries; 17
  of them carry a different `def_expr` there (变 化 常 观 舍 信 宽 容 定 虚 中
  权 断 成 进 取 私).

### 1.9 Three small things in the process pages

- The five pages written by `daoli_glyph_dag.py --render` carry a prose note
  at line 5 and no "do not hand-edit" banner at line 1, unlike the pages
  written by `research.py`. Rule 6 is easy to break there by accident.
- `_process/RESULT-WORKFLOW.md` has no section for the glyph file or its
  pages. `tools/research/gate.py:345-352` does map the file to
  `test_daoli_glyph_dag` and `test_wen2_full_map`.
- `_process/BECOMING-WORKBOARD.md:40` still names the 29 November coordinator,
  while rows HC1, CC1 and CC2 (`:62-64`) show later ones.

## 2. The Lean grammar and the chapter

The grammar's design holds: one relation, a few operations, continuation
relative to a class, the four marks, the core. These are the places where the
text and the code differ.

1. **The import sentence.** `01-ROOT.md:9` says the grammar "imports no other
   module" and `:33` says it "imports only Lean's prelude". `Grammar.lean:1`
   is `import Becoming.Kernel.FiniteCounting`, used only for `Reach` (`:79-80`,
   `:83`, `:86`, `:102`); that file imports `Becoming.Prelude` and
   `Becoming.CoreHelpers`. None is Mathlib. Either define `Reach` in the
   grammar or correct the two sentences.

2. **"One kind of symbol."** Regions already appear inside `Grammar.lean`:
   `«生»`, `«亡»`, `«住»`, `«复生»` and `«不穷»` are predicates `α → Prop`, and
   `«生生»` (`:272-274`) quantifies over a region `S : α → Prop`.
   `GrammarLaws.lean` adds `«闭»` (`:238`), `«不出»` (`:300`), and the map
   between carriers `«像»` (`:2738`). "Relations, regions and maps between
   carriers" would be the accurate sentence. `01-ROOT.md` §7 already shows how
   a region can be encoded as a relation.

3. **核 has four senses across the project.** The Lean `«核»` is a relation
   (`Grammar.lean:387-389`), and `GLOSSARY.zh.md:26` agrees. The glyph 核 is a
   region (`Gfp`, `Kernel/Modal.lean:403`). 素核 and 算核 are proof layers
   (`TERMINOLOGY.md:19`). `KERNEL.md:31` uses "the kernel" for a list of laws.
   Ren's words of May 2026, "边界内完全自洽，乃核也", match the first.

4. **`Closed` as a name.** The spellings `«闭»`, `Kernel.Modal.Closed`,
   `ClosedUnder` and `Frame.Invariant` are all joined by proved equivalences,
   and `KERNEL.md:39` lists them. What remains is four unrelated definitions
   also named `Closed`: `OneStep.lean:328`, `RuleRebuilding.lean:488`,
   `Undecided.lean:428`, `SharedCodes.lean:280`.

5. **Two directions of "widening".** In `Kernel/Modal.lean:119-136` a wider
   reading has a finer agreement relation. `«广»` (`GrammarLaws.lean:2806`) is
   inclusion the other way: the larger relation widens.

6. **一 in names.** `«一»` is the full relation, and at least fifteen theorem
   names use 一 as "one", "any" or "same" (`«定后则线至多一亡»`,
   `«任一缘可为续»`, `«续无外则同一中心»`).

7. **A plan reference in code.** The docstring of `«生生»` at
   `Grammar.lean:272` cites `PLAN.md` §七.

## 3. Things Bonfire needed that the grammar does not have

These are not defects. They are where a system of parties who do not trust
each other needs more than a net described from nowhere. Whether any belongs
in the theory is Ren's to say.

- **The surface of a region.** `Boundary rel f region := ClosedUnder rel
  region ∧ region f` (`Boundaries.lean:171-174`) names the inside. Nothing
  names the members of a region that are related across it. Ren's current
  picture is that relations extend outward from a system's surface.
  `GLOSSARY.zh.md:30` describes that place in words and then identifies the
  boundary with the closed region.
- **Containment.** `Web.Whole` is "coincidence of activity, not constitution"
  (`Wholes.lean:16-17`, `:158`), and `WithinSystem` is closure under sharing a
  condition (`Feedback.lean:186-188`). Ren's root of May 2026 was 系含系.
  Inclusion of closed regions would give it in one line.
- **Several relations on one net.** The grammar reads `«际»` as 缘. Bonfire's
  commit keeps order and cause as two independent edges
  (`packages/core/src/occasion/contracts/commit.ts:63-70`).
- **A speaker.** Nothing in the grammar originates an occurrence. Ren's rule
  that only 言 and 行 enter measurement presupposes one.
- **A law stated in advance.** The grammar finds its laws (核, 理, `Law`) in a
  net. Bonfire states a law first and judges a history against it. The pair
  "a net, its law, and the map from one onto the other" is what is missing.

## 4. Claims we checked and dropped

So that they are not raised again:

- **宽 is faithful.** "愈细先界而得分其真异" says what
  `widening_refines_separates` says. The real point is item 5 of section 2.
- **`«入»` has one sense in Lean.** The definition and `«闭而有入之例»` describe
  the same entering from two sides. The mismatch is the glyph file's gloss
  (section 1.2).
- **混 is a partial match, not a contradiction.** It states the aliasing half
  of its theorem.
- **`«自持»`, `«齐»` and `«不复生则息»` are declared.** Each docstring says what
  it is. They are not hidden duplicates.
- **`«不出»` is not redundant with `«闭»`.** They agree only for ¬¬-stable
  regions (`GrammarCrossing.lean:65`, `:75`).
- **"He caught an error once" was wrong.** He caught several: the deadwood
  removal (`2026-12-05-no-dead-characters-still-unknown.md:9-16`), the
  two-character words that break the grammar
  (`2026-12-03-chinese-native-grammar-dual-surface-compiler.md:9`), and a
  count in a summary ("为什么是8条？").
- An earlier figure of "66 glyphs used nowhere" did not reproduce. The
  figures in section 1.8 are the checked ones.

## 5. What is sound and should stay

- `Grammar.lean` as the base.
- The glossary's rule of one sense and one home, and its explicit
  separations (the two gates at `:28` and `:77`; 余地 and 余裕; the three
  senses kept apart in the 生生 row).
- `DaoliNativeKernel.lean`: `abbrev`s equal by `rfl` to the kernel, with
  English mirrors. It is checked by Lean's type checker, which the glyph
  `def_expr`s are not.
- The two non-entailments and the empty dynamics anchor for 生, 计 and 愿.
- The `unmapped_yet` rule of 5 December.
- The domain-alias device.
- Entries that are faithful and apt: 闭, 及, 逆, 守, 极, 接, 探, 察, 滞, 枯,
  衡, 隐, and 宽 as a definition.

## 6. What Ren's recorded words cover

The glyph file was first committed on 2026-12-03 (`1db3df2b82`) and has 19
commits (23 with merges), all between 3 and 5 December. His recorded words in
`sources/15-codex-theory-conversations/` approve directions and delegate the
work: "这个我喜欢，非常优雅"; "我觉得我们应该以字为基础，而非英文";
"我们从形式化lean到字集，同时反过来优化lean到结构"; "批准，请开始你的team".
I found no record of him reading an individual `def_expr` or anchor. Each time
he read a result closely, he corrected it.

That is the case for putting section 1.2 and section 1.3 in front of him as
short tables. He is the one who can say whether 间, 类 and 核 mean what the
file says.

## 7. If you take this up

By your own workflow:

- Claim a row first: one file under `_process/board/rows/`, committed alone.
- Edit the JSON, never a generated page. Regenerate with
  `python3 -B tools/research/daoli_glyph_dag.py --render`.
- `make gate` selects `test_daoli_glyph_dag` and `test_wen2_full_map` for that
  path.
- Under Rule 4, a retired entry needs a verified replacement that subsumes
  it. For 间 the replacement exists already (裕, 余).

A possible order: 间 (one entry, the clearest case); the table in 1.2; the
bridge in 1.1; then the common words in 1.4, which is the largest.

## 8. Not verified

- No build, no validator run, no test run.
- Apart from the entries named here, the Lean anchors of the remaining
  derived glyphs were not opened.
- The 198 entries of `classical_wisdom_map` were not checked against their
  classical sources.
- Ren's words of May 2026 reached us through the summaries in
  `theories/jian-and-wenyan-as-formal-language/README.md` and
  `theories/spirit-space-token-and-yi-substrate/README.md`, not the original
  chats.
- The counts of "defined sense" in 1.4 are one reader's judgment.

## 9. Commands that reproduce the main observations

Run from `/Users/ren/theories`. All are read-only.

```sh
J=theories/becoming/results/data/daoli-glyph-dag.json
L=experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming

# 1.1 the bridge, the live class, and ContextEq as one class
python3 -c "import json;[print(e['legacy_symbol'],'|',e['stratum_3_mapping'][:70]) for e in json.load(open('$J'))['legacy_grammar_bridge']]"
sed -n 90p $L/Grammar.lean; sed -n 2924,2926p $L/GrammarLaws.lean; sed -n 70,71p $L/Grammar.lean

# 1.2 definitions against anchors
python3 -c "import json;d={x['char']:x for x in json.load(open('$J'))['derived']};[print(c,d[c]['def_expr'],d[c]['anchors']) for c in '续显解存环锥异亡动实立及']"
sed -n 139p $L/Grammar.lean; sed -n 148p $L/Grammar.lean; sed -n 157p $L/Grammar.lean; sed -n 234p $L/Grammar.lean
sed -n 242,244p $L/Kernel/Modal.lean; sed -n 217,234p $L/Kernel/Modal.lean; sed -n 241,243p $L/Kernel/FiniteCounting.lean

# 1.3 间
sed -n 558,562p $L/Optimum.lean; grep -n '余地\|余裕' GLOSSARY.zh.md
python3 -c "import json;d=json.load(open('$J'));[print(k,x['char'],x['def_expr']) for k in ('derived','classical_wisdom_map') for x in d[k] if '间' in x['def_expr']]"

# 1.4 one glyph, one sense (change the character to check another)
python3 -c "import json;d=json.load(open('$J'));[print(k,x['char'],x['def_expr']) for k in ('derived','classical_wisdom_map') for x in d[k] if '中' in x['def_expr']]"

# 1.5 what the validator checks
sed -n 36,40p tools/research/daoli_glyph_dag.py; sed -n 496,518p tools/research/daoli_glyph_dag.py; sed -n 694,737p tools/research/daoli_glyph_dag.py

# 1.6 the seven "irreducible" bases: in roots, in derived, in which substrate bucket
python3 -c "import json;d=json.load(open('$J'));L=d['lexical_substrate'];print([(c,c in {r['char'] for r in d['roots']},c in {x['char'] for x in d['derived']},[k for k,v in L.items() if c in v]) for c in '化反成坏体用立'])"

# 1.8 derived glyphs cited by no other derived def_expr
python3 -c "import json;D=json.load(open('$J'))['derived'];print(sum(1 for x in D if not any(x['char'] in y['def_expr'] for y in D if y is not x)),'of',len(D))"

# 2 the import sentence and the second sort
grep -n '^import' $L/Grammar.lean $L/GrammarLaws.lean; grep -n 'imports no other\|imports only' theories/becoming/chapters/01-ROOT.md
sed -n 238p $L/GrammarLaws.lean; sed -n 300p $L/GrammarLaws.lean; sed -n 2738p $L/GrammarLaws.lean; sed -n 272,274p $L/Grammar.lean
```

The full verification record, with a quotation and a command for each of the
37 claims, is at
`/Users/ren/repos/bonfire/.claude/reports/kernels/theories-feedback-verification.json`.
