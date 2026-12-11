# The classical skin (文言皮): grammar of stages 0 and 1

> **Status (2026-12-11).** Stages 0 and 1 of lane C of [`ROUTE.zh.md`](../../../docs/design/wen-unification/ROUTE.zh.md):
> the bracketless classical skin for **signatures** over the native store.
> Implemented in [`src/classical/`](src/classical/mod.rs), gated by
> [`tests/classical_gates.rs`](tests/classical_gates.rs).
>
> **Measured** (focused run of this crate's tests, not a full suite): all 187
> signatures of the native corpus (`wen/wen-native/*.wenz`: 13 units, 90 laws,
> 79 definitions, 18 inductive types) are said in the classical skin and read
> back to the same `FaceId` and `RootId`, bit for bit. 159 need no naming step;
> 28 need 108 between them. Nothing is refused on this corpus.
>
> **Stage 1 added** (same focused run): rule A1 (§7a), a second reader that
> tries every segmentation and every derivation, so that a text with two legal
> readings is refused (`E-CLS-AMBIGUOUS`) instead of read by preference; each
> of the 187 printed texts has exactly one derivation, the deterministic
> reader's. The per-item results are frozen in
> [`tests/data/classical_signatures.tsv`](tests/data/classical_signatures.tsv)
> (no item fails). All 90 laws keep their unit's `FaceId` and `RootId` from the
> bracketed Chinese source through this skin to the bracketed English skin and
> back. The appendix shows ten laws as printed.
>
> **Not covered:** proof bodies and shown bodies of definitions; the item
> metadata (reach, role beyond law / definition / type, wall, shown / hidden /
> posited, stratum); author-chosen local names; anaphora. See §15.
>
> **Standing of the claims below.** "One reading" claims about the grammar are
> arguments about a deterministic procedure (the reader never backtracks); they
> are not machine-checked proofs. What *is* checked, for every text read, is
> the instance: A1 searches all readings of that text and refuses it unless
> there is exactly one. Whether the text *reads as good classical
> Chinese* is a judgement for a human reader; §13 gives the evidence to judge by.

The classical skin is a third surface over the same checked nodes
([`Xing`](../daoli-wen-li/src/xing.rs)). The two bracketed skins print and read
`.wenz` s-expressions; this one prints and reads sentences such as

```text
立律曰逾传。
凡甲、乙、丙属数，
若不逾于甲与乙且不逾于乙与丙，
则不逾于甲与丙。
```

with no bracket, no ASCII, no `->`, `=>`, `:` or `@`, and no mark other than
`。，、；`. The design it answers to is
[`ONE-WEN.zh.md`](../../../docs/design/wen-unification/ONE-WEN.zh.md) §1, §4 and
§9, and the "zero Western skeleton" rule of
[`02-wen4-classical-medium…`](../../../docs/design/wen4-master-plan/02-wen4-classical-medium-and-narrative-history.md) §2.

## 0. What is checked

For every item of every unit:

1. the printer says the signature from the committed nodes
   (`unit_signatures_to_classical`);
2. the text is lexed again and must give back exactly the words that were
   written, else the item is refused (`E-CLS-COLLISION`);
3. the reader turns the text into the skin-independent surface tree
   (`parse_signature`), with naming steps substituted back, and a second
   reader that picks nothing confirms that the text has no other reading
   (A1, §7a);
4. that tree replaces the bracketed signature of the original declaration
   (`ClassicalItem::graft`), the body stays as it was, and the ordinary
   elaborator seals the unit again over a store holding only the earlier units;
5. the sealed unit's `FaceId` and `RootId` are compared with the original's.

Step 4 means the classical skin adds **no** elaborator: one lowering, three
readers. Step 5 means the judge is the content hash, not a comparison written
for this skin.

The reader produces no nodes and is not trusted: a wrong reading changes the
face (gate `a_changed_statement_changes_the_face_and_the_law_refuses_the_proof`).

## 1. The idea in five lines

* A **word** stands alone: a name, a sort, a function type `自…至…之映`.
* A **chain** applies words from left to right with `之`: `甲、乙之数加` is
  `数加 甲 乙`, `甲之数继之数继` is `数继 (数继 甲)`.
* An **application** is a sentence: `头于参与参`. Its last argument may itself
  be an application or a clause, and then runs to the end of the frame.
* A **clause** is a telescope and one conclusion: `凡…属…，若…且…，则…`.
* What fits none of these is **named first**: `令丙为…；`. The reader puts the
  named thing back, so naming changes no node.

There is no precedence table. There are three positions, and each has one form.

## 2. Lexical rules

**L1 Characters.** The text is Han characters (CJK unified ideographs) and the
four stops `。，、；`. White space is layout: it is taken out before the words
are read, so it neither joins nor separates words. Every other character is
refused (`E-CLS-FOREIGN`): ASCII, any bracket, `：`, `？`, `！`, `→` and the
like. `「」『』` are refused in a signature (`E-CLS-QUOTE`: they quote text, and
a signature quotes none).
*One reading:* a character is in the alphabet or the text is refused.

**L2 Keywords.** Thirty, closed:

| group | keywords |
|---|---|
| item heads | `立律曰` `立定曰` `立型曰` `其构曰` `其归曰` |
| universe levels | `设阶` `阶` `零` `升` `大` `极大` |
| sorts | `理境` `型` `界` |
| binding | `凡` `函` `入` `属` `置` `令` `为` |
| hypotheses | `若` `且` `则` |
| application | `于` `与` `之` |
| function type | `自` `至` `映` |

**L3 Registered names.** The zh names of the side table (items, constructors,
recursors), and the names the text itself declares (L7). A name is sayable when
it is made of Han characters and is not spelled exactly like a keyword. A name that is not sayable is not a word of this skin: every signature
that cites it is refused (`E-CLS-NAME`). Names are words; they have no internal
structure for the reader.

**L4 Local names.** The heavenly stems `甲 乙 丙 丁 戊 己 庚 辛 壬 癸`, then the
earthly branches `子 丑 寅 卯 辰 巳 午 未 申 酉 戌 亥`, then a stem and a numeral
from two: `甲二 … 癸二 甲三 …`. This is a lexical class: the lexer needs no
scope to recognise one.

**L5 Numerals.** `一` to `九十九` in the one canonical spelling (`十二`, `二十`,
`九十九`; not `一十`, not `一十二`). Anything else made of numeral characters is
refused (`E-CLS-NUMERAL`). Numerals occur only as universe levels.

**L6 Longest match.** At each position the longest of keyword, registered name,
local name and numeral is the word. At equal length a registered name beats a
local name or a numeral (`子` is a type of the corpus, so `子` is always that
type and the printer passes the local name `子` over); a registered name cannot
tie with a keyword (L3). If nothing matches, the text is refused
(`E-CLS-UNKNOWN-WORD`): an unregistered word is never guessed.
*One reading:* the lexer is a function.

**L7 Declared names.** After `立律曰` `立定曰` `立型曰` `其构曰` `其归曰` the name
being declared is read verbatim up to the next stop, and is a registered name
for the rest of the text (so an inductive can name itself in its constructors).

Longest match can still split a pair of words differently from how they were
meant when the end of one and the start of the next make a longer registered
name. The grammar never puts two names side by side, which removes most of
this; what remains is caught by rule 2 of §0. Three known hazards on this
corpus: a level literal before `阶` against names like `三阶` (Lv3); `大` before
`极大` against `大极` (Gfp); and, found by the self-check while this skin was
built, a level parameter before a numeral against local names like `甲二`
(removed by V3: the two levels of `大` are joined by `与`).

*Corrected in stage 1.* The paragraph above was wrong about text that is
*read*: rule 2 of §0 checks only what the printer wrote. For any other text,
longest match silently chose one of two legal readings whenever a registered
name was spelled like a phrase of the grammar: with `非于空` registered,
`若空则非于空` is both "if 空 then the proposition 非于空" and "if 空 then not
空", and L6 alone read the first. That is a guess, which the fail-closed rule
forbids. Rule A1 (§7a) now refuses such a text. The hazard is not
hypothetical: the corpus law `幂大于己` (lt_pow2) is one registration away from
it, since with a name `幂大` registered, `幂大于己` is also `幂大` applied to a
local `己` (gate `ambiguous_and_malformed_statements_are_refused`). L6 still
decides what a text is *lexed* as; A1 decides whether it is *accepted*.

## 3. Universe levels

**V1** `零`; a numeral; the name of a universe parameter.
**V2** `升L`: the successor of `L`.
**V3** `大L与L`, `极大L与L`: maximum and impredicative maximum.

A level stands only before `阶` (T2, T3), and a list of levels is joined by `、`.
`升`, `大`, `极大` are prefix words of fixed arity and `与` sits between the two
operands of the binary ones. *One reading:* a prefix operator with a fixed
number of operands needs no bracket; the `与` inside a level is always before
the `阶` that closes the level list, so it cannot be taken for the `与` of an
application.

Literal levels above 99 are written `升…升九十九`.

## 4. Terms

**T1 Word.** A local name bound as a binder; the name of a naming step (C6),
which stands for what it names; a registered name.

**T2 Instance.** `L、…、L阶之名`: the registered name at explicit universe
levels. `一阶之同` is `(@ 同 1)`, `甲、乙阶之积` is `(@ 积 u v)`. *One reading:*
an instance begins with a level word (`零`, a numeral, `升`, `大`, `极大`, or a
local name bound as a universe parameter), which no other term begins with.

**T3 Sort.** `理境` is `Sort 0`; `L阶之型` is `Sort (L+1)`; `L阶之界` is `Sort L`.

**T4 Function type.** `自D至D…至C之映` is `Π(_:D). Π(_:D). … C`, the variables
unused. `自` opens, `之映` closes, `至` separates; the last slot is the codomain.
Each slot is a clause. A function type is a word: it can stand anywhere a word
can, and function types nest as `自…之映` pairs: `自自乙至理境之映至乙至理境之映`
is `(乙 → 理境) → 乙 → 理境`. *One reading:* opener and closer pair off; a chain
never runs into `之映` (the reader looks one word past `之`).

**T5 Chain.** `首、次、…之头`. Read from left to right with a list in hand: the
first word starts the list; `、词` adds a word; `之词` applies that word to the
whole list, and the result is then the list's only member. At the end the list
must hold one thing (`E-CLS-TUPLE` otherwise).

| chain | node |
|---|---|
| `甲之数继` | `数继 甲` |
| `甲、乙之数加` | `数加 甲 乙` |
| `甲、乙之数加之数继` | `数继 (数加 甲 乙)` |
| `甲、乙之数加、丙之数加` | `数加 (数加 甲 乙) 丙` |
| `乙、丙之甲阶之大极` | `(@ 大极 u) 乙 丙` |

So the first argument of a chain may itself be a chain; the later ones are
single words. *One reading:* the reading is a left-to-right fold with no
choice at any step.

**T6 Application.** `头于参与参…与参`. The head is one word (a chain before `于`
is refused, `E-CLS-HEAD`). Every argument but the last is a chain. The last
argument is a chain, or an application (`头于…`, whose own arguments then run to
the end), or a clause opened by `凡 函 若 置 令`. After an argument that is a
clause nothing more may follow in this application (`E-CLS-TAIL`).

`非于丁于己` is `非 (丁 己)`; `合于辛与合于壬与非于合于癸与凡丑属乙，…` is
`合 辛 (合 壬 (非 (合 癸 (Π 丑:乙. …))))`.

*One reading:* the only question an application could raise is which head a
`与` belongs to. It belongs to the innermost one that is open; and since an
inner application can only be the last argument of the outer one, there is
never an outer argument waiting to its right. A writer who wants to say more
after a compound argument must name it (C6); forgetting to does not give an
error of form but another statement, with another face (gated).

## 5. Clauses

**C1 Clause.** Zero or more items (C2 to C6), then exactly one conclusion, which
is a term (T1 to T6). A clause is what stands in every slot: a statement, a
hypothesis, the type after `属`, the slots of `自…至…之映`, what a naming step
names, a last argument. The names a clause binds end with it. *One reading:* a
clause ends at its conclusion, and every item begins with its own keyword, so
the reader always knows whether it is still in the telescope.

**C2 Named binders `凡`.** `凡甲、乙属T，丙属U，` is `Π(甲:T). Π(乙:T). Π(丙:U). …`.
Names in one group share the type, which is read once, before any of them is in
scope. After the stop that closes a group, a local name that is not in scope
begins another group; anything else continues the clause. A name is bound once:
binding a name that is in scope, or a registered name, is refused
(`E-CLS-SHADOW`).

**C3 Hypotheses `若…且…则`.** `若H且H…` is `Π(_:H). Π(_:H). …` with the
variables unnamed. After a run of hypotheses the conclusion is introduced by
`则`; more binders may come between (`若H，凡丙属T，…`). `则` is required exactly
when the last binding item before the conclusion is a hypothesis, and refused
otherwise (`E-CLS-THEN`). A hypothesis that is itself an implication doubles
the `若`: `若若A则B，则C`.

**C4 Functions `函`.** `函甲、乙属T，body` is `λ(甲:T). λ(乙:T). body`. Same
group rules as `凡`.

**C5 A `let` node `置`.** `置甲属T为V，body` is the node `let 甲 : T := V in body`.

**C6 Naming step `令`.** `令甲为clause；` gives the name `甲` to what the clause
says, from the `；` to the end of the clause the step stands in. It is surface
only: the reader puts the named thing wherever the name is used, and no node
records the step. Substitution cannot capture, because of C2: no binder between
the step and the use can carry a name that is in scope at the step.

`令` and `置` differ as a manner of speaking differs from a thing said: `置` is a
node of the term (`Xing::Let`); `令` is not.

**C7 Stops close slots.** A group's type, a `置`'s value and a hypothesis are
closed by `，`; by `；` instead when they hold a `，` or `；` of their own. The
reader enforces this (`E-CLS-CLOSE`). Between hypotheses `且` follows directly
(`若A且B`), or after the `；` of a compound one (`若凡甲属T，P；且B`). Before
`则` the `，` of a simple hypothesis may be left out (`若A则B`). *Why:* the
clause grammar alone already gives one reading; the `；` is there so that a
human reader sees where an inner clause ends without counting.

## 6. Items

**I1 Law.** `立律曰名。` `设阶…。`? `clause。`
**I2 Definition.** `立定曰名。` `设阶…。`? (`入groups，`)? `属clause。`
The `入` groups are the definition's parameters, all named; `属` gives the type
after them.
**I3 Inductive type.** `立型曰名。` `设阶…。`? (`入groups，`)? `属clause。`
(`其构曰构名，属clause。`)\* (`其归曰归名。`)?
The `入` groups are the parameters (the node's `num_params`), `属` the rest of
the arity. Each constructor's clause is its type after the parameters, which
stay in scope; in it the inductive's own name, bare, is the node `SelfInd`.
**I4 Universe parameters.** `设阶甲、乙。` binds local names as universe
parameters for the whole item.

Naming steps may stand between `入` groups.

## 7. The grammar at a glance

```text
item    ::= 立律曰 NAME 。 univs? clause 。
          | 立定曰 NAME 。 univs? params 属 clause 。
          | 立型曰 NAME 。 univs? params 属 clause 。
                ( 其构曰 NAME ， 属 clause 。 )*  ( 其归曰 NAME 。 )?
univs   ::= 设阶 LOCAL ( 、 LOCAL )* 。
params  ::= ( 入 group+ | naming )*
clause  ::= ( 凡 group+ | 函 group+ | 若 hyp ( 且 hyp )* | let | naming )*
            ( 则 clause | term )
group   ::= LOCAL ( 、 LOCAL )* 属 clause stop
hyp     ::= clause stop?                    -- C7 says which stop, and when none
let     ::= 置 LOCAL 属 clause 为 clause stop
naming  ::= 令 LOCAL 为 clause ；
stop    ::= ， | ；                         -- ； exactly when the slot holds ， or ；
term    ::= chain | word 于 ( chain 与 )* last
last    ::= chain | word 于 … | clause opened by 凡 函 若 置 令
chain   ::= word ( 、 word | 之 word )*      -- read as in T5
word    ::= LOCAL | NAME | 理境
          | level ( 、 level )* 阶 之 ( 型 | 界 | NAME )
          | 自 clause ( 至 clause )+ 之 映
level   ::= 零 | NUMERAL | LOCAL | 升 level | 大 level 与 level | 极大 level 与 level
```

Twenty-eight rules: 7 lexical (L1 to L7), 3 for levels (V1 to V3), 6 for terms
(T1 to T6), 7 for clauses (C1 to C7), 4 for items (I1 to I4) and A1 below. The
reader is a recursive descent over this grammar with at most two words of
lookahead (`之` then `映`; a local name then its scope) and no backtracking,
bounded to 128 nested clauses, terms and levels (`E-CLS-DEPTH`).

## 7a. Exactly one reading (A1)

**A1 Fail closed, checked per text.** A text is accepted only when it has
exactly one derivation, counted over **every** segmentation of it into words
(not only the longest-match one) and every derivation of the grammar above
with C2, C6 and C7. Two or more derivations are refused (`E-CLS-AMBIGUOUS`),
also when they give the same tree; so is a search that does not end within its
budget (four million steps; the longest corpus text takes 846). The one
derivation must be the tree the deterministic reader read, or the text is
refused (`E-CLS-INTERNAL`: the two readers disagree, a bug).

The second reader ([`src/classical/readings.rs`](src/classical/readings.rs))
shares with the first only the word classes and the class of a given string
(L3 to L6's tie rule: a string that is a keyword is a keyword, else a
registered name, else a local name, else a numeral). It does not share where
words end, where any clause, term, chain or application ends, or any choice
between alternatives: it reads the grammar as a relation and keeps every
alternative.

What A1 refuses, with the gate's examples: a registered name spelled like a
phrase of the grammar (`非于空`, `数零之数继`, `数与数零`, and `幂大于己` once
`幂大` is registered). What it does not change: on the corpus it refuses
nothing, each printed text having exactly one derivation (gate
`every_printed_signature_has_exactly_one_reading`); and longest match still
refuses some texts that have exactly one reading over all segmentations
(`凡甲属三阶之型` with `三阶` registered), which is fail-closed in the other
direction and is kept: a word is never guessed.

What A1 does not settle: whether a sentence is ambiguous *to a human reader*
who does not know these rules. The texts of the gate that a person could take
two ways all have zero legal readings and are refused by the rule named
beside them (T5 `E-CLS-TUPLE`, T6 `E-CLS-TAIL` and `E-CLS-HEAD`, C7
`E-CLS-CLOSE`, C3 `E-CLS-THEN`, C2 `E-CLS-SHADOW`, T3 `E-CLS-LEVEL`); one, the
greedy `于` of T6 (`同于数与数加于甲与乙与数加于乙与甲`), has one legal
reading, which may not be the one a person expects, and is therefore not an
error of form but another statement with another face.

## 8. How each node kind is said

| node of `xing.rs` | classical form | rule | where it is exercised |
|---|---|---|---|
| `Sort` | `理境`, `L阶之型`, `L阶之界` | T3 | corpus |
| levels: zero, succ, max, param | `零`, numeral, `升L`, `大L与L`, name | V1 to V3 | corpus |
| levels: imax, a literal above one | `极大L与L`, `二` … | V1, V3 | probe unit |
| `Var` | its local name | T1 | corpus |
| `ItemRef`, `Ext` | the item's name, with `L阶之` when it has universe parameters | T1, T2 | corpus |
| `ItemCtor`, `ExtCtor` | the constructor's name, likewise | T1, T2 | corpus |
| `ItemRec`, `ExtRec` | the recursor's name, likewise | T1, T2 | corpus (验不推常) |
| `Pi`, variable used | `凡甲属T，` | C2 | corpus |
| `Pi`, variable unused, over a proposition | `若H` | C3 | corpus |
| `Pi` chain, variables unused, none over a proposition | `自D至C之映` | T4 | corpus |
| `Pi`, variable unused, over data, inside a telescope | `凡甲属T，` with a name nothing uses | C2 | corpus (量立) |
| `Lam` | `函甲属T，` | C4 | corpus |
| `App`, one argument | `头于参`; as an argument `参之头` | T6, T5 | corpus |
| `App`, several arguments | `头于参与参`; as an argument `参、参之头` | T6, T5 | corpus |
| `App`, an argument of higher order | the argument is a word, a chain (`乙、丙之甲阶之大极`), a clause in last place, or is named | T5, T6, C6 | corpus |
| `App`, head a λ (β-redex) | the head is named: `令甲为函乙属两，乙；` then `两左之甲` | C6 | corpus (验不推常), probe unit |
| `Let` | `置甲属T为V，` | C5 | probe unit only: no corpus signature holds one |
| `Ind` | the item form I3 | I3 | corpus (18) |
| `SelfInd` | the inductive's own name, bare | I3 | corpus |
| `Fix` | **none**: refused, `E-CLS-NODE` | | probe unit |

Covered: 14 of the 15 node kinds. Not covered: `Fix`, which the law admits only
under the 运 wall and which never unfolds; saying it belongs with bodies and
the 运 track, not with statements.

## 9. Local names

The source's binder names are ASCII and are not on the face, so the printer
names every local itself.

**Rule.** The `k`-th named thing in scope takes the `k`-th name of the sequence
of L4 that is not a registered name. "Named thing" means a universe parameter,
a named binder (`凡`, `函`, `入`, `置`) or a naming step (`令`), counted in the
order they come into scope. Unnamed hypotheses do not count.

Consequences:

* **Deterministic:** the name depends only on the nodes and on which names are
  registered.
* **Capture-free:** a name is given only when it is not in scope, and the reader
  refuses any text that binds a name twice (`E-CLS-SHADOW`).
* **Names are reused** when a scope has ended: the four inner quantifiers of
  `闭蕴破证` are each the next free name at their place, not four new names.
* **One sequence for everything.** Universe parameters come first because they
  are bound first: `设阶甲。凡乙属甲阶之型，…`. The reader tells a level from a
  term by how the name was bound.
* **`子` is passed over** on this corpus, because `子` is a registered name:
  after `癸` comes `丑`.
* On this corpus no signature needs more than twenty names at once, so every
  local name is one character.

**Hypotheses** are not named in a statement. A later stage that says proof
bodies needs to refer to them; the natural names are ordinals in order of
appearance (`设一`, `设二`, …), which need no word in the statement itself. A
hypothesis that later types depend on is a named binder like any other
(`凡丁属乙，若丙于丁，…`).

The reader does not require the printer's names: any local name of L4 that is
not in scope is accepted (gate `hand_written_text_reads_to_the_same_face`).
Names chosen by an author (`轨`, `步`, `态甲`) need a lexer that learns words
from binder sites; that is left to the stage that makes this skin an authoring
surface.

## 10. What the printer chooses

Several texts read to one node. The printer picks one by these rules; none of
them can change what the text reads back to, and the trusting inferencer of the
bracketed skin (`engine.rs`) is consulted for P2 and P3 only.

**P1 Names:** §9.

**P2 Register of a `Π`.** Unused variable over a proposition: a hypothesis
(`若`). A chain of `Π`s with unused variables, none over a proposition, ending
in something that is not a `Π`: a function type (`自…至…之映`). Every other
binder: named (`凡`). All leading `Π`s of a clause are flattened into its
telescope. If the inferencer cannot type a domain it counts as data.

**P3 Sentence or chain.** In clause position (a hypothesis, a conclusion, a
type after `属`, what a naming step names) an application is a sentence,
`头于参与参`. As an argument it is a chain whenever T5 can say it. One
exception: the only argument of a head, when it is a proposition, is a sentence
(`非于丁于己`, not `非于己之丁`).

**P4 Naming steps:** §11. A step is written just before the item that needs it,
or at the head of the slot inside `自…之映`. A step in scope whose named thing
occurs again (also deeper, under more binders) is reused by name.

**P5 Parameters.** The first `n` binders of a definition, `n` being the number
of parameters the side table records, and the parameters of an inductive are
`入` groups, named whether used or not.

**P6 Canonical words.** `Sort 0` is `理境`, never `零阶之界`; `Sort (L+1)` is
`L阶之型`; a level that is a numeral is written as one.

**P7 Layout.** A line ends after `。`. In a sentence-level telescope each run of
binders, each run of hypotheses, each naming step and the conclusion starts a
line. Layout is white space and carries no meaning (L1).

## 11. Naming steps: which shapes need them

Three shapes cannot be said in place. This is the full list for the node kinds
of §8; the counts are for the 187 corpus signatures.

**N1 A non-final argument that is an application T5 cannot say**: one of its
own arguments after the first is not a word, or its first argument is not
itself a chain (63 steps). Smallest example, `加继右`:

```text
(同 数 (数加 m (数继 n)) (数继 (数加 m n)))        ; .wenz, levels left out

凡甲、乙属数，
令丙为数加于甲与乙之数继；
一阶之同于数与丙与甲、乙之数加之数继。
```

The second argument of `同` is `数加 m (数继 n)`. A chain cannot say it, because
its second argument `数继 n` is not one word; a sentence cannot stand there,
because it is not the last argument. The third argument, by contrast, is the
chain `甲、乙之数加之数继`.

**N2 A non-final argument that is a binder form** (a `Π` that is not a function
type, a λ, a `let`) (43 steps). Smallest example, the conclusion of `子蕴相契`,
`(合 (箭 P Q) (箭 Q P))`: the first argument of `合` is an implication.

```text
令卯为若P则Q；
则合于卯与若Q则P。
```

(`P` and `Q` stand here for the two long propositions of the real text.)

**N3 A head that is not a word** (a β-redex) (2 steps, both in `验不推常`):
`((函 ([_ : 数]) 真然) 数零)` is said `令卯为函辰属数，真然；` and then `数零之卯`.

Why a naming step and not a closing particle: a closer (`者`, `也`) for every
nested argument is a bracket under another name, and the text becomes a
transliterated formula. A naming step is the device the Wen 4 grammar already
has for this (`令名为…`, [`wen4_grammar_v1.json`](../../spec/wen4_grammar_v1.json)),
it costs no node, and it keeps every sentence flat: say a quantity, give it a
name, go on. What chains (T5) buy was measured while the rules were being
settled: with chains of one argument only (`参之头`), 57 signatures needed 194
steps; with T5 as it stands, 28 need 108.

Distribution: 159 signatures need none, 11 need one, 3 two, 4 three, 3 four,
and seven need between six and nineteen (`生生总契` needs 19: it restates four
earlier theorems in one conjunction). Of the 90 laws, 27 need at least one
step; of the 79 definitions, none; of the 18 inductive types, one (`子`).

Where the remaining steps come from is plain in the counts: `合`, `非`, `有`,
`同` are ordinary constants in the corpus, so `合 A B` with `A` a clause is an
application with a clause as a non-final argument (N2), and `同 T x y` with `x`
compound is N1. §15 proposes how to say these as the connectives they are.

## 12. What is refused, and with which code

Fail closed: nothing below is repaired, guessed or silently accepted.

| code | refused | tested |
|---|---|---|
| `E-CLS-FOREIGN` | a character outside L1: ASCII, a bracket, `：`, `→` … | yes |
| `E-CLS-QUOTE` | `「」『』` in a signature | yes |
| `E-CLS-UNKNOWN-WORD` | no keyword, registered name, local name or numeral starts here | yes |
| `E-CLS-NUMERAL` | numeral characters that are not a canonical numeral or local name | yes |
| `E-CLS-COLLISION` | printed words that do not lex back as written (§0, step 2) | yes |
| `E-CLS-NAME` | a declared name that is empty or not sayable; a cited item without a sayable name; more names in scope than L4 gives | yes (the first) |
| `E-CLS-SYNTAX` | a word that cannot stand where it stands (expected … found …) | yes |
| `E-CLS-UNBOUND` | a local name that is not in scope | yes |
| `E-CLS-SHADOW` | a binder that reuses a name in scope, repeats a name in its group, or binds a registered name | yes |
| `E-CLS-LEVEL` | something that is not a level where a level is wanted; a sort with two levels | yes |
| `E-CLS-THEN` | `则` without hypotheses before it; a conclusion after hypotheses without `则` | yes |
| `E-CLS-CLOSE` | a slot closed by the wrong stop (C7) | yes |
| `E-CLS-HEAD` | a `之` chain used as the head before `于` | yes |
| `E-CLS-TUPLE` | words joined by `、` that no `之` closes | yes |
| `E-CLS-TAIL` | `与` after an argument that is a clause | yes |
| `E-CLS-DEPTH` | more than 128 nested clauses, terms or levels | yes |
| `E-CLS-NODE` | a node with no classical form (`Fix`), or nodes that are not a well-formed item | yes (`Fix`) |
| `E-CLS-GRAFT` | grafting a signature onto another declaration, kind or universe count | yes |
| `E-CLS-AMBIGUOUS` | a text with two or more derivations over all segmentations (A1), or whose readings could not be counted within the budget | yes |
| `E-CLS-INTERNAL` | the printer contradicted itself, or the two readers disagree (a bug; never seen) | no |

Two things are deliberately **not** errors of form, because the text has one
reading and that reading is simply another statement: an application whose
compound argument was not named (T6), and a wrong but well-formed statement.
Both change the face, and the law then refuses the old proof.

## 13. Five worked renderings

Each text below is pinned character for character in
`the_five_worked_examples_are_pinned`. The `.wenz` source is given for
comparison; its binder names are not on the face, so the classical names are
the printer's (§9).

### 13.1 `闭蕴破证` (agree_refutes_closed_cert)

```text
(出 律 藏 闭蕴破证|agree_refutes_closed_cert [u] (理)
  ([U : (型 u)] [Agree : (箭 U U 理境)] [PropU : (箭 U 理境)]
   [u1 : U] [u2 : U]
   [hAgree : (Agree u1 u2)] [hYes : (PropU u1)] [hNo : (非 (PropU u2))]
   [cert : (箭 U 理境)] [hClosed : ((@ 闭 u) U Agree cert)]) :
  (合 (箭 (全 ([w : U]) (箭 (cert w) (PropU w))) (非 (cert u1)))
      (合 (箭 (全 ([w : U]) (箭 (PropU w) (cert w))) (cert u2))
          (非 (合 (全 ([w : U]) (箭 (PropU w) (cert w)))
                  (全 ([w : U]) (箭 (cert w) (PropU w))))))) := …
```

```text
立律曰闭蕴破证。
设阶甲。
凡乙属甲阶之型，丙属自乙至乙至理境之映，丁属自乙至理境之映，戊、己属乙，
若丙于戊与己且丁于戊且非于丁于己，
凡庚属自乙至理境之映，
若甲阶之闭于乙与丙与庚，
令辛为若凡壬属乙，若庚于壬则丁于壬；则非于庚于戊；
令壬为若凡癸属乙，若丁于癸则庚于癸；则庚于己；
令癸为凡丑属乙，若丁于丑则庚于丑；
则合于辛与合于壬与非于合于癸与凡丑属乙，若庚于丑则丁于丑。
```

What it stresses: data after hypotheses (`庚` comes after the three
hypotheses, in telescope order); a hypothesis inside a hypothesis inside a
naming step (`令辛为若凡壬属乙，若庚于壬则丁于壬；则…；`, where the first `；`
closes the compound hypothesis and the second the step); and a conclusion
`合 A (合 B (非 (合 C D)))` in which `A`, `B`, `C` are clauses in non-final
places (three steps of kind N2) while the nesting of `合`, `合`, `非`, `合` and
the last clause `D` are said in place.

### 13.2 `大极敛` (gfp_fold): a higher-order argument applied inside a hypothesis

```text
(出 律 藏 大极敛|gfp_fold [u] (理)
  ([S : (型 u)] [F : (箭 (箭 S 理境) (箭 S 理境))]
   [hMono : ((@ 单调算子 u) S F)] [x : S] [hfx : (F ((@ 大极 u) S F) x)]) :
  ((@ 大极 u) S F x) := …
```

```text
立律曰大极敛。
设阶甲。
凡乙属甲阶之型，丙属自自乙至理境之映至乙至理境之映，
若甲阶之单调算子于乙与丙，
凡丁属乙，
若丙于乙、丙之甲阶之大极与丁，
则甲阶之大极于乙与丙与丁。
```

`丙` maps predicates to predicates; its type is a function type whose first
domain is a function type (`自自…之映至…之映`). In the last hypothesis `丙` is
applied to a partial application, `(@ 大极 u) S F`, which is the chain
`乙、丙之甲阶之大极`, and to `丁`.

### 13.3 `扩窗分异` (widening_refines_separates): quantifiers nested inside hypotheses

```text
(出 律 藏 扩窗分异|widening_refines_separates [u] (理)
  ([U : (型 u)] [AgreeCoarse : (箭 U U 理境)] [AgreeWide : (箭 U U 理境)]
   [PropU : (箭 U 理境)]
   [hRefines : (全 ([x : U] [y : U]) (箭 (AgreeWide x y) (AgreeCoarse x y)))]
   [u1 : U] [u2 : U]
   [hCoarse : (AgreeCoarse u1 u2)] [hYes : (PropU u1)] [hNo : (非 (PropU u2))]
   [hWide : ((@ 有 (升 u)) (箭 U 理境)
     (函 ([cert : (箭 U 理境)])
       (合 ((@ 闭 u) U AgreeWide cert)
           (全 ([w : U]) (合 (箭 (cert w) (PropU w)) (箭 (PropU w) (cert w)))))))]) :
  (合 (全 ([cert : (箭 U 理境)]) (箭 ((@ 闭 u) U AgreeCoarse cert) ((@ 闭 u) U AgreeWide cert)))
      (合 (非 ((@ 有 (升 u)) (箭 U 理境)
            (函 ([cert : (箭 U 理境)])
              (合 ((@ 闭 u) U AgreeCoarse cert)
                  (全 ([w : U]) (合 (箭 (cert w) (PropU w)) (箭 (PropU w) (cert w))))))))
          (合 (非 (AgreeWide u1 u2))
              ((@ 有 (升 u)) U
                (函 ([x : U]) ((@ 有 (升 u)) U (函 ([y : U]) (合 (AgreeCoarse x y) (非 (AgreeWide x y)))))))))) := …
```

```text
立律曰扩窗分异。
设阶甲。
凡乙属甲阶之型，丙、丁属自乙至乙至理境之映，戊属自乙至理境之映，
若凡己、庚属乙，若丁于己与庚则丙于己与庚；
凡己、庚属乙，
若丙于己与庚且戊于己且非于戊于庚
且升甲阶之有于自乙至理境之映与函辛属自乙至理境之映，合于乙、丁、辛之甲阶之闭与凡壬属乙，令癸为若辛于壬则戊于壬；合于癸与若戊于壬则辛于壬；
令辛为凡壬属自乙至理境之映，若甲阶之闭于乙与丙与壬则甲阶之闭于乙与丁与壬；
令壬为非于升甲阶之有于自乙至理境之映与函癸属自乙至理境之映，合于乙、丙、癸之甲阶之闭与凡丑属乙，令寅为若癸于丑则戊于丑；合于寅与若戊于丑则癸于丑；
则合于辛与合于壬与合于己、庚之丁之非与升甲阶之有于乙与函癸属乙，升甲阶之有于乙与函丑属乙，合于癸、丑之丙与癸、丑之丁之非。
```

This is the stress case, and it shows the limits honestly. It is said, it has
one reading, it reads back to the same face. It is also hard: the fourth
hypothesis is an existential over a predicate whose body is a conjunction
whose second part is a quantified conjunction, and each `有` and `合` is said as
the plain constant it is in the corpus (`升甲阶之有于…与函…`). Two different
`；` stand close together in the long lines (one closing an inner naming step,
one closing the hypothesis). §15 says what would make it read well.

### 13.4 `依次` (sigma_snd): a definition whose type depends on a parameter

```text
(出 用 透 依次|sigma_snd [u v] (理) ([A : (型 u)] [B : (箭 A (型 v))] [p : ((@ 依积 u v) A B)]) :
  (B ((@ 依首 u v) A B p)) := …
```

```text
立定曰依次。
设阶甲、乙。
入丙属甲阶之型，丁属自丙至乙阶之型之映，戊属甲、乙阶之依积于丙与丁，属丁于丙、丁、戊之甲、乙阶之依首。
```

The type after the parameters is `丁` (a family of types) applied to the first
projection of `戊`: a sentence whose one argument is the chain
`丙、丁、戊之甲、乙阶之依首`. Two universe parameters come first in the name
sequence, so the data starts at `丙`.

### 13.5 `量` (OrderedScale): an inductive type with its constructor

```text
(出 体 透 量|OrderedScale 量归|OrderedScale.rec [u] (理) ([V : (型 u)]) : (型 u)
  (构 量立|OrderedScale.mk
    ([zero : V] [plus : (箭 V V V)] [le : (箭 V V 理境)] [unit_one : V]
     [refl_le : (全 ([a : V]) (le a a))]
     [trans_le : (全 ([a : V] [b : V] [c : V]) (箭 (le a b) (le b c) (le a c)))]
     [zero_add : (全 ([a : V]) ((@ 同 (升 u)) V (plus zero a) a))]
     [add_zero : (全 ([a : V]) ((@ 同 (升 u)) V (plus a zero) a))]
     [plus_mono : (全 ([a : V] [b : V] [c : V] [d : V])
       (箭 (le a b) (le c d) (le (plus a c) (plus b d))))]) :
    (量 V)))
```

```text
立型曰量。
设阶甲。
入乙属甲阶之型，属甲阶之型。
其构曰量立，属凡丙属乙，丁属自乙至乙至乙之映，戊属自乙至乙至理境之映，己属乙，
若凡庚属乙，戊于庚与庚；
且凡庚、辛、壬属乙，若戊于庚与辛且戊于辛与壬则戊于庚与壬；
且凡庚属乙，升甲阶之同于乙与丙、庚之丁与庚；
且凡庚属乙，升甲阶之同于乙与庚、丙之丁与庚；
且凡庚、辛、壬、癸属乙，若戊于庚与辛且戊于壬与癸则戊于庚、壬之丁与辛、癸之丁；
则量于乙。
其归曰量归。
```

The four data fields are named (`己`, the unit, is used by no later field and
is named all the same, because it stands inside a telescope). The five law
fields are five hypotheses joined by `；且`, each a quantified clause closed by
`；`. `量于乙` in the constructor is the node `SelfInd` applied to the parameter.

## 14. Results on the native corpus

| | |
|---|---|
| units, items | 13, 187 |
| signatures said | 187 |
| read back to the same `FaceId` and `RootId` | 187 |
| refused | 0 |
| laws / definitions / inductive types | 90 / 79 / 18 |
| signatures with no naming step | 159 |
| signatures with naming steps, steps | 28, 108 (N1 63, N2 43, N3 2) |
| characters of classical text | about 14 700 |
| largest number of local names in scope at once | 20 |
| derivations of each printed text over all segmentations (A1) | exactly 1 (most search steps: 846, `微子涌现宏子`) |
| laws (all 90 are `出 律`) with the same `FaceId` and `RootId` from bracketed Chinese to classical to bracketed English | 90 |
| longest statement | `微子涌现宏子`, 814 characters, 9 naming steps (A.10) |

Every item's status, its number of derivations, its naming steps and its
length are frozen in
[`tests/data/classical_signatures.tsv`](tests/data/classical_signatures.tsv);
the gate `the_round_trip_table_is_frozen` asserts the file and that the list of
items that do not round-trip is empty.

**Across the three skins** (gates `one_law_keeps_its_face_across_the_three_skins`
and `every_law_keeps_its_face_across_the_three_skins`): for each law, the unit is
read from the bracketed Chinese source; the law's signature is printed in this
skin, read back and grafted; the unit so read is printed in the bracketed
English skin and read back. The three sealed units have one `FaceId` and one
`RootId`, for all 90 laws. For `闭蕴破证` the trip goes on: the unit read from
English is committed, its classical text is printed again (identical to the
one printed before the English skin, from a store holding the same units) and
read back to the same face.

The dump of all 187 texts with their status:

```sh
CARGO_BUILD_JOBS=2 RUSTFLAGS='-D warnings' cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-skin --test classical_gates -- --ignored --nocapture dump_every
```

## 15. Not covered, known oddities, and what would come next

**Not covered in this stage.**

* **Bodies.** A law's proof is not said (by the brief). A definition's shown
  body is on the face and is not said either: the harness keeps the bracketed
  body and replaces the signature only. So this stage shows that *statements*
  survive the classical skin; it does not yet show that a whole unit can be
  written in it.
* **Item metadata.** Reach (出 / 内), role beyond the three item forms, the wall
  (理 / 验 / 愿 / 闻 / 运), shown / hidden / posited and the stratum are on the
  face and are not in the text. The harness takes them from the bracketed
  declaration. A header clause is needed (for example `隶验` for a wall, `藏其证`
  for a hidden body); nothing here depends on how it is spelled.
* **`Fix`.** Refused (§8).
* **Author-chosen names and anaphora** (`其`, `此`, zero anaphora). The reader
  accepts only the local names of L4. The hardest open question of
  `ONE-WEN.zh.md` §9 (where between "always refuse a tie" and "guess by
  salience" a controlled classical language should stand) is not touched here.

**Known oddities of the present rules.**

* **Connectives read as constants.** `合于辛与合于壬与非于…` is `辛` and `壬` and
  not …, said as applications of `合` and `非`. It is exact and it is not how a
  classical writer says "and". This is the largest gap between "one reading"
  and "reads well" (§13.3).
* **`自自…之映至…之映`.** A function type whose first domain is a function type
  doubles the opener. It is unambiguous and unlovely; a writer would name the
  inner type (`令丙为自乙至理境之映；`), and the reader already accepts that.
* **An unused binder over a proposition before a sort** says `若乙则理境` for
  the type of a predicate on proofs (probe unit, `依设试`). Rare; the rule that
  gives it (P2) is the one that makes constructors such as `量立` read well.
* **Two `；` side by side** when a naming step ends inside a compound
  hypothesis (§13.3). One reading, but the eye cannot tell them apart.
* **`子` is passed over** in the name sequence (§9), so `癸` is followed by `丑`.
* **Nested levels** such as `大大甲与甲与大甲与甲` (`微子涌现宏子`) are prefix
  notation and read as such.
* **The name sequence shifts** when a registered name equal to a local name is
  added to the table: printed text is not stable across such an addition
  (faces are, since names are not on them). Seen in stage 1: `闭蕴破证`
  printed against the whole corpus uses `丑` where, printed against the units
  up to its own, it uses `子`, because the type `子` is registered only by the
  later unit C2-HORIZON. Each text reads back against its own lexicon; the
  `子` text does not read against the whole corpus (there `子` is the type).
  So a classical text belongs with the set of names it was printed against.
  A fix would be to reserve every spelling of L4 from registration, or to
  print a unit against the names of the units before it only; neither is done
  here.

**Proposals, in order of what they would buy.**

1. **A notation table beside the name table** (outside the face, like names):
   it would say that the item named `合` is written `且` between two clauses,
   `非` before one, `有` as `有甲属T使…`, `同` as `…同…` with its type and level
   said once. On this corpus that removes most of the 43 steps of kind N2 and
   turns §13.3 into sentences. It needs its own rules for where such a
   connective's clauses end, which is the delicate part and is why it is not in
   stage 0.
2. **The header for metadata**, so that a classical item carries its whole
   face.
3. **Bodies of definitions**, then proof bodies, on the same clause grammar
   (`谓…`), with hypotheses referred to by ordinal.
4. **Names from binder sites**, so that a writer can say `凡轨属…` and the
   lexer learns `轨` there.

## 16. Running the gates

```sh
CARGO_BUILD_JOBS=2 RUSTFLAGS='-D warnings' cargo test --manifest-path wen/Cargo.toml -p daoli-wen-skin
```

Regenerating what is frozen, deliberately, after a change of the grammar or
of the printer's choices:

```sh
CLASSICAL_FREEZE=1 cargo test --manifest-path wen/Cargo.toml -p daoli-wen-skin \
  --test classical_gates the_round_trip_table_is_frozen
cargo test --manifest-path wen/Cargo.toml -p daoli-wen-skin --test classical_gates \
  -- --ignored --nocapture print_the_appendix
```

## Appendix: ten laws as the printer gives them

These are the classical texts of ten laws, short and long, from the three
files of the native corpus, printed from the checked nodes against the whole
corpus and pasted without any change: the gate
`the_appendix_shows_what_the_printer_prints` compares every block below with
the printer's output, character for character. They are here so that a reader
can judge whether this is classical Chinese; nothing has been polished. The
heading gives the English name of the side table, the file and the length
(white space not counted).


`tests/classical_gates.rs` holds the corpus loader, the round-trip harness and
the pinned texts; `tests/skin_gates.rs` (the bracketed skins) is untouched.
### A.1 `空消命` (false_elim_prop, `00_c0_bootstrap.wenz`, 19 characters)

```text
立律曰空消命。
凡甲属理境，
若空，
则甲。
```

### A.2 `加继右` (add_succ_right, `00_c0_bootstrap.wenz`, 46 characters)

```text
立律曰加继右。
凡甲、乙属数，
令丙为数加于甲与乙之数继；
一阶之同于数与丙与甲、乙之数加之数继。
```

### A.3 `量加保序` (scale_add_le_add, `00_c0_bootstrap.wenz`, 107 characters)

```text
立律曰量加保序。
设阶甲。
凡乙属甲阶之型，丙属甲阶之量于乙，丁、戊、己、庚属乙，
若甲阶之量序于乙与丙与丁与戊且甲阶之量序于乙与丙与己与庚，
则甲阶之量序于乙与丙与乙、丙、丁、己之甲阶之量益与乙、丙、戊、庚之甲阶之量益。
```

### A.4 `大极展` (gfp_unfold, `00_c0_bootstrap.wenz`, 83 characters)

```text
立律曰大极展。
设阶甲。
凡乙属甲阶之型，丙属自自乙至理境之映至乙至理境之映，
若甲阶之单调算子于乙与丙，
凡丁属乙，
若甲阶之大极于乙与丙与丁，
则丙于乙、丙之甲阶之大极与丁。
```

### A.5 `五值交闭` (h5_sub_closed_meet, `01_c1_four_laws.wenz`, 44 characters)

```text
立律曰五值交闭。
凡甲、乙属五值海廷，
若四子集于甲且四子集于乙，
则四子集于甲、乙之五值合。
```

### A.6 `展隙` (lawvere_gap_unsaid, `01_c1_four_laws.wenz`, 123 characters)

```text
立律曰展隙。
设阶甲、乙。
凡丙属甲阶之型，丁属乙阶之型，戊属自丁至丁至理境之映，己属自丁至丁之映，
若凡庚属丁，非于戊于庚与庚之己；
凡庚属自丙至丙至丁之映，
非于升甲阶之有于丙与函辛属丙，凡壬属丙，戊于辛、壬之庚与丙、丁、己、庚、壬之甲、乙阶之展隙算。
```

### A.7 `独不推义` (param_indep_not_entails, `01_c1_four_laws.wenz`, 183 characters)

```text
立律曰独不推义。
设阶甲、乙。
凡丙属甲阶之型，丁属乙阶之型，戊属自丙至丁至理境之映，
若甲、乙阶之参无关于丙与丁与戊，
凡己属自丁至理境之映，庚属丁，
若非于己于庚，
凡辛属丙，壬属丁，
若戊于辛与壬，
令癸为非于凡丑属丙，寅属丁，若戊于丑与寅则己于寅；
令丑为零、零阶之参无关于然否与然否与函寅、卯属然否，真；
则合于癸与合于丑与非于凡寅、卯属然否，若真则一阶之同于然否与卯与真然。
```

### A.8 `幂大于己` (lt_pow2, `02_c2_emergence_and_genesis.wenz`, 26 characters)

```text
立律曰幂大于己。
凡甲属数，
不逾于甲之数继与甲之二幂。
```

### A.9 `焦蕴自反` (focus_fiber_refl, `02_c2_emergence_and_genesis.wenz`, 95 characters)

```text
立律曰焦蕴自反。
设阶甲、乙、丙。
凡丁属甲阶之型，戊属乙阶之型，己属丙阶之型，庚属甲、乙、丙阶之切片族于丁与戊与己，辛属乙阶之列表于戊，壬属丁，
甲、乙、丙阶之焦蕴于丁与戊与己与庚与辛与壬与壬。
```

### A.10 `微子涌现宏子` (micro_zi_composes_to_macro_zi, `02_c2_emergence_and_genesis.wenz`, 814 characters)

```text
立律曰微子涌现宏子。
设阶甲。
凡乙、丙、丁、戊、己、庚、辛、壬属甲阶之型，癸属甲、甲、甲、甲阶之子于乙与丙与丁与戊，丑属甲、甲、甲、甲阶之子于己与庚与辛与壬，
令寅为大甲与甲、大甲与甲、大甲与甲、大甲与甲阶之子于乙、己之甲、甲阶之积与丙、庚之甲、甲阶之积与丁、辛之甲、甲阶之积与戊、壬之甲、甲阶之积；
升大大甲与甲与大大甲与甲与大大甲与甲与大甲与甲阶之有于寅与函卯属寅，令辰为大甲与甲、大甲与甲、大甲与甲、大甲与甲阶之子境于乙、己之甲、甲阶之积与丙、庚之甲、甲阶之积与丁、辛之甲、甲阶之积与戊、壬之甲、甲阶之积与卯；令巳为升大甲与甲阶之同于自甲、甲阶之积于乙与己至甲、甲阶之积于丙与庚之映与辰与函午属甲、甲阶之积于乙与己，令未为甲、甲、甲、甲阶之子境于乙与丙与丁与戊与癸与乙、己、午之甲、甲阶之积首；甲、甲阶之积立于丙与庚与未与甲、甲、甲、甲阶之子境于己与庚与辛与壬与丑与乙、己、午之甲、甲阶之积次；令午为大甲与甲、大甲与甲、大甲与甲、大甲与甲阶之子储于乙、己之甲、甲阶之积与丙、庚之甲、甲阶之积与丁、辛之甲、甲阶之积与戊、壬之甲、甲阶之积与卯；令未为升大甲与甲阶之同于自甲、甲阶之积于乙与己至甲、甲阶之积于戊与壬之映与午与函申属甲、甲阶之积于乙与己，令酉为甲、甲、甲、甲阶之子储于乙与丙与丁与戊与癸与乙、己、申之甲、甲阶之积首；甲、甲阶之积立于戊与壬与酉与甲、甲、甲、甲阶之子储于己与庚与辛与壬与丑与乙、己、申之甲、甲阶之积次；令申为大甲与甲、大甲与甲、大甲与甲、大甲与甲阶之子守于乙、己之甲、甲阶之积与丙、庚之甲、甲阶之积与丁、辛之甲、甲阶之积与戊、壬之甲、甲阶之积与卯；合于巳与合于未与升大甲与甲阶之同于自甲、甲阶之积于乙与己至理境之映与申与函酉属甲、甲阶之积于乙与己，令戌为甲、甲、甲、甲阶之子守于乙与丙与丁与戊与癸与乙、己、酉之甲、甲阶之积首；合于戌与甲、甲、甲、甲阶之子守于己与庚与辛与壬与丑与乙、己、酉之甲、甲阶之积次。
```
