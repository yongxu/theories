# 草案是否太二元、主体性太强；还有哪些可能

> 2026-12-12，独立读者报告，原样保存。读者：Claude Fable 子代理（只读，25 次工具调用）。被审的是 [`../CAUSAL-OBJECT-2026-12-12.zh.md`](../CAUSAL-OBJECT-2026-12-12.zh.md)。

---

**Legend:** [R] = read in the named file; [I] = my inference; "not found" = not found in what was read.

## Verdicts

1. **Where the dualism sits.** Formulation A is dualist by construction: owner, policy apart from state, an outside hand, environment as opponent. B removes the owner and the outside hand, which is the best move on the page. Three splits survive in the data A and B share, and one returns in §4:
   - parts `I` with their own states are given before any event;
   - every event is typed into a read side and a write side;
   - lines come with "谁的线" already attached;
   - §4's "一族局部的做法" is A's strategy profile under another name.

   The talk of "谁有行动权 / 谁有权决定" entered from the Astra review (`readers/05` lines 17, 49, 53, 81 [R]) and fuses four different things: bearer, reader, controller, standing.

2. **Is it a problem?** Yes against Ren's ground, for A and for the given parts. Yes as science in one specific way: a self that is a fixed set of carriers under a fixed owner map cannot form, dissolve, move its boundary, or persist while its carriers change. The project's central pathology is also a loop nobody owns. But deleting agency loses what `THEWAY.md` commits to. What THEWAY needs is bearers and plural lines, not choosers, so an actor-first object serves it worse than it appears to. Agency belongs in three places: control is derived and graded; the first-person "what should we do" is a reading from inside a 子 (the library's `临`); standing is a declared stance under `独 ⊭`.

3. **Other possibilities.** Six are below. The three strongest are open relational systems glued along boundaries, an event/net ontology, and organisational closure (the existing operator applied to regions instead of states). The first two are already partly in `formal/Dao`; the third is in the archive and not found in `formal/Dao`.

4. **Comparison.** No candidate wins all six of Ren's demands. A wins only "what to do". The field view fails "who bears a cost". B plus closure-on-regions covers the most.

5. **Recommendation.** Take B as ground with parts demoted to a chart: one web of joint happenings; the unit of analysis is a cut with both sides of the same type; the operator is used a second time, on regions. Keep A as the chart at a standpoint. Ren's worry is right about A and the vocabulary, and half right about B. It would be misplaced if it were taken to remove direction (irreversibility), plural lines, or the standpoint reading.

## 1. Splits taken as given

All rows are [R] from `CAUSAL-OBJECT-2026-12-12.zh.md`; the status column is [I].

| # | Split | Where | In A | In B |
|---|---|---|---|---|
| 1 | Parts before relations: `I`, `S_i`, whole = admissible combinations | §1.1 | kept | **hidden**: "子的边界不是给定的" ranges only over unions `J ⊆ I` of atoms whose own boundaries are given |
| 2 | Read side / write side; `step_e` a function of the read set | §1.2 | kept | kept: the handshake is symmetric in participation, not in footprint |
| 3 | Cause as an arrow between two parts; return as a derived cycle | §1.3 | kept | kept; it also flattens a many-party event into pairs |
| 4 | Lines with "谁的线" | §1.5 | kept | kept: which coordinates a line depends on is derivable, whose concern it is is not, and the draft does not separate them |
| 5 | Each part a knower with full recall | §1.6 | kept | kept: harmless as a reading, but assumes a part keeps its identity through time |
| 6 | Owner of each event | §2 | given | **removed** |
| 7 | Policy apart from state | §2 | given | removed in §3, **returns** in §4 rows 期限 and 和 |
| 8 | Intervention as a write from outside | §2 | given | **removed** (composition) |
| 9 | Environment as adversary or distribution | §2 | given | **hidden** as "容许的环境", "合进任何环境", "边界事件的某个约定": an unnamed other is quantified over |
| 10 | Who adds a part or event (展) | §4 | n/a | passive voice; the 生成 row faces it, but §1's fixed `I` cannot express it |
| 11 | The describer who picks `I`, `E`, the lines | throughout | kept | kept; unavoidable in any formalism |
| 12 | §0's question "什么作用于什么" | §0 | subject–verb–object grammar before any data | same |

**In the library** (docstrings and definitions [R]):
- `Unfolding.Process.step : State → Action → State → Prop` is a relation with a label and no owner. `productProcess` synchronises on shared labels. So the library's ground is already B-like.
- `Unit.Triple` takes window and guard as supplied fields. On the window, B (derived from footprints) is less external than today's centre; on the guard it is the same.
- `SurgicalIntervention.override` / `doStep` replace a mechanism with no intervener in the model.
- `Analysis.Synthesis` (`ObsPolicy`, `WinningBelief`) is one controller against every successor.
- Two modules already do the monist thing. `ScaleUnit.LinSection` puts the rehearsing standpoint inside a host 子, bounded by its headroom. `IntersubjectiveField.nodeDeterminedByIncidentSlices` derives nodes from slices.

**Precedent.** On 12-09 Ren asked whether "人类主权表征" and `non_sovereign_mirror` showed "向西方二元论回归的趋势", adding "但同时它又不完全是问题". The fix recorded in the archived om1 file replaced the sovereignty metaphor "preserving real asymmetries in consequence, access, and consent" [R, AI-written context there]. "Who has the right to act" is the same slide.

## 2. Is it a problem?

**(a) Against Ren's ground: yes.** The earlier slides and their corrections [R, archived conversation files]:
- **10-06:** "西方的二元叙事…它可能是一个你的自然attractor…我们是一元的，relational的". The AI note lists the splits that return as framing: system/environment, observer/world, agent/mechanism, inside/outside.
- **10-06** (`generated-i-and-owner-independent-ethics`): "'I' arise from the generative model, not another way around. and good/evil does not depend on 'I', subject/object"; then "the notion of self needs to arise within the generative model". This is the most direct hit on `owner(e)`.
- **10-08:** "我们首先考虑一元，关系的本体"; the executing note says to reconstruct a question that presupposes independent entities before working on it.
- **12-02:** "to not see things as separate from something else and it has to have its own model".
- **12-03:** "边界本身就来自于cognitive model…就像跳舞一样". Row 1 above contradicts this.
- **12-09:** "k并不在四律之外…fiber自组织成了更大的fiber".
- **12-11:** "状态和变化跟波和粒子一样，也都是它的切面". Row 1 puts states first.

The archive's Chinese-sources study names four non-relational layers: a prior ground, a pre-given nature, a will or single centre, contest and hierarchy [R]. A carries the third (owner with policy) and fourth (adversary). B's given parts are a mild form of the second.

**(b) As science: a specific problem, not a general one.** A primitive agent does not stop one saying "nobody chose this"; game theory says it as a bad equilibrium. What it cannot say [I]:
- **A chooser forming or dissolving.** The player set is exogenous. Major transitions, mergers, capture of a regulator and "fiber 自组织成了更大的 fiber" are changes of the player set.
- **A self that outlasts its carriers.** Ren's 10-08 target sentence ends "across changes in its particular carriers" [R, via reader 03]. `J ⊆ I` makes a 子 a set of carriers. A cell lineage, an institution or a meme is a pattern, not a set.
- **The meta-attractor itself.** THE-PICTURE item 9 reads "选择的回路本身封上了" [R]. An owner field forces the loop to be attributed to someone's policy or to "environment", when the phenomenon is that neither applies.
- **Graded cases.** Is a model in a loop with its user the owner of a token? A field needs a yes or no.
- **Contest as default.** An adversarial environment makes mutual support a special case of worst-case control.

**(c) The other side: what removing agency loses.**
- `THEWAY.md` commits to "看清谁在承担不可逆的代价", to "non-domination and individual human agency", and to judgment "in human hands" [R]. A pure flow with conserved totals cannot see reserves going from (1,1) to (2,0) (THE-PICTURE correction 8 [R]). Monism without plural lines becomes 同.
- The archive's method chapter (AI-written, adopted): "Nonduality erases no difference in… access, control, consent or consequence", and no administrator is entitled to speak for everything [R, `08-METHOD.md` §1]. The same chapter warns that a struck word returns with the same grammar, and that calling an objection "dualist" does not answer it.
- "What should we do" is asked from somewhere. Ren's own six phrases include "有 situational awareness".

**But "agency" bundles four things** [I], and THEWAY needs the first and fourth, not the third:

| Sense | What it is | Status |
|---|---|---|
| Bearer | where an irreversible loss lands: a 子 whose body is exited | derived; need not act at all (THEWAY's "distant, weak, or unrepresented") |
| Reader | what differences reach here | derived (indistinguishability) |
| Controller | whose state settles which continuation occurs | derived and graded |
| Standing | whose lines count | not derivable (`独 ⊭`); declared, plural, possibly jointly empty |

An ontology built on owners leaves voiceless bearers without a place: they own no event.

**How B can say consent and domination without an owner field** (sketch, [I], unchecked):
- Control of region `J` over event `e`: how far `e`'s enabling depends on `J`'s state.
- Consent: `J` is written by `e` and `e`'s enabling depends on `J`.
- Imposition: `J` is written and cannot refuse.
- Domination: `K` can drive `J` out of `J`'s body whatever `J` does, with no return path from `J` to `K`'s body inside the deadline.

This is the answer the draft's §6.1 says is missing.

**Placement.** A is what B looks like from inside one 子: "my events" are those my state settles, "environment" is the rest, "policy" is how my state depends on my history. `LinSection` is the library's precedent for exactly this.

## 3. Other possibilities

Roles are given as cause / reading / holding / composing / opening. Existence claims: `formal/Dao` by grep and docstring [R]; archive by records and chapters [R], Lean not opened.

**3.1 Symmetric open systems glued along boundaries** (behaviours as relations, handshake, cospans, wiring, assume–guarantee).
- **Object:** a relation over interface variables with no inputs or outputs designated.
- **Roles:**
  - cause: derived, as which variables are free and which determined in a given interconnection; intervention is composition;
  - reading: hiding variables;
  - holding: the greatest sub-behaviour inside a guard under a class of contexts (the same operator);
  - composing: native and associative;
  - opening: un-hiding or refining an interface.
- **Easy:** boundaries move by re-bracketing, which is a theorem-level form of "边界来自 cognitive model"; either side of a cut is the other's environment.
- **Hard:** irreversibility and ledgers must be added; compositional safety is the known hard part.
- **Exists:** in main, `Process`, `productProcess`, `MacroUnit.FramedWeb`. In the archive, `Becoming.OpenComposition` (`OpenComponent`, `compose`, `hide`, `composeAssocEquiv`, `hidden_coupling_interchange_failure`, `widen_interface_heals_blindness`); `OpenComponent` not found in `formal/Dao`.

**3.2 Pure event ontologies** (event structures, causal sets, Petri nets, traces).
- **Object:** happenings with dependence, independence and conflict. A state is a cut (a configuration); a thing is a recurring thread.
- **Roles:**
  - cause: the partial order;
  - reading: a past cone;
  - holding: a trap (once marked, stays marked), with a siphon (once empty, stays empty) as the irreversible drain;
  - composing: gluing nets on shared places or transitions;
  - opening: refining one event into a sub-net (展), with the collapse of a sub-net into one event as 成.
- **Easy:** concurrency without a global clock; the ledger is native (tokens); places and transitions are dual, which matches Ren's 12-11 "状态和变化…都是它的切面". It also settles the draft's §6.2: the cyclic footprint graph is the net, the acyclic causality is its unfolding [I, standard theory].
- **Hard:** "who" must be reconstructed; windows are less standard.
- **Exists:** in main, `CausalPosetAndFeedback` (`CausalEventNet`, `PastCone`, `ConeLocalReadout`, `spacelikeDisjointFootprintsCommute`), unconnected to `Unit` [I]. In the archive, `Becoming.ReorderingGrowth` (exchanges of a stretch as a causal set).

**3.3 Boundary-first** (Markov blankets, autopoiesis, enactive closure, chemical organisation theory, autocatalytic sets).
- **Object:** a production network; a self is a set that is closed and self-maintaining. That is a greatest fixed point over sets of parts, so the boundary is the operator's output, not its input.
- **Roles:**
  - cause: production;
  - reading: the blanket, i.e. the parts through which inside and outside read each other;
  - holding: organisational closure;
  - composing: the organisation generated by a union;
  - opening: a new species or reaction changes the lattice of organisations.
- **Easy:** selves that form, dissolve and nest; cancer as a sub-organisation whose closure breaks the host's; identity across carrier turnover.
- **Hard:** blindness and deadlines are not native; "the organism's own norm" tends to slip past `独 ⊭`; blankets are model-relative.
- **Exists:** in the archive, `Becoming.Boundary rel f region` (least boundary = closure, greatest = whole, "which boundaries a formation has depends on the relation followed", `Boundary.only_whole`), `WithinFeeding`, `BoundaryInvariant ↔ StandpointInvariant`, `Becoming.BlanketCouplings` (a blanket "given with them by those readings rather than placed between two given first"). None found in `formal/Dao`. Main has `Triple.body` on states only.

**3.4 Field or flow** (no parts; conserved currents; parts as persistent patterns).
- **Roles:**
  - cause: propagation;
  - reading: coarse-graining;
  - holding: a stable pattern or basin;
  - composing: interaction of patterns (non-linear, hard);
  - opening: symmetry breaking, a new order parameter.
- **Easy:** turbulence, runaway loops, ledgers, scale; Ren's 波/粒.
- **Hard:** individuation. It fails the (1,1)→(2,0) test unless plural lines are imposed from outside, and it carries the totalising risk.
- **Exists:** `Composition.ReservePool`, `LivingUnit`'s pooled store, `Analysis.Dynamics`; archive `Flow`, `Web`.

**3.5 Mutual-arising sources: the structure each suggests.** Passage readings from the archived `CHINESE-SOURCES-AND-BECOMING.md` [R].
- **缘起:** a support relation read in the necessary direction only (`Web.Dependent`, `coextinct`). The archive marks the sufficient direction as 定域, not given. Entities are identified by how they relate (`identifiesAlike_iff`; names are descriptions). The suggestion: give no `S_i`; a part is a class under relational indiscernibility, which is the existing operator with "looks alike". 中论's "定有则著常，定无则著断" places 子 between primitive part and no part: real, and relative to a relation.
- **感应** (程颐: "所应复为感"): the unit is a loop with gain and delay (`LoopReturn.loop_kept`; main `IntGainFeedback`). An arrow is a loop cut at a boundary. This inverts the draft's §1.3.
- **阴阳** as two sides of one split (Ren 12-11, memory note [R]) and 乾坤并建 "时无先后，权无主辅" (`waxWane_complement`): take the cut as the unit and prove statements with a mirror for the complement. A breaks the mirror; B's "再合上一个部分" keeps it.
- **体用一源:** the archive reads it as law and its run not being two (`exists_law_iff`, `World.unity`). Formally a state is its behaviour (coalgebra). Alternatively things are the idempotents of the one process: a 子 is a process that reproduces itself, and splitting idempotents yields objects from arrows [I, my proposal; no such formulation found].
- **华严六相:** `whole_not_in_pairs`, a relation held by the whole and by no pair. Keep the events (hyperedges) as the causal structure, not the pairwise digraph.
- 即体即用 as a phrase: zero hits in the archive paths searched.

**3.6 Other serious candidates** [I].
- **Bigraphs or name-passing calculi:** a nesting graph plus a link graph, with rewriting of both. This gives "system, system above, subsystems" and moving boundaries natively. Heavy to formalise.
- **Sheaf or contextual view:** contexts are a cover, not minds; local sections that agree on overlaps and admit no global section are "和非归一，异非相离" as structure. Main has `HorizonAtlas` and `twistHolonomyRefutesGlobalSection`.

## 4. Comparison

Judgements are [I].

| | One causal dynamics | Self-undermining vs emergence-supporting | System / above / sub | Good and bad in context | Wisdom | Who bears a cost |
|---|---|---|---|---|---|---|
| **A** | two kinds (plant, chooser) plus an outside | bad equilibria yes; new choosers no | coalitions only | yes, per owner | best: a policy is an answer to "what to do" | owners only; voiceless bearers missing |
| **B** | yes | loop rows of §4 (unproven); fixed `I` blocks emergence | two levels (`I`, subsets) | yes, plural lines; standing unstated | unstated; borrows A's words | sayable (§2c sketch), not yet written |
| **3.1 open relational** | yes | interchange failure native; emergence only under premises | native, movable | native (contracts) | needs a standpoint reading | at interfaces, if lines sit on components |
| **3.2 event/net** | strongest | traps and siphons native | by refinement (成/展) | local configurations | weak | weak until loci are reconstructed |
| **3.3 closure** | yes | its native question | lattice of organisations | relative to inflow | weak; norm-smuggling risk | natural: the organisation whose closure fails |
| **3.4 field** | yes | yes | by coarse-graining | weak | none | fails |

## 5. Recommendation

**Ground.** One web of joint happenings (B's events, kept as hyperedges, with a ledger). `I` is a chart, not an ontology. Any claim about "the system" should be stated for an arbitrary cut and shown stable under refining or merging the chart; otherwise it should say which cut it depends on. The archive's `StandpointInvariant` and main's `alphaRepresentationInvariance` are the existing models of such a test. The unit of analysis is a cut with both sides of one type.

**Derived on top.**
- Window: from footprints, as the draft already does.
- Self: the existing operator applied to regions (closure and self-maintenance), so that 子 is found, not indexed.
- Loops before arrows.
- Control, consent and domination as in §2c.
- Intervention as composition.
- A as the chart at a standpoint (`临`), used for deliberation.

**Declared, not derived.** Whose lines count stays in `THEWAY.md`. The mathematics only reports whether the stated lines are jointly holdable, including the answer "empty".

**A practical instrument.** The archive's dependency map kept a table of each split used, marked Derived or Supplied, with what would close it [R, §8 of `PROCESS-LAW-ENTRY-DEPENDENCY-MAP.md`]. The table in §1 above is that table for this draft; keeping it attached to the draft would make the monism checkable instead of declared.

**One sentence.** 只有一场相互牵连的发生；其中不断重生自身条件的型是子；一处的差别经哪些发生、多快、以何代价到得了另一处，是因果、知与控；己与彼、读与被读、选与被选，都是这场发生自己守得住或守不住的切法，须证而不预设。

**Where Ren's worry is misplaced.**
- The page already prefers B, so "太二元" applies fully to A, to §1.1, to §4's wording and to the rights talk, not to B's core move.
- Direction is not the dualism. Irreversibility is real and THEWAY rests on it; the residue is typing the two ends of an arrow as different kinds.
- Strong subjectivity is not wrong in itself. Wisdom and situational awareness are standpoint notions; the error is making the standpoint a primitive.

## Files

- `<repo-root>/docs/design/direction-review/CAUSAL-OBJECT-2026-12-12.zh.md`
- `<repo-root>/docs/design/direction-review/THE-PICTURE-2026-12-12.zh.md`
- `<repo-root>/docs/design/direction-review/readers/03-rens-own-words.fable.md`
- `<repo-root>/docs/design/direction-review/readers/05-review-of-the-picture.astra.md`
- `<repo-root>/docs/ONTOLOGY-100.zh.md`
- `<repo-root>/THEWAY.md`
- `<repo-root>/formal/Dao/Core/` : `Unit.lean`, `Unfolding.lean`, `ScaleUnit.lean`, `MacroUnit.lean`, `SurgicalIntervention.lean`, `IntersubjectiveField.lean`, `CausalPosetAndFeedback.lean`
- `<repo-root>/formal/Dao/Analysis/Synthesis.lean`
- Archive (`git -c core.fsmonitor=false show archive/v1-final:<path>`):
  - `sources/15-codex-theory-conversations/2026-10-06-no-narrative-no-dualist-attractor.md`
  - `sources/15-codex-theory-conversations/2026-10-06-generated-i-and-owner-independent-ethics.md`
  - `sources/15-codex-theory-conversations/2026-10-06-project-wide-nondual-method.md`
  - `sources/15-codex-theory-conversations/2026-10-08-monist-relational-ontology-first.md`
  - `sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md`
  - `sources/15-codex-theory-conversations/2026-12-03-interconnectedness-non-self-dance-and-shengsheng.md`
  - `sources/15-codex-theory-conversations/2026-12-09-om1-unified-living-seed-and-mirror.md`
  - `theories/becoming/chapters/08-METHOD.md` (§1)
  - `theories/becoming/chapters/01-ROOT.md` (boundaries)
  - `theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md`
  - `theories/becoming/topics/INTERCONNECTED-BECOMING.zh.md`
  - `theories/becoming/results/records/open-interface-composition-and-replacement.md`
  - `theories/becoming/results/records/reorderings-as-courses-of-growth.md`
  - `theories/becoming/results/records/a-formations-couplings-as-its-blanket.md`
  - `_process/research/2026-10-05-generative-foundation-review/history/root-foundation/PROCESS-LAW-ENTRY-DEPENDENCY-MAP.md` (§8)

**Not read:** the archived Lean sources themselves, `BUDDHIST-THOUGHT.md`, the crosswalk files, and `FORMAL-SHAPE` beyond a grep. No builds or tests were run.
