# The theorem stock: how it is handled, how it stands, and what to do next

*Survey of 29 November 2026, written for Ren. Read-only: nothing in the repository was edited, built or run. Four Opus readers did the reading and the scripted counts; the briefs, the checks of their load-bearing claims and the judgements below are this session's. Scripts are in `scripts/` beside this page.*

*How far each statement has been seen: **counted** = computed by a script from the receipt, the proof-use print or the sources; **read** = a reader opened the file; **estimated** = a judgement from a 20-module sample. The receipt is `becoming-verification.json` of 28 November (`20261128T235219`).*

## 1. The answer in short

1. **Every theorem is checked and almost every theorem is filed.** 25,474 theorems sit under current receipts on one toolchain (22,829 core, none with an axiom; 2,645 periphery, standard Mathlib axioms or none). Records name 18,332 of the 22,829 core theorems.
2. **Nothing in the machinery decides whether a theorem is needed.** Every layer above the receipt counts names and keys. The theorem count has risen on every receipt since 9 October and has never fallen; the compression waves so far moved code and kept its size.
3. **The kernel is beside the stock, not under it.** By proof term, 151 theorems outside the five `Becoming.Kernel.*` files reach one of their theorems. What the 22K actually stand on is `Prelude`, `Frame`, `Grammar`/`GrammarLaws`, `GenerativeCore`, `Flow`, `Population` and `Recurrence`; the last three are outside the kernel layer and `KERNEL.md` names none of their laws.
4. **About a third of the stock is law.** Estimated from a 20-module reading: 25–35% laws with real premises, 45–55% supporting work (witness worlds that show a premise is needed, and arithmetic the no-axiom rule forces us to re-prove), 15–25% restatement that a general law already gives. Confidence in the shape is moderate; in the percentages, low.
5. **Contact with tests is thin.** 130 theorems (0.5%) are named by a test binding; 3,173 (12.5%) sit behind a record that a bound test or dynamic reaches.

The strategy that follows from this: stop growing the ledger, measure joins instead of totals, put the laws the stock really stands on into the kernel layer (and the anchors under them), and sort the ledger module by module into law, witness, library and restatement.

## 2. The stock (counted)

| What | Figure |
|---|---|
| Core package | 474 modules, 22,829 theorems, 32,560 declarations, every axiom list empty |
| Periphery | 26 packages, 77 modules, 2,645 theorems; all 26 receipts pass and every source byte matches |
| Receipted in all | 25,474 theorems, no shared names |
| Repo-wide text count | 2,334 `.lean` paths, 37,275 theorem occurrences in working sources; 1,138 files are development attempts kept as history |
| Size of a module | median 34 theorems; 42 modules hold 100 or more (6,959 theorems); largest `Optimum` 509, `Weightings` 387, `OneStep` 301 |
| Size of a proof | median 3 lines; 27% one line, 87% ten lines or fewer, 357 proofs over 30 lines |

**Growth.** 164 theorems on 9 Oct, 9,541 on 18 Oct, 14,485 on 24 Oct, 19,032 on 2 Nov, 20,363 on 21 Nov, 22,829 on 28 Nov. About 3,000 a week in October, about 500 a week in mid-November, then 2,000 in the last week.

## 3. How we deal with them today

| Mechanism | What it gives | What it cannot tell |
|---|---|---|
| Core receipt (`check_becoming.py`) | compile, axiom list per declaration, source hashes | whether a theorem is needed or a copy |
| Periphery receipts (`check_periphery.py`) | the same for 26 packages | — |
| Records (622; 591 recorded-checked) | claim, premises, scope, hash drift; name 18,332 core theorems | "a pass does not establish … substantive premise warrant" (its README) |
| Proof-use print (`proof_uses.py`) | theorem → theorems its proof term uses; 23,727 rows, 41,561 edges | uses through a definition leave no edge |
| `THEOREM-CONNECTIVITY.json` (recomputed 29 Nov) | every theorem classed by base family; 4,062 "apart", 2,012 apart roots (931 model witnesses), 288 pure forwarders | computed, and **no plan or board row acts on it** |
| K1–K7 completion check | premises, unity, enclosure for about 176 central declarations | the other ~22,650 theorems |
| Atlas, JOINS, shared laws | 254 dynamics, 3,393 theorems named, what does not join | "a join counted is a key matched, not a correspondence checked" |
| Board Rule 9, AGENTS Rule 4 | "generalize below, not beside"; spine apart from ledger | not checked by any tool; no field counts twins or parallel proofs |

**What compression has done so far (read, from commits and pages).**

- ECW1–4 (27–28 Nov): removed 56 declarations, restored 35 as real endpoint results, net 21; moved 133 declarations into new `*Core`/`*Bridges` modules. Theorem count over the same days: 22,636 → 22,829.
- The eleven "Tier A" folds into Core Kernel I kept all 262 public signatures; the full review found several are "the identical statement moved", with 49 same-named twins left.
- `FLAGSHIP-SPINE-SPEC.json` is on the 27 Nov receipt (448 modules, 22,711 theorems) and does not contain `Becoming.Kernel.*`. Its Wave 2 landed one item of 21; 13 named targets are untouched. The premise-normalization plan was a dry run and was never applied.
- DIRECTION priority 2 ("continue Rule 9 folding of the Extended Ledger") has no owner on any page.
- Rows RA and KJ (the kernel sessions) add real joins: RA re-proves 12 modules through anchor laws, compiled on its branch; KJ has six joins frozen and unbuilt.

## 4. What the stock is

### 4.1 What it stands on (counted, by proof term)

Reach = non-kernel theorems whose proof, through other theorems, uses a theorem of that module.

| Module | Reach | In the kernel layer? | Named in `KERNEL.md`? |
|---|---:|---|---|
| `Prelude` (arithmetic and lists, in place of Mathlib and `omega`) | ~10,000 | yes | as a helper |
| `Flow` (`total_*` algebra, `Balances`) | 2,965 | **no** | no |
| `Population` | 1,818 | **no** | no |
| `GrammarLaws` | 1,733 | yes | — |
| `Frame` (`Run`, `Reach`, `Invariant`, `WithinClosure`) | 1,575 | yes | `Reach`, `Invariant`, `WithinClosure` not mentioned |
| `GenerativeCore` (`Trace`) | 1,157 | yes | — |
| `Grammar` | 1,015 | yes | — |
| `Recurrence` (`orbit`) | 757 | **no** | no |
| `Viability` | 282 | yes | yes |
| `Kernel.Modal` | 90 | yes | yes |
| `Kernel.Diagonal` | 36 | yes | yes |
| `Kernel.FiniteCounting` | 15 | yes | yes |
| `Kernel.DissipativeOpen`, `Kernel.Enriched` | 0 | yes | yes |

- All 48 direct users of an anchor theorem are one-line wrappers that keep an old name.
- The anchors import the ledger, not the reverse: `Kernel/Modal.lean` imports `GrammarLaws`, and `FiniteCounting`'s pigeonholes call `Prelude`'s.
- The Mathlib side (`OperationalSpace`, `UniversalKernel`, `ConstructiveSynthesis`) imports `Frame` and `Viability` and contains **zero** references to `Becoming.Kernel` (I re-ran this grep). It is joined to the anchors only in prose.
- There are three greatest fixed points in the project: `Kernel.Modal.Gfp`, the grammar's `«生生»` (word for word `Gfp` of one operator, proved separately at `Grammar.lean:259–275`; I checked the source), and Mathlib's `OrderHom.gfp` in `ConstructiveSynthesis`.
- The connectivity census finds two base families, Process/Frame/Run/Trace (4,315 statements) and World/Flow/Web (5,079), with 1,234 statements on both; `Flow` and `Web` do not reach the Process family.

**Limit of this measure.** An edge is a theorem used in a proof term. A module that builds on a kernel *definition* without citing a kernel theorem shows no edge. A definition-level use graph would raise the "built on the kernel" share; nobody has computed one.

### 4.2 What kind of theorem (estimated, with the counts that bound it)

| Kind | Share | Evidence |
|---|---|---|
| Law with real premises | 25–35% (6–8K) | 20-module reading; the large modules lean this way |
| Witness or worked example showing a premise is needed | 35–40% | 2,448 ground facts with no quantifier (counted); 931 apart roots classed model-witness; 192 atlas exits are witnesses |
| Arithmetic and list library | ~15% | forced by the no-axiom rule: no proof in the core is a single `simp` or `omega` |
| Restatement that a general law already gives | 15–25% (3.5–5.5K) | below |

What the restatement share is made of (counted unless marked):

- 17 modules whose own header says they restate or re-read another module: 994 theorems (`KeepingWidening` 250: "Every law here is a restatement or near-definitional").
- 28 `*Traces` / `*Runs` / `*Courses` modules (10,249 lines) that move a module's laws onto its process; each fact is `Assurance.trace_ofMap_iff` applied once.
- 885 proofs that are one bare call of another project lemma; 322 of them are used by nothing. 288 pure forwarders in the census.
- 94 families of copied statements with binders (206 theorems); for example `gSub_rises` five times, and one firewall trio copied in `AlignmentSpine`, `MasterSpine` and `ScopeDynamics`.
- The same law proved several ways in different vocabularies (read): "a bounded falling quantity stops" has three general statements and about 21 modules that use none of them; `not_entails` has six variants; pigeonhole has three; iteration has two (`Recurrence.orbit`, `Enriched.iterMap`).

Other counts: 6,748 theorems are used by no other theorem (many are real endpoint results, so this is not a list of removable ones); 1,868 are neither cited anywhere nor support a cited theorem; 23 modules (445 theorems) have nothing cited or supporting.

### 4.3 Contact with tests (counted)

| Link | Theorems |
|---|---:|
| Named directly by a test binding | 130 (0.5%) |
| Behind the 60 records that bindings name | 1,961 (7.7%) |
| Adding the records of the 48 bound dynamics | 3,173 (12.5%) |
| Behind tests that ran and gave a verdict | 81 direct; 1,050 through records |

One bound outcome marks a law itself (UE31b, failed). The six stress labs' SUPPORTED / DEFEATED verdicts and the four tests of 29 November are in no table the chain is counted from.

## 5. Hazards found (none is urgent; each has path evidence in the readers' notes)

1. **Pages state counts that the receipt contradicts.** `CANONICAL-MAP.md` per-module counts disagree with the receipt for 19 of 24 modules; "spine" means five different sets (8, 28, 144, 263, 471 modules); "sits cleanly above the Extended Ledger" against an import closure of 263 modules; "Zero duplicate laws" in the freeze charter against 49 twins. The fix for the first sits on the unmerged TF branch.
2. **73 working sources (1,183 theorems) match no receipt**; 22 were edited after their receipt. Two are cited by live records (`BoundaryModels.lean`, `GenerativeModel.lean`), and `EmpiricalLoopCracks.lean` is called "0-axiom" in a README with no receipt.
3. **79 live records rest partly on October receipts** (older toolchain); 23 rest only on those. The bytes still match.
4. **127 Lean sketches under `tmp/` exist only on this disk** (git-ignored): `round-a-1129` 67, `r7` 41, `fm` 18.
5. **Two unmerged `feat/*` branches commit about 1,000 check copies** against the artifact policy and are 155 commits behind main.
6. **The compression plan of record is stale** and the census that could drive it is unused (section 3).

## 6. Strategies

### S1. Change what counts as progress

The theorem total is the figure on the front pages and the one every session has pushed up. Replace it with three figures, generated at each core run into one stock ledger and quoted from nowhere else:

- **joined**: ledger theorems whose proof reaches a kernel-layer law (151 for the five anchors today);
- **twins and forwarders**: 49 twins, 288 forwarders, 885 one-call proofs; a fold counts only when one of these falls;
- **tested**: theorems behind a test that could fail (130 direct, 3,173 through records).

A landing reports its net change in these. A landing that raises the total without a join says why. This is one script over data that already exists (receipt, proof-uses, `THEOREM-CONNECTIVITY.json`, bindings), no build.

### S2. Make the kernel what the stock stands on

Two moves, in this order.

**Name the working kernel.** `Frame`'s `Run`/`Reach`/`Invariant`/`WithinClosure`, the grammar's `«及»`, `GenerativeCore.Trace`, `Recurrence.orbit` and `Flow.Balances` are the laws thousands of proofs use. They belong in the kernel layer and on `KERNEL.md`. `Prelude` stays a separate foundation stratum (library, not kernel content). This changes a front page, so it needs your word.

**Put the anchors under the old laws.** Ranked, none claimed by RA, KJ or the Codex row:

| # | Fold | Makes cases of | Size | Risk |
|---|---|---|---|---|
| 1 | Move `Gfp` (already `Init`-only) below `Grammar`; define `«生生»`, `«延»`, `«生成»` as `Gfp F`; add a least fixed point | `生生最大`, `生生之展`, `所闭之承最大`, `Viability.Certificate.kernel*`; anchor reach grows by an estimated 200–400 | small–medium | low–medium |
| 2 | Move `Flow`'s `total_*` and `Population.total_congr_on` into `Prelude` | a relocation, to be told as one; ~1,400 theorems then stand inside the kernel layer's closure | small | low |
| 3 | One pigeonhole: derive `Population.length_le_*` and `FiniteCounting.card_lower_bound…` from `Prelude.length_le_of_matched` | ~200 transitive dependents | small | low |
| 4 | One descent law: `Renewal.falls_not_recurring`, `Amounts.rests` and `Enriched.BoundedRankChain.stabilizes` as one | ~21 modules that now prove it directly | medium | medium |
| 5 | One `not_entails`: six variants to one | 19 modules, 68 theorems | small | low |
| 6 | The stock as a dissipative component (`Stock.Balanced`, `Dissipation.Balances`); `cycles_need` as a new kernel law | 6–12 | small–medium | medium |
| 7 | One iteration: `Enriched.iterMap` = `Recurrence.orbit` | `orbit_add` reach 626 | medium | medium (`rfl` proofs may break) |
| 8 | A bridge lemma `Kernel.Modal.Gfp = OrderHom.gfp` on predicates | joins `ConstructiveSynthesis` to the anchors | small | low |
| 9 | A labelled `VSimulation` so the three bisimulations become cases | 10–20 | medium–large | high |

Fold 1 is the one I would do first: it makes 生生, the name of the direction, literally the kernel's greatest fixed point.

RA holds `Kernel/*`, `Frame`, `Viability`, `Diagonal` and `EvaluativeIndependence` for editing. So folds 1, 5 and 8 go to the kernel sessions as a list, or wait until RA and KJ land; a third session editing those files now would undo work.

**The honest target.** "One kernel under 22K theorems" is not reachable as a count: most regional theorems are direct proofs about concrete witnesses that no general law shortens. The reachable form is "every *law* of the ledger is a case of a kernel law, or is named as a regional law with its reason". Two measurements decide whether we got there: the joined figure after the folds, and whether every top-40 most-used law sits in a kernel-layer module.

### S3. Sort the ledger module by module

One standing per module (or per section of a large module), written into the stock ledger:

- **law**: kept, has a home section and a record;
- **witness**: kept, labelled with the premise it shows is needed;
- **library**: arithmetic and lists, moved down beside `Prelude`, out of the result counts;
- **restatement**: derived from its general law (Rule 9), or moved to `history/` with a move receipt. Nothing is deleted.

Start where the data already points: the 17 self-described restatement modules (994 theorems), the 28 trace-transport modules, the 20 leaves that home no record, the 23 modules with nothing cited, the 322 unused one-call proofs. Lesson from ECW2: "used by nothing" is not a reason to remove; 35 of 56 removed declarations were endpoint results and came back. A theorem named in a record is a result whatever its callers.

Classification is reading, not building: Opus readers on headers and statement lists, about 470 modules. Folds then go in batches, one core run per batch.

### S4. Make Rule 9 checkable

Add to the gate: same-named twin definitions, pure forwarders, new leaf modules, and the net change in theorems per landing. A new module that proves a law the stock already has, beside it, fails unless its row says why.

### S5. Tell it in two tiers

A reader cannot read 22,829 theorems and the full review found that volume "is offered as the credential". The front pages lead with the flagship laws (a few hundred at most, each with its premises and how to check it) and give the total once, with its composition: laws, witnesses, library, restatements. The ledger is described as what it is: the machine-checked supporting corpus.

### S6. Count the tests into the chain

Add the six labs and the four newest tests to `tests.json` and the bindings, so "theorems behind a test that could fail" is generated. Then choose the next tests by which flagship laws have none.

### S7. Small safe repairs

- Write the 127 `tmp/` Lean sketches into git under a `refs/salvage/tmp-…` ref (nothing moved, nothing cleaned).
- Re-check or move-with-receipt the 73 unreceipted working sources, the two record-cited ones first.
- Generate the per-module counts on `CANONICAL-MAP.md` and settle one meaning of "spine".

### Order and cost

1. S1 and S3's classification: no build, Opus readers plus one script. A day.
2. Hand the S2 fold list to the kernel sessions now; the folds land after RA and KJ.
3. S4 with the next gate change. S5 after the ledger is sorted, since the composition figures come from it.
4. S6 and S7 any time; each is small.

## 7. What was and was not done

- Read and counted: the receipt, the proof-use print, the connectivity census, all 471 core sources by script, 20 modules by reading, the 26 periphery receipts hashed against live bytes, the records, atlas, bindings and board.
- I re-checked myself: the 151 and the reach table, the record and citation counts, the growth series, `«生生»` against `Gfp` in the source, the zero references to `Becoming.Kernel` on the Mathlib side, the census figures, and the full review's sentences on its branch.
- Not done: no Lean build, no gate, no test run (the machine was at load 17 and nothing was changed). The percentages in 4.2 are a judgement from 20 modules, not a per-theorem classification. The fold yields in S2 are readers' estimates from statements they opened; none has been compiled.
