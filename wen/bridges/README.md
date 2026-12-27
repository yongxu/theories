# Wen ↔ Dao bridges

> **Directory note (Phase C-3):** `wen/bridges/` is the live zero-axiom native bridge directory; `wen/bridge/` remains frozen legacy compatibility for `seed_bridge.py` and `lean_anchor_registry.json`.

**Use a law on a new question.** [RepairFromWen](../proofs/RepairFromWen.lean) applies the exported 精摘判 to [two trajectories](../../formal/Dao/Core/Communication/LocalRegeneration.lean). One word suffices for every passive central reading. Once the reader asks about recovery after deletion, the word must distinguish the two seeds. With decidable equality on words, `permissionIff` shows exactly when a reader can authorize the proposed deletion of site 2 at tick one exactly when it is harmless and recover the whole field at tick two. The proof must use both the exported Wen law and [the common response criterion](../../formal/Dao/Core/Kernel/Observation.lean). A dependency check rejects substitution of the corresponding Dao exactness proof. The questions are hand-formalized.

[Replay a Chinese conditional](../examples/in-use/README.md#claim) with `node --no-maglev wen/bridges/replay_claim.mjs --input-json claim.json --lean --wen` after building `wen_m0`. [A second reader](../web/claim_trace.mjs) follows the quoted labels and connectives back to the current table. It checks the projection passed to [ClaimReplay](../proofs/ClaimReplay.lean) and each declaration from [the Wen generator](../web/claim_wenz.mjs). Lean checks the lists of counterexamples and positive instances. Wen checks one closed proof per row, proving the negation on counterexamples.

Use `--wenz-out checked.wenz` to save a new proof and `--check-wenz checked.wenz` to compare an existing one byte for byte. The comment binds the full handoff to the export. Two interpretations may yield the same mathematical root. Use `--previous-json old.json` to flag unchanged answers under a changed gloss. Without the old record this comparison is unavailable. Human interpretation, table accuracy and coverage remain open. This comparison adds no entry to the theorem correspondence ledger.

<a id="review-permission"></a>
[ReviewContinuation](../proofs/ReviewContinuation.lean) uses Dao's continuation theorem to characterize which histories agree on readiness after every word of fresh ballots and pause requests or releases on one draft. The [focused comparison](../tests/test_review_continuation.py) uses one JavaScript history per state and checks every next input. For a smaller question, [download `review.wenz`](../../docs/notes/CONCERN-AND-REVISION.zh.md#review-continuation) and run `wen/target/debug/wen_m0 explain --wenz review.wenz --item 当下判定 --split 0 --render zh --json`. The [native rules](../web/review_wenz.mjs) count the supplied votes and check permission now and after each separate release. They take the table verdict and execution flag as inputs. They do not prove log fidelity, capacity, authority or equivalence to the Lean model.

[ResponseReplay](../proofs/ResponseReplay.lean) checks the [rehearsal tables](../web/response-rehearsal.json) with Dao's `FiniteResponse.ask`. Run `python3 -B wen/bridges/replay_response.py --build --input-json wen/web/response-rehearsal.json` from the repository root. Omit `--build` for current modules. Each visible reading and action entry must be known. Each table is checked separately. If a group has no common action, Lean returns a rejecting row for each menu entry. This replay leaves the question, the projection and the comparison between versions outside Lean. It does not use or certify a Wen export.

[ReadingFromWen](../proofs/ReadingFromWen.lean) applies the exported 读出判 to conflicts found in a reader's [two tables](../web/reading-doors.json). From the repository root run `python3 -B wen/bridges/replay_reading.py --build --input-json wen/web/reading-doors.json`. Omit `--build` when the modules are already current. Lean runs the earlier lookup on the new cases. Its compiler checks the theorem dependency before erasing proofs. The parser, projection and interpretation of the reader's question are outside that proof. This focused replay checks the committed export. To also regenerate it and check source freshness, use `python3 -B -O wen/bridges/verify_bridges.py --check --require-fresh` with the full bridge dependencies built.

Build `Dao.Core.Communication.LocalRegeneration`, `Dao.Core.Kernel.FiniteReading` and `Dao.Alignment.Theory.CompatBoundary` along with the bridge dependencies before running the verifier. It checks these downstream uses separately from the inventory of sentence correspondences.

[ShengshengFromWen](../proofs/ShengshengFromWen.lean) imports the [CompatBoundary](../../formal/Dao/Alignment/Theory/CompatBoundary.lean) umbrella module and applies four existing `WenBridges` transports (`GfpFixed`, `AgreeRefutesClosedCert`, `FiniteLogSplitPassesBad`, and `TotalRefutesCrossedRelations`) directly to declarations from [CompatCore](../../formal/Dao/Alignment/Theory/CompatCore.lean), [VortexAndRepair](../../formal/Dao/Alignment/Theory/VortexAndRepair.lean), and `Dao.Core` ([LandedCatch](../../formal/Dao/Core/Models/LandedCatch.lean), [FiniteLog](../../formal/Dao/Core/Kernel/FiniteLog.lean), [Observation](../../formal/Dao/Core/Kernel/Observation.lean)), proving `persistentCompatUnfoldFoldFromWen`, `guardZeroDissentWallFromWen`, `landedCatchCoarseSplitFromWen`, `crossedFloorNonTotalizableFromWen`, and `crossedRightsCompatNonTotalizableFromWen` with `#[]` axioms outside the bridge ledger (`check_shengsheng_example` in `verify_bridges.py`; no theorem defined in `Dao.Alignment.Theory.CompatBoundary` itself is transported yet, and `TotalSafeIffNested` / `uniformStoppingIff` obstruction remain deferred). A compile-time `Guard.reach` check prints `shengsheng guard passed`, requires each theorem to reach its exported `WenCone.*.DaoliKernelV2Export.*` law(s), and rejects the bypassed `Dao.Core.*` theorems (`Fixpoint.gfpFixed`, `Observation.agreeRefutesClosedCert`, `Observation.noCutImpliesSelfRefitClosureWall`, `FiniteLog.splitPassesBad`, `FiniteLog.splitRefutesClosedCert`, `OrderAndCycles.totalRefutesCrossedRelations`).

A bridge is a machine check that a law written in Wen and its counterpart in `formal/Dao` are **the
same sentence**, not two theorems that merely cite each other's names. If both sides are theorems,
`WenStatement ↔ DaoStatement` is provable from the two theorems and says nothing about sameness;
so a bridge is made of the following parts, all in Lean, all zero-axiom. That is a bridge of
grade (b), equivalent sentence; when the Wen law is only an instance or a weakening of the Dao
theorem the bridge is of grade (c) and its parts 4–5 differ (one substitution, glue, one transport;
see "Grades of correspondence"). Every record says which.

1. **Data bridges** (in the bridge file or `Common.lean`): for every Wen connective, inductive or definition occurring in
   the statement (the export's own `False`, `Not`, `And`, `Box`, `Closed`, …), a theorem that it is
   equivalent to Lean's / Dao's own, proved from constructors and recursors. No `propext`, `funext`,
   `Classical`, `simp`.
2. **The Wen statement restated entry by entry**: one definition per hypothesis and one for the
   conclusion, as predicates over the carriers in scope, written with the exported Wen definitions;
   `WenStatement` is `∀ carriers, hyp₁ → … → hypₙ → conclusion` built from them, and
   `example : WenStatement := @<exported theorem>` elaborates (no coercion).
3. **The Dao statement restated** the same way and tied to the Dao theorem the same way.
4. **Entry-wise equivalence**: for all carriers, `WenHypᵢ ↔ DaoHypᵢ` for each `i`, and
   `WenConclusion ↔ DaoConclusion` as predicates over the carriers (not under the hypotheses).
   These use neither theorem. This is the part that says "same sentence": it stops compiling when
   either side's hypothesis or conclusion changes.
5. **Transport** both ways: the Dao statement from the exported Wen theorem plus the bridges, and the
   Wen statement from the Dao theorem plus the bridges.
6. **Guard** (`WenBridges.Guard.run`, run by `#eval` in each bridge file), failing the compilation
   unless:
   - each restated statement, with only the bridge file's own entry definitions unfolded, is the
     theorem's type up to binder names and binder kinds (`wenStatementIsExport` /
     `daoStatementIsDao` are the bare theorems at that type);
   - the recorded entries are the real telescopes, on both sides: at every binder position exactly
     one entry carries that index; its sort is `premise` iff the binder is Prop-sorted; its name is
     the binder name (Dao: the Dao theorem's binder; Wen: the restated statement's binder, which the
     verifier compares with the Wen source); each premise is its recorded entry predicate applied to
     variables of the telescope, and the conclusion is the conclusion entry so applied, at index =
     number of binders. Premises are taken in each side's own order, so a permutation is expressible;
   - every premise and the conclusion has a named entry-wise equivalence whose type is
     `∀ carriers, wenEntry … ↔ daoEntry …` with no Prop-sorted binder (not under the hypotheses),
     the Wen side applied to distinct binders in the pattern the Wen statement uses for that entry,
     the Dao side applied to their image under the carrier correspondence in the pattern the Dao
     statement uses;
   - the transports have exactly the two statements as types; `daoFromWen` reaches the Wen theorem
     and every equivalence and not the Dao theorem, `wenFromDao` symmetrically;
   - every entry-wise equivalence, data bridge and helper reaches no theorem (through the transitive
     closure of the constants in types and values, any module) declared outside the bridge file and
     `WenBridges.Common`, structure projections such as `Iff.mp` excepted. This excludes both
     bridged theorems, their copies in other laws' cones (`WenCone.widening_refines_separates`,
     `WenCone.coercive_uniformity_blinds`, `WenCone.focus_emerges_at_intersection` carry copies of
     闭蕴破证) and every Dao lemma; together with the axiom check it is the mechanical part of
     "proved from constructors and recursors". One exemption, recorded per bridge
     (`guard.outside_theorems_reached_only_through_the_statements_vocabulary`): a theorem that lies
     inside the *vocabulary of the two statements* (every constant reachable from the two
     theorems' types, with the constructors of the inductive types met on the way) is part of what
     the statements mean, not a proof the bridge leans on. The only case so far is
     `twistHolonomyRefutesGlobalSection`: building its `TwistHolonomy` reaches
     `HolonomyChain.holonomy`, whose compiled match uses `eq_of_heq` and `Eq.symm`. The two bridged
     theorems are never exempt;
   - every bridge theorem has no axioms (`collectAxioms`; the `#print axioms` lines are also checked
     by the verifier, and Lean runs with `-DwarningAsError=true`, so a `sorry` fails anywhere).
7. **Entry correspondence as data** (`spec` in each bridge file): which Wen entry is which Dao entry,
   by position and name (checked as above). Under it the guard records a **premise-usage reading**:
   the reading of `history/design-archive/formal-spine-review/tools/extract_laws.lean` (unused premises; per
   conclusion leaf, which premises its proof uses), reimplemented in `Common.lean` with the side's
   `And`, intro and projections as parameters (a Lean `Iff` built by `Iff.intro` is split into the
   leaves `→` and `←`, as the extractor does), on the exported Wen proof and on the Dao proof. This
   compares **two proofs, not two statements**: two proofs of one sentence may use different
   premises. So a difference is recorded (`usage_cross_check.agree: false`, both readings, bridge
   status `verified; usage differs`), never a failure. The reading counts a premise handed to a
   lemma as used (the spine extract's `passed_through` is not distinguished), and compares leaves
   by identical conjunct paths; laws whose conjunct trees differ will need a leaf correspondence in
   the spec. The verifier also checks the Dao reading against
   `docs/design/formal-spine-review/extract/stable-laws.json` (the same proof read twice, so a
   mismatch there is a failure).

## General Corpus Bridges (`wen/bridges/general/`)

Alongside the `30` classical bridges recorded in [`../spec/bridges_ledger.json`](../spec/bridges_ledger.json), [`general/`](general/) holds **`88` general `#[]` grade-(c) bridges** (`84` bidirectional, `4` `wen_from_dao`; `88` distinct Dao theorems across `23` bridge files) recorded in [`general/general_bridges_ledger.json`](general/general_bridges_ledger.json) over [`general/export/GeneralCorpus.lean`](general/export/GeneralCorpus.lean) (`564` exported cones across `27` units / `16` `.gwen` files, `sha256: 876901cc83da2ea3…`).

> **Freeze policy (2026-12-26):** 冻结批量 `.gwen` 正典定理搬运与新增 grade (c) 桥。维持现有 **88** 条通用桥通过；后续聚焦 5–10 条核心对齐锚点与书写人体工学。

The separate fourth-kernel receipt [`general/nanoda_fourth_kernel_receipt.json`](general/nanoda_fourth_kernel_receipt.json) is **current (`4/4` targets)** (refreshed via [`general/refresh_fourth_kernel_receipt.py`](general/refresh_fourth_kernel_receipt.py), `receipt_digest_sha256: d1bd849086dde18f…`): it records a `nanoda_bin` `0.4.33` run checking <!-- auto:fourth_receipt_targets -->4<!-- /auto:fourth_receipt_targets --> targets with no axiom permitted (<!-- auto:fourth_receipt_decls -->20,511<!-- /auto:fourth_receipt_decls --> declarations in all; the receipt gives each target's count and date): `XingUnifiedMeta`, `GradableScaleDrift` and `GrammarDynamicsMap` in `all_owned_declarations` mode, and **`GeneralCorpus` in `wencone_theorem_roots` mode** (`564/564` cone roots, which covers part of its `32,817` owned declarations). Targets whose source file is still the one it checked (imports not compared): <!-- auto:fourth_receipt_current -->4<!-- /auto:fourth_receipt_current -->. This receipt is distinct from `empirical/mirror/nanoda-receipts-v1` (`41,449` decls) and `v2` (`8,771` decls), and verifies proof-object soundness and zero-axiom closure only — not prose-to-statement fidelity.

## Files

| file | what |
|---|---|
| `export/NativeCorpus.lean` | committed copy of the native referee's Init-only export of the pure cone of `wen/wen-native/*.wenz` (module `WenBridges.Export.NativeCorpus`). Each exported cone lives in the namespace of the theorem it is the cone of, `WenCone.<theorem>` (488 cones over the 539 pure laws of the 30 pure units: `WenCone.tier5_emergence_master` first, then every pure law that cone does not already declare; 51 are declared inside it; 8,088,774 bytes), with an inner `DaoliKernelV2Export` and its own copies of `False`, `Not`, `And`, …; names are the skin's English halves (`闭蕴破证|agree_refutes_closed_cert` → `agree_refutes_closed_cert`), binders are `x0, x1, …`. Assembled by `daoli_wen_referee::export_named_cones`; the naming rule (missing English half, collisions) is in `wen/crates/daoli-wen-referee/src/cones.rs` |
| `Common.lean` | congruences, parametrised bridges (`negBridge`, `binBridge`, `existsBridge`, `gfpBridge`), data bridges per exported namespace for the original six bridges, shared path and allocation proofs, the guard for grades (b) and (c) |
| `AgreeRefutesClosedCert.lean` | first bridge, grade (b) |
| `TotalRefutesCrossedRelations.lean` | 全序破交 ↔ `totalRefutesCrossedRelations`, grade (b) |
| `LawvereGapUnsaid.lean` | 展隙 ↔ `gapUnsaid`, grade (b) |
| `GfpFixed.lean` | 大极展 and 大极敛 → `gfpFixed`, two grade-(c) weakenings, and `daoFromWenPair` (the two together give the Dao theorem) |
| `TwistHolonomyRefutesGlobalSection.lean` | 环戾拒全局 → `twistHolonomyRefutesGlobalSection`, grade (c) instance |
| `FiniteLogSplitPassesBad.lean` | `Chain II`: 验过坏 ← `FiniteLog.splitPassesBad`, grade (c) instance, plus zero-axiom reverse transports (`splitPassesBadFromWen`, `splitRefutesClosedCertFromWen`, `exactCertIffFibersFromWen`) from 闭蕴破证 and 读出判 |
| `ParamIndepNotEntails.lean` | 独不推义 ← `Boundaries.ParamIndep.notEntails`, grade (c) instance (specialised `law` conjunction + constructive Bool witness) and reverse transport `notEntailsFromWen` |
| `UnfoldsNeverReturns.lean` | 展不归 ← `Openness.Unfolds.neverReturns`, grade (c) instance (`WNat` ↔ `Nat`, constructive `k + (n + 1)` vs `n + 1 + k`) and reverse transport `neverReturnsFromWen` |
| `MinimalCausalQuotientUniversal.lean` | 极小因果商 ← `CausalCompression.minimalCausalQuotientUniversal`, grade (c) instance at `Type 0` via `CausalCompressionSystem` |
| `stable_list.json` | one row per theorem of the spine review's stable list (§8.9): outcome, and the reason when there is no bridge |
| `verify_bridges.py` | the verifier |
| `../spec/bridges_ledger.json` | one record per bridge and the stable-list rows, written by the verifier |

## Running

```sh
python3 -B -O wen/bridges/verify_bridges.py                  # regenerate+compare export, compile, write ledger
python3 -B -O wen/bridges/verify_bridges.py --check          # same, but compare the ledger instead of writing
python3 -B -O wen/bridges/verify_bridges.py --require-fresh  # fail when the export's freshness cannot be checked (gates)
python3 -B -O wen/bridges/verify_bridges.py --no-regen       # skip the cargo freshness check
python3 -B -O wen/bridges/verify_bridges.py --update-export  # accept a changed export (then re-read the bridges)
```

The verifier compiles everything in a temporary directory with
`lake +<toolchain> env lean -DwarningAsError=true`, run from a `formal/` directory whose Dao library
is already built (`--formal-dir`, or `$WEN_BRIDGES_FORMAL_DIR`, else `<repo>/formal` if built, else
the main checkout's `formal/`). It builds nothing there and writes nothing there: before the first
`lake` call it checks that every package of `formal/lake-manifest.json` is present under
`formal/.lake/packages` (so loading the workspace cannot fetch), and it stops if `lake` prints
Building, Downloading, Fetching, Compiling, Cloning or Updating.

Freshness, both sides:

- **Wen.** When `cargo` is available it reruns

  ```sh
  WEN_NATIVE_EXPORT_PATH=<abs path> CARGO_BUILD_JOBS=2 RUSTFLAGS='-D warnings' \
    cargo test --manifest-path wen/Cargo.toml -p daoli-wen-referee --test native_corpus_e2e
  ```

  and fails when the result differs byte for byte from `export/NativeCorpus.lean`. Without cargo
  (or with `--no-regen`) the final line says `export freshness NOT checked`; `--require-fresh` makes
  that a failure. It also checks, by name, that each record's `exported_as` is the law's own cone:
  exactly `WenCone.<law>.DaoliKernelV2Export.<law>` for the law's English name, a namespace that
  the export has and that ends with that theorem (a copy inside another law's cone is named after
  that law and is refused; when the own cone is missing the message lists where copies are), and
  that the Wen source contains the `中文|english` name pair and states the law with the recorded
  binder names (the telescope's top-level binders only: `[b : B]` inside a binder's type, as in
  `(全 ([b : B]) …)`, is not a binder of the law).
- **The stable list.** Every theorem of the spine extract
  (`docs/design/formal-spine-review/extract/stable-laws.json`, the §8.9 stable list) has exactly one
  row in `stable_list.json`. A `bridged` row names all the verified records for its Dao theorem.
  The other outcomes (`native_counterpart`, `walled`, `wen_core_only`, `no_counterpart`) carry their reasons. The rows are copied into the ledger (`stable_list`) with
  each bridge's grade, status and usage agreement.
- **Dao.** For every Dao module the bridges import or name, with its `import Dao.*` closure: the
  source in the formal directory compiled against must be byte-identical to this tree's
  `formal/` source (so a worktree that restates a Dao theorem cannot verify against main's old
  statement), and its `.olean` must not be older than its `.lean`. The ledger records the sha256 of
  each such source and of the export.

With the joined corpus, the referee verified 1,093 pure outputs in 4.03 s. Its export took
2.75 s and a single Lean thread compiled the export in 51.2 s in the initial verification run.
The verifier reports compile times for the export and each bridge separately.

**Gates.** `cutover_verify.py --static-only` has a cheap section `wen_bridges_ledger` (no cargo,
no Lean): the ledger's `export.sha256` (and each bridge's `export_sha256`) equals the sha256 of
`export/NativeCorpus.lean`, each recorded Dao source sha256 equals that `formal/` file in the tree,
and each bridge's source file exists; a mismatch names the file that moved and says to rerun the
verifier. That catches a committed export or Dao source that moved without the ledger, not a
`.wenz` edit whose export was never regenerated: that is caught by the runner gate
`wen-bridges-verify` of `wen/tests/run_wen4_all.mjs` (`verify_bridges.py --check --require-fresh`,
cargo and Lean, a phase-end gate), beside `cargo-test-wen-native-crates` (the tests of
`daoli-wen-ti`, `daoli-wen-li`, `daoli-wen-skin`, `daoli-wen-gwen`, `daoli-wen-referee`, `daoli-wen-dong`).

Cone namespaces are named by theorem, so adding or removing a pure theorem upstream renames no
bridge; a bridge's names change only when its own law is renamed, or when the law stops having a
cone of its own (it becomes declared by `WenCone.tier5_emergence_master`), which the `exported_as`
check reports.

Adding a bridge: copy `AgreeRefutesClosedCert.lean` (grade (b)) or `GfpFixed.lean` /
`TwistHolonomyRefutesGlobalSection.lean` (grade (c)), add its row to `stable_list.json` if the Dao
theorem is on the stable list (a stable-list theorem's bridge must be named by its row; a bridge of a
Dao theorem off the list needs no row, and the verifier reports it), add data bridges for the exported namespace of
the Wen law's cone to `Common.lean` if it is a new one (the namespace is `WenCone.<law>`, the law's
English name; a law without a cone of its own shows up in the `exported_as` check),
restate both statements with named binders (the Wen statement's binder names are the Wen source's),
fill the entries and the `spec`, run the verifier.

## Grades of correspondence

The independent review of the first bridge proposed three grades. Each record states its grade in
`correspondence` (`grade`, `relation`, `direction`; at (c) also `specialised` and `substitution`).
Grades (b) and (c) are implemented; (a) is not checked separately (a grade-(b) bridge whose
equivalences are all `iffRefl` or data bridges under congruence is (a) in substance, but nothing
computes that).

- **(a) Same sentence.** The Dao type is the image of the exported Wen type under the dictionary of
  data bridges, checked syntactically by the guard, with the correspondence computed by position
  instead of declared. For definitions such as `Box` and `Closed`, the translated Wen body equals
  the Dao body, which is stronger than an iff and needs no proof. 闭蕴破证 meets this grade
  (`hAgree`, `hYes` are syntactic identity; the rest are data bridges under congruence). Not
  implemented.
- **(b) Equivalent sentence.** Entry-wise iff by a theorem-free, axiom-free proof (parts 1–7 above),
  both transports. A real proof such as `¬ ∃` against `∀ ¬` belongs here, not under (a). Later:
  an explicit permutation of carriers and premises, many-to-one entries (one premise `A ∧ B`
  against two premises) and a leaf map.
- **(c) Instance or weakening** (`relation`: `instance` when the Wen law fixes some of the Dao
  theorem's carriers, `weakening` when it states less than the Dao conclusion). The label is checked
  only as far as the substitution shows it: `weakening` requires every `σ` to be a distinct bare Wen
  binder, `instance` at least one `σ` that is not. Whether the Wen conclusion also states less than
  the substituted Dao conclusion is not checked, so `instance` reads "instance, possibly weakened"
  (the ledger's `relation_checked` says this). The Wen law follows
  from the Dao theorem, not conversely, so there is **one transport**, `wenFromDao`
  (`direction: wen_from_dao`); `daoFromWen` must be anonymous. The spec records the two telescopes
  separately (`wenSide`, `daoSide`, each entry with its sort, position, binder name and restated
  predicate) and, on the Dao side, the *glue*:
  - a **substitution** `σ` for every Dao carrier: a definition taking the whole Wen telescope whose
    body is that carrier as a term over the Wen binders (identity for 大极展 and 大极敛; the Möbius atlas
    and its twisted loop for 环戾拒全局); the terms are written into the ledger;
  - for every Dao premise, a **premise glue** theorem `∀ Wen telescope, DaoEntry (σ …)`, the Dao
    premise instance from the Wen premises;
  - one **conclusion glue** theorem `∀ Wen telescope, DaoConclusion (σ …) → WenConclusion`.

  The guard (`WenBridges.Guard.runC`) fails the compilation unless: both restated statements are
  the theorems' types and both sides' entries are their telescopes (as at (b)); every glue type
  opens against the Wen statement's own binder types; wherever a glue applies a Dao entry, each
  argument is, after unfolding `σ`, syntactically the `σ` of the Dao binder the Dao statement passes
  there (a defeq variant such as an eta-expanded `F` is refused); the conclusion glue ends in the
  Wen statement's own conclusion; **non-vacuity**: the conclusion glue's leaves (read along its
  conclusion with the bridge's entry predicates unfolded) are the Wen theorem's own leaves, and in
  its proof every leaf uses the Dao conclusion; the glue, the substitutions, the data bridges and
  helpers reach neither theorem and no outside theorem, except a theorem of the two statements'
  vocabulary reached through an outside constant (for instance `eq_of_heq` inside the compiled match
  of `HolonomyChain.holonomy`); a constant of the bridge file or `Common` that cites an outside
  theorem directly is refused (the same rule at (b)); `wenFromDao` states the Wen
  statement and reaches the Dao theorem, every glue and every `σ`, and not the Wen theorem; nothing
  depends on an axiom. The usage readings of both proofs are recorded side by side
  (`usage_cross_check.wen_leaves`, `.leaves` for the Dao proof, `.premise_glue` and
  `.conclusion_glue_leaves` with the Wen premises each glue uses); the telescopes differ, so
  `agree` is `null`, not a comparison. The Dao reading is still compared with the spine extract.

  Limits of (c). The conclusion glue is stated under the Wen premises, so its *statement* follows
  from the Wen theorem alone; it cannot be what makes the bridge non-vacuous. Non-vacuity rests on
  the proof: the Dao conclusion occurs in every leaf of the glue's proof term, and the reach rule
  keeps the glue from citing the Wen theorem or any outside lemma. A proof that mentions the Dao
  conclusion without needing it (say, inside a discarded `let`, were `norm` not to inline it, or as
  an argument of a constant that ignores it) is not detected. At (b) the check is in the statements:
  each entry-wise equivalence is stated over the carriers only, with no premise binder.

## Status

The live inventory and exact bridge counts are generated and hash-locked in [`../spec/bridges_ledger.json`](../spec/bridges_ledger.json) (combining grade-(b) equivalent-sentence bridges and grade-(c) instance/weakening bridges). Each record includes the export hash, the Dao source hash, and the axiom checks, covering both the centre/finite-log boundary and the full `stable_list.json` theorem set (with the two directions of `gfpFixed` bridged to separate Wen laws).

### Centre & Finite-Log Boundary (`Chain II`)

| Dao theorem | Wen law | Checked transport |
|---|---|---|
| `JointKernel.jointKernelLargest` | 合核极 | [(c) One-action process. Assemble containment and step closure into a certificate.](JointKernelLargest.lean) |
| `JointKernel.fourLevels` | 四层 | [(c) One-action process. Translate each of the three inclusions.](FourLevels.lean) |
| `JointKernel.reachLiftIffReadableKernelsClosed` | 达升判 | [(c) One-action process. Translate the reachable endpoints and their equal readings.](ReachLiftIffReadableKernelsClosed.lean) |
| `JointKernel.knowsAlwaysIsJointIff` | 忆升判 | [(c) One-action process. Translate recall and joint reach at every guard.](KnowsAlwaysIsJointIff.lean) |
| `Unit.Triple.bodyLargest` | 身极 | [(c) Build a Dao triple from the labelled process, observation and guard.](TripleBodyLargest.lean) |
| `FiniteLog.splitPassesBad` | 验过坏 / 闭蕴破证 | [(c) Two-point tagged carrier (`ULift Bool`) for `wenFromDao` (constructing the Boolean unsafe witness `⟨false⟩` with `Safe ⟨false⟩ := False` directly rather than importing unsafety of `tBad`); plus reverse transports `splitPassesBadFromWen`, `splitRefutesClosedCertFromWen` (from 闭蕴破证) and `exactCertIffFibersFromWen` (from 读出判) excluding `Dao.*` theorems while retaining `Dao.*` definitions.](FiniteLogSplitPassesBad.lean) |

`PathReading.reachIff` constructs a labelled trace from a Wen path and reads a labelled trace
back as a path. Each ordinary edge must have an action witnessing it. In the joint process,
`some a` names that action and `none` names a jump between equal readings. For the body bridge,
the guard also requires an available step.

[FiniteLogSplitPassesBad.lean](FiniteLogSplitPassesBad.lean) closes `Chain II` between the native Wen corpus ([01_c1_four_laws.wenz](../wen-native/01_c1_four_laws.wenz)) and [Dao.Core.Kernel.FiniteLog](../../formal/Dao/Core/Kernel/FiniteLog.lean) in both directions with `#[]` axioms:
- **Registered grade-(c) instance (`finite_log_split_passes_bad`)**: derives `验过坏` (`sound_prefix_monitor_passes_bad`) from `Dao.Core.Kernel.FiniteLog.splitPassesBad` on `ULift Bool`, mapping `⟨true⟩`'s prefixes to `tGood` (`Safe ⟨true⟩ := TailProp tGood`) and `⟨false⟩`'s prefixes to `tBad` while constructing its Boolean unsafe witness `⟨false⟩` **directly** via `Safe ⟨false⟩ := False` rather than importing unsafety of the original `tBad` (since `验过坏` carries no `¬ TailProp tBad` premise), and hash-locking `formal/Dao/Core/Kernel/FiniteLog.lean` into [bridges_ledger.json](../spec/bridges_ledger.json);
- **Reverse transports (`Wen → FiniteLog`, excluding `Dao.*` theorems while retaining `Dao.*` definitions)**: derives `Dao.Core.Kernel.FiniteLog.splitPassesBad` (`splitPassesBadFromWen`, from leaf `21` of `闭蕴破证` `agree_refutes_closed_cert`), `Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert` (`splitRefutesClosedCertFromWen`, from leaf `22` of `闭蕴破证` on `{x // D x}`), and `Dao.Core.Kernel.FiniteLog.exactCertIffFibers` (`exactCertIffFibersFromWen`, from `读出判` `reads_off_iff_fibers` on `{x // D x}`), mechanically checked by `Guard.checkTransport` and `Guard.reach` (`Guard.reach` rejects any `Dao.*` theorem `ConstantInfo.thmInfo` while retaining `Dao.Core.Kernel.FiniteLog` definitions `PrefixSplit`, `SoundAlarm`, `ExactPrefixCert` and `Dao.Core.Kernel.Observation` definition `Closed` in the target statements);
- **Honest scope boundary**: the right-to-left converse of [Dao.Core.Kernel.FiniteLog.exactRange](../../formal/Dao/Core/Kernel/FiniteLog.lean) (`noSplitGivesExactPrefixCert`) **is constructive (`#[]` zero axioms) given the explicit double-negation stability premise** `∀ x, D x → ¬ ¬ Safe x → Safe x` (whereas the *unrestricted* converse without that stability premise implies classical double-negation elimination by `noSplitConverseIsClassical`), and has no counterpart in the Wen-native corpus.

### Stable list

The last column records proof usage. The guard compares premises and conclusion leaves
for grade (b) and records each side separately for grade (c). The verifier compares the Dao
reading with the independent spine extract for every bridged stable-list theorem.

| Dao theorem | outcome | Wen law (native corpus) | bridge, grade | usage reading |
|---|---|---|---|---|
| `Observation.agreeRefutesClosedCert` | bridged | 闭蕴破证 `agree_refutes_closed_cert`, C2-HORIZON | `AgreeRefutesClosedCert`, (b): 5 data bridges, 5 entry-wise equivalences, both transports, 21 theorems axiom-free | agrees: no unused premise; leaves `1` {hAgree, hNo, hClosed}, `21` {hAgree, hYes, hClosed}, `22` all four |
| `Observation.closedIffNotFiberSplit` | bridged | 闭即不裂 `closed_iff_not_fiber_split`, C2-HORIZON | [(c) convert each decision by cases](ClosedIffNotFiberSplit.lean) | read separately |
| `Observation.readsOffIffFibers` | bridged | 读出判 `reads_off_iff_fibers`, C2-HORIZON | [(b) transport the decoder and the fibre predicate](ReadsOffIffFibers.lean) | proof readings differ |
| `Observation.exactSummaryIffFibers` | bridged | 精摘判 `exact_summary_iff_fibers`, C2-HORIZON | [(b) transport the contextual decoder](ExactSummaryIffFibers.lean) | proof readings differ |
| `Observation.realizedQuotientExistsIff` | bridged | 实商判 `realized_quotient_exists_iff`, C2-HORIZON | [(b) transport the section premise and the reduced step function](RealizedQuotientExistsIff.lean) | proof readings differ |
| `Observation.leastOfRoom` | bridged | 余地至低 `least_of_room`, C5-ATTN-COMP | [(c) carry eligibility witnesses across pointwise allocation conversion](LeastOfRoom.lean) | read separately |
| `Observation.optimaLackIffBounded` | bridged | 优缺判 `optima_lack_iff_bounded`, C5-ATTN-COMP | [(c) transport room, rising orders and optima in both directions at the converted bound](OptimaLackIffBounded.lean) | read separately |
| `Unfolding.projectionExactIff` | bridged | 投精判 `projection_exact_iff`, C2-HORIZON | [(c) assemble labelled processes and preserve the entire action list](ProjectionExactIff.lean) | read separately |
| `Unfolding.localExactIffTraceExact` | bridged | 局精判 `local_exact_iff_trace_exact`, C2-HORIZON | [(c) assemble labelled processes and preserve the entire action list](LocalExactIffTraceExact.lean) | read separately |
| `Persistence.kernelIffGfp` | bridged | 存核即极 `kernel_iff_gfp_rel`, C2-PERSIST | [(c) one-action process at the given binary relation](KernelIffGfpRel.lean) | read separately |
| `Persistence.kernelIffCert` | bridged | 存核即证 `kernel_iff_cert`, C2-PERSIST | [(c) one-action process, with containment and closure packaged as a certificate](KernelIffCert.lean) | read separately |
| `Persistence.gfpFixed` | bridged ×2 | 大极展 `gfp_unfold` (the `→` direction) and 大极敛 `gfp_fold` (the `←` direction), C2-PERSIST | `GfpFixed`, (c) weakening ×2, identity substitution: 4 data bridges each, premise glue `hMonoGlue`, conclusion glue, one transport each, 25 theorems axiom-free each; `daoFromWenPair` gives the Dao theorem from the two together | Wen: no unused premise, leaf `·` uses {hMono, hx} (resp. {hMono, hfx}); Dao: leaves `→`, `←` each {hMono} (matches the spine extract); the conclusion glue uses the Dao conclusion and {hMono, hx} (resp. {hMono, hfx}) |
| `Boundaries.ParamIndep.entailsIffUniversal` | bridged | 参无关蕴判 `param_indep_entails_iff_universal`, C2-FIREWALL | [(b) transport independence and the holding witness](ParamIndepEntailsIffUniversal.lean) | proof readings differ |
| `Boundaries.ParamIndep.notEntails` | bridged | 独不推义 `param_indep_not_entails`, C2-FIREWALL | [(c) specialise `law` to `law ∧ ∀ x y, law x y → Target y` for contraposition with `hHolds`; prove second Bool witness constructively; plus reverse transport `notEntailsFromWen`](ParamIndepNotEntails.lean) | read separately |
| `Boundaries.prefixFactoredClosed` | bridged | 前缀闭 `prefix_factored_closed`, C2-FIREWALL | [(c) convert the natural-number time](PrefixFactoredClosed.lean) | read separately |
| `Boundaries.paramIndepIffClosed` | bridged | 参无关即闭 `param_indep_iff_closed`, C2-FIREWALL | [(b) construct and project the two kinds of pair](ParamIndepIffClosed.lean) | proof readings differ |
| `Boundaries.soundPrefixMonitorPassesBad` | bridged | 验过坏 `sound_prefix_monitor_passes_bad`, C2-FIREWALL | [(c) convert both time and Boolean verdict](SoundPrefixMonitorPassesBad.lean) | read separately |
| `Composition.totalRefutesCrossedRelations` | bridged | 全序破交 `total_refutes_crossed_relations`, C2-COVER | `TotalRefutesCrossedRelations`, (b): 3 data bridges (`False`, `Not`, `Or`), 6 entry-wise equivalences, both transports, 26 theorems axiom-free | agrees: no unused premise; leaf `·` uses all five premises on both sides |
| `Composition.totalSafeIffNested` | bridged | 全安即嵌 `total_safe_iff_nested`, C5-ATTN-COMP | [(b) construct each preorder from the same relation and translate its totality proof](TotalSafeIffNested.lean) | proof readings differ |
| `Openness.gapUnsaid` | bridged | 展隙 `lawvere_gap_unsaid`, C2-OPEN | `LawvereGapUnsaid`, (b): 4 data bridges (`False`, `Not`, `Exists`, `diag_gap = gap` by `Eq.refl`), 2 entry-wise equivalences (`∀ b, ¬ same b (f b)` ↔ `Moves`; the conclusion ↔ `¬ Says … (gap f ψ)`), both transports, 24 theorems axiom-free | agrees: leaf `·` uses {moves} on both sides |
| `Openness.Unfolds.neverReturns` | bridged | 展不归 `unfolds_never_returns`, C2-OPEN | [(c) translate `WNat` ↔ `Nat` and reconcile `k + (n + 1)` vs `n + 1 + k` constructively; plus reverse transport `neverReturnsFromWen`](UnfoldsNeverReturns.lean) | read separately |
| `ScaleUnit.twistHolonomyRefutesGlobalSection` | bridged | 环戾拒全局 `cover_mobius_holonomy_refutes_global`, C2-COVER | `TwistHolonomyRefutesGlobalSection`, (c) instance: Patch, Claim := 覆位, Val := the cone's `Bool`, A := the Möbius atlas, tw := the loop a → b → c → a with monodromy `bool_neg`; 4 data bridges (`False`, `Not`, `Exists`, `Eq`), conclusion glue, one transport, 28 theorems axiom-free; `eq_of_heq`, `Eq.symm` reached only through the statements' vocabulary | both proofs have no premise; the conclusion glue uses the Dao conclusion |
| `CausalCompression.minimalCausalQuotientUniversal` | bridged | 极小因果商 `minimal_causal_quotient_universal`, C5-ATTN-COMP | [(c) package `ev`/`st`/`dos` as a `Type 0` `CausalCompressionSystem` with `Idx := Unit`, `Mech := Option I` (`ModularWriteIsolated` trivial)](MinimalCausalQuotientUniversal.lean) | read separately |

All **23/23** theorems of the stable list are now bridged and verified with `#[]` zero axioms
and zero `Dao.*` theorem dependencies inside bridge glue and reverse transports.

Negative controls (run by hand, not committed; each a one-edit mutation of
`AgreeRefutesClosedCert.lean` under `verify_bridges.py --no-regen`, all rejected):

| mutation | rejected by |
|---|---|
| every `…Iff` of `hAgree`, `hYes` stated as `True ↔ True`, transports replaced by the two theorems | guard: "left side of hAgreeIff is not WenEntry.hAgree" |
| `daoFromWen := daoStatementIsDao` | guard: "transport daoFromWen does not use" the Wen theorem |
| `hAgreeIff` routed through a helper using the copy of the law in the cone then named `WenExtra12` (now `WenCone.widening_refines_separates`) | guard: reaches a theorem declared outside the bridge |
| `hAgreeIff` routed through `Dao.Core.Observation.wideningPreservesClosed` | guard: same |
| `hYesIff` stated under a hypothesis `(h : Agree u1 u2)` | guard: "has a hypothesis binder" (and the transports) |
| `equiv := .anonymous` for `hNo` | guard: "entry hNo has no equivalence" |
| Dao indices of `hAgree`, `hYes` swapped | guard: "Dao entry #5 is named hYes, the binder is hAgree" |
| Dao name `u1` for `u₁`; Wen name `w1` for `u1` | guard: binder name check |
| `hYesIff` with the Dao side at `u1 u1` (still provable: `hYes` ignores `u2`) | guard: Dao arguments are not the image of the Wen side's |
| carrier `cert` recorded as a premise | guard: no restated entry predicate |
| `sorry` in `hNoIff` | Lean (`warningAsError`) and guard |

Outside Lean (by calling the verifier's functions on altered inputs): a worktree `formal/` source
that differs from the compiled one, an `.olean` older than its `.lean`, a Wen binder name that
differs from the `.wenz` source: each fails with its message. After the cones were named by
theorem: `exported_as` pointing at the copy in `WenCone.widening_refines_separates` (the message
names `WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert`), and an
export whose `WenCone.agree_refutes_closed_cert` block is renamed away (the message lists the four
namespaces holding copies): both fail. The earlier controls (Dao `hYes`
changed to `PropU u2`, a Dao conjunct changed to `cert u1`, `hNoIff` proved through the Dao theorem)
were run by the first lane.

Negative controls of this lane (run by hand on scratch copies, not committed; each a mutation of
one bridge file compiled alone against the already compiled export and `Common`, with
`-DwarningAsError=true`; all rejected). Where the restated statement no longer is the theorem's
type, Lean rejects it first (`wenStatementIsExport` / `daoStatementIsDao` or an entry-wise proof
no longer typechecks); the guard-only controls are the ones Lean accepts.

| bridge | mutation | rejected by |
|---|---|---|
| `TotalRefutesCrossedRelations` | hypothesis: Dao `hCnB` restated as `¬ live d b` | Lean: type mismatch |
| `TotalRefutesCrossedRelations` | conclusion: Wen conclusion restated with `live ctx y → live ctx x` | Lean: type mismatch |
| `TotalRefutesCrossedRelations` | `hCAIff` proved by the core theorem `Iff.rfl` | guard: reaches the theorem `Iff.refl`, declared outside |
| `LawvereGapUnsaid` | hypothesis: Wen `hMoves` restated as `∀ b, ¬ same (f b) b` | Lean: type mismatch |
| `LawvereGapUnsaid` | conclusion: Dao conclusion restated with `gap (fun b => b) ψ` | Lean: type mismatch |
| `LawvereGapUnsaid` | `daoFromWen := daoStatementIsDao` | guard: transport does not use the Wen theorem |
| `GfpFixed` (大极展) | hypothesis: Wen `hx` restated as `F (Gfp S F) x` | Lean: type mismatch |
| `GfpFixed` (both) | conclusion: Dao conclusion restated as the `→` half only | Lean: type mismatch |
| `GfpFixed` (大极展) | the conclusion glue reproves the Wen law inline (Knaster–Tarski by hand with the cone's own `Exists.rec` and `Common`'s `andIff`, no outside theorem) without the Dao conclusion | guard: "leaf · of the conclusion glue … does not use the Dao conclusion (vacuous)" |
| `GfpFixed` (大极展) | premise glue stated at the eta-expanded `fun P y => F P y` (defeq, Lean accepts) | guard: argument 1 of `DaoEntry.hMono` is not the substitution of Dao binder #1 |
| `GfpFixed` (大极敛) | hypothesis: Wen `hfx` restated as `Gfp S F x` | Lean: type mismatch |
| `GfpFixed` (大极敛) | conclusion: Wen conclusion restated as `F (Gfp S F) x` | Lean: type mismatch |
| `GfpFixed` (大极敛) | `wenFromDao` through the Wen theorem `gfp_fold` | guard: transport does not use `Dao.Core.Persistence.gfpFixed` |
| `TwistHolonomyRefutesGlobalSection` | conclusion: Wen conclusion restated with the twist `fun _ => false` | Lean: type mismatch |
| `TwistHolonomyRefutesGlobalSection` | the Dao conclusion instance (glue and transport) at another atlas (`covers := True`) than the substitution's | Lean (the loop is built over `σA`) and guard: argument 3 of `DaoEntry.conclusion` is `otherA`, not the substitution of Dao binder #3 |
| `TwistHolonomyRefutesGlobalSection` | the conclusion glue is the Wen theorem itself | guard: the conclusion glue does not use the Dao conclusion (vacuous) |
| `AgreeRefutesClosedCert` (after the vocabulary exemption was added) | `hYesIff` proved by `Iff.rfl` | guard: reaches the theorem `Iff.refl`, declared outside |

Outside Lean, this lane ran the verifier's functions on altered inputs: a stable-list row removed,
a `bridged` row naming a bridge that does not exist, a row naming a bridge of another Dao theorem,
a verified bridge that no row claims (`gfp_fold` dropped from `gfpFixed`'s row), a row with no
bridge and no reason, a grade-(b) Wen binder name changed (`c` recorded as `x`), and a grade-(c)
Wen binder name changed (`hx` recorded as `hfx`). Each one fails with its message.
