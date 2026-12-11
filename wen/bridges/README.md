# Wen ↔ Dao bridges

A bridge is a machine check that a law written in Wen and its counterpart in `formal/Dao` are **the
same sentence**, not two theorems that merely cite each other's names. If both sides are theorems,
`WenStatement ↔ DaoStatement` is provable from the two theorems and says nothing about sameness;
so a bridge is made of the following parts, all in Lean, all zero-axiom.

1. **Data bridges** (`Common.lean`): for every Wen connective, inductive or definition occurring in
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
     "proved from constructors and recursors";
   - every bridge theorem has no axioms (`collectAxioms`; the `#print axioms` lines are also checked
     by the verifier, and Lean runs with `-DwarningAsError=true`, so a `sorry` fails anywhere).
7. **Entry correspondence as data** (`spec` in each bridge file): which Wen entry is which Dao entry,
   by position and name (checked as above). Under it the guard records a **premise-usage reading**:
   the reading of `docs/design/formal-spine-review/tools/extract_laws.lean` (unused premises; per
   conclusion leaf, which premises its proof uses), reimplemented in `Common.lean` with the side's
   `And`, intro and projections as parameters, on the exported Wen proof and on the Dao proof. This
   compares **two proofs, not two statements**: two proofs of one sentence may use different
   premises. So a difference is recorded (`usage_cross_check.agree: false`, both readings, bridge
   status `verified; usage differs`), never a failure. The reading counts a premise handed to a
   lemma as used (the spine extract's `passed_through` is not distinguished), and compares leaves
   by identical conjunct paths; laws whose conjunct trees differ will need a leaf correspondence in
   the spec. The verifier also checks the Dao reading against
   `docs/design/formal-spine-review/extract/stable-laws.json` (the same proof read twice, so a
   mismatch there is a failure).

## Files

| file | what |
|---|---|
| `export/NativeCorpus.lean` | committed copy of the native referee's Init-only export of the pure cone of `wen/wen-native/*.wenz` (module `WenBridges.Export.NativeCorpus`). Each exported cone lives in the namespace of the theorem it is the cone of, `WenCone.<theorem>` (40 cones: `WenCone.tier5_emergence_master` first, then every pure theorem that cone does not already declare), with an inner `DaoliKernelV2Export` and its own copies of `False`, `Not`, `And`, …; names are the skin's English halves (`闭蕴破证|agree_refutes_closed_cert` → `agree_refutes_closed_cert`), binders are `x0, x1, …`. Assembled by `daoli_wen_referee::export_named_cones`; the naming rule (missing English half, collisions) is in `wen/crates/daoli-wen-referee/src/cones.rs` |
| `Common.lean` | congruences, data bridges per exported namespace, the guard |
| `AgreeRefutesClosedCert.lean` | first bridge |
| `verify_bridges.py` | the verifier |
| `../spec/bridges_ledger.json` | one record per bridge, written by the verifier |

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
  binder names.
- **Dao.** For every Dao module the bridges import or name, with its `import Dao.*` closure: the
  source in the formal directory compiled against must be byte-identical to this tree's
  `formal/` source (so a worktree that restates a Dao theorem cannot verify against main's old
  statement), and its `.olean` must not be older than its `.lean`. The ledger records the sha256 of
  each such source and of the export.

A whole run takes about fifteen seconds on an idle machine once the referee is compiled.

**Gates.** `cutover_verify.py --static-only` has a cheap section `wen_bridges_ledger` (no cargo,
no Lean): the ledger's `export.sha256` (and each bridge's `export_sha256`) equals the sha256 of
`export/NativeCorpus.lean`, each recorded Dao source sha256 equals that `formal/` file in the tree,
and each bridge's source file exists; a mismatch names the file that moved and says to rerun the
verifier. That catches a committed export or Dao source that moved without the ledger, not a
`.wenz` edit whose export was never regenerated: that is caught by the runner gate
`wen-bridges-verify` of `wen/tests/run_wen4_all.mjs` (`verify_bridges.py --check --require-fresh`,
cargo and Lean, a phase-end gate), beside `cargo-test-wen-native-crates` (the tests of
`daoli-wen-ti`, `daoli-wen-li`, `daoli-wen-skin`, `daoli-wen-referee`).

Cone namespaces are named by theorem, so adding or removing a pure theorem upstream renames no
bridge; a bridge's names change only when its own law is renamed, or when the law stops having a
cone of its own (it becomes declared by `WenCone.tier5_emergence_master`), which the `exported_as`
check reports.

Adding a bridge: copy `AgreeRefutesClosedCert.lean`, add data bridges for the exported namespace of
the Wen law's cone to `Common.lean` if it is a new one (the namespace is `WenCone.<law>`, the law's
English name; a law without a cone of its own shows up in the `exported_as` check),
restate both statements with named binders (the Wen statement's binder names are the Wen source's),
fill the entries and the `spec`, run the verifier.

## Grades of correspondence (for later bridges)

The independent review of the first bridge proposed three grades, to be recorded per bridge in the
ledger once a bridge needs a grade other than (b). Not implemented yet.

- **(a) Same sentence.** The Dao type is the image of the exported Wen type under the dictionary of
  data bridges, checked syntactically by the guard, with the correspondence computed by position
  instead of declared. For definitions such as `Box` and `Closed`, the translated Wen body equals
  the Dao body, which is stronger than an iff and needs no proof. 闭蕴破证 meets this grade
  (`hAgree`, `hYes` are syntactic identity; the rest are data bridges under congruence).
- **(b) Equivalent sentence.** What is built now: entry-wise iff by a theorem-free, axiom-free
  proof, extended later with an explicit permutation of carriers and premises, many-to-one entries
  (one premise `A ∧ B` against two premises) and a leaf map. A real proof such as `¬ ∃` against
  `∀ ¬` belongs here, not under (a).
- **(c) Instance or strengthening**, needed for the many wen-core laws stated at `Type 0`: a
  recorded substitution from Wen carriers to Dao carrier terms; each Dao premise instance derived
  from the Wen premises, and the Wen conclusion from the Dao conclusion instance; one transport
  only, with its direction and what was specialised recorded; non-vacuity by the usage reading
  (the glue for each conclusion leaf must use the Dao conclusion and must not reach the Wen
  theorem).

## Status

| bridge | Wen law | Dao theorem | status |
|---|---|---|---|
| `AgreeRefutesClosedCert` | 闭蕴破证 `agree_refutes_closed_cert`, unit `C1-OBS-P1`, `wen/wen-native/01_c1_four_laws.wenz` (export `WenCone.agree_refutes_closed_cert.DaoliKernelV2Export`) | `Dao.Core.Observation.agreeRefutesClosedCert` | verified (export freshness checked; Dao sources match): 5 data bridges, 5 entry-wise equivalences with their types checked against the entries, both transports with their provenance checked, 21 theorems axiom-free by `collectAxioms` (16 `#print axioms` lines); usage cross-check agrees (no unused premise; leaves `1` {hAgree, hNo, hClosed}, `21` {hAgree, hYes, hClosed}, `22` all four) |
| — | none found | `Dao.Core.Observation.readsOffIffFibers` | no counterpart: neither `wen/wen-native/*.wenz` nor `wen/wen-core/*.wenc` states "a `Q → Prop` decoder exists iff `P` respects the fibers of `q`". Nearest relatives (not the same sentence): `场像不尽|field_image_never_equals_exhaustive_field` (wen-core `04_c4_complete_tree.wenc`, the negative half phrased with `Closed` certificates, close to `fiberSplitRefutesReadsOff`), `归契属泛|quot_universal_factor` (wen-core `03_c3_compression_and_iso.wenc`, function factorization through a quotient with a section, `Type 0`), `编精|ct_exact_factor` (wen-core `03_c3_compression_and_iso.wenc`, code equality iff fibre agreement, a structure field at `Type 0`) |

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
