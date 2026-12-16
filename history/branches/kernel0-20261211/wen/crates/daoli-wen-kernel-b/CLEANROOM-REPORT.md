> Brought into the repository unchanged except for test paths (the contract files now come from `wen/spec/kernel_vectors/law-1r3`, `wen/tests/kernel0/closed_cert` and `docs/design/wen-unification/SPEC-0.zh.md`), the package name and a temporary directory for the journal test. The clean room's own history is kept at `refs/salvage/kernel0-cleanroom-kernel-b`. Paths in this report that pointed at `contract/` now point at the repository's copies.

# Wen law 1, revision 3 · Checker B

**All 597 revision-3 vectors passed. All 13 closed-certificate fixtures passed. There were zero disagreements with the recorded expectations.** The initial three-slice offline Cargo test command took **5.60 seconds** on this machine. It ran 16 library tests and 14 integration tests, with no failures, ignored tests or filtered tests.

Checker B admitted all eight items in the 闭蕴破证 manifest, both together and one at a time. It reproduced each committed receipt of the accepting manifest at its original snapshot. The variant with the wrong proof reached typing and returned `refused.type`. Its staged items acquired no committed receipts and its store head stayed at the original snapshot.

The authority was the supplied revision, with the vector-format description and settled ambiguities supplied alongside it. The Git blob of the local Chinese text is `b0bffdd7c658c6a81cdc52c3f5600d09c04820b2`, matching `LAW.json`. The contract tree is identical to its clean-room baseline. The Rust 2021 package has no dependencies. Both crate roots forbid unsafe code. Its SHA-256, canonical walk, level comparison, substitutions, family derivations and conversion are implemented in this crate. [Package](Cargo.toml) · [Slice 1](CLEANROOM-REPORT.md) · [Slice 2](CLEANROOM-REPORT.md)

## Conformance results

A pass includes an expected refusal, malformed record, exhaustion or unsupported input when the checker produced the specified outcome and reason. The inventory at the end gives the individual vector IDs.

| Kind | Revision 3 pass | Fail | Disagreement | Closed certificate pass | Fail | Disagreement |
|---|---:|---:|---:|---:|---:|---:|
| Law | 1 | 0 | 0 | 0 | 0 | 0 |
| Item | 151 | 0 | 0 | 9 | 0 | 0 |
| Frame | 181 | 0 | 0 | 2 | 0 | 0 |
| Run | 185 | 0 | 0 | 2 | 0 | 0 |
| Receipt | 37 | 0 | 0 | 0 | 0 | 0 |
| Reply | 37 | 0 | 0 | 0 | 0 | 0 |
| Lean evidence | 5 | 0 | 0 | 0 | 0 | 0 |
| **Total** | **597** | **0** | **0** | **13** | **0** | **0** |

The standalone text pin is additional to the 597. The closed-certificate manifest is itself one of the two frame fixtures. Its two runs specify outcomes, subjects and cones. They supply no standalone receipt or reply byte fixture. Both runs also passed native reply encoding and decoding.

| Operation status | Revision 3 | Closed certificate |
|---|---:|---:|
| Committed | 80 | 1 |
| Item stop | 81 | 1 |
| Probe answered | 12 | 0 |
| Frame malformed | 9 | 0 |
| Frame refused | 1 | 0 |
| Frame unsupported | 2 | 0 |

The tests read the fixtures at runtime. They construct each setup snapshot by admission, compare the resulting head, check item and probe outcomes, and verify the logged bytes, length and manifest wherever an attempt is specified. The rollback follow-up runs against the same store after its failed operation. All 37 reply bodies and outer wire strings matched byte for byte. This includes the embedded probe answer where supplied. Of the 37 receipt encodings, 31 decoded successfully. The six malformed encodings returned the specified reasons. Three of five Lean encodings decoded successfully and both invalid counts returned `malformed.bound`. The tests also checked the domain-prefixed preimages, digests, raw byte mutations, recorded comparison pairs and §8.4 worked examples. [Corpus tests](tests/vectors.rs) · [Run tests](tests/support/runs.rs) · [Evidence tests](tests/support/evidence.rs)

**Fixture identity and budgets.** VECTORS-README §2.5 specifies the name `vector`, version `0`, and illustrative budget fields for its encodings. The byte comparisons start with B’s actual operation result and substitute only the fixture name, version and budget measurements. Operation status, reason, head, manifest, frame, subject, ordinal, commit flag, selected cone and inferred type bytes all come from the checker. Live receipts take their checker identity from the fixed protocol constants `CHECKER_NAME` (`wen-kernel-b`) and `CHECKER_VERSION` (currently `0.2.0`). The version field includes the active limits, and the budget fields record actual fuel measurements. The tests also round-trip those live replies for every run. [Vector format](../../spec/kernel_vectors/README.md)

## Operating the checker

From `wen-kernel-b/`, build with `CARGO_NET_OFFLINE=true cargo build --locked --offline -j 1`. The executable reads consecutive `u32`-length-prefixed requests on standard input and writes one `u64`-length-prefixed reply per request on standard output. Both lengths are little-endian. The default journal directory is `.wen-kernel-b-store` in the process working directory. Use `--journal DIRECTORY` to choose its location or `--memory` for a temporary session. Clean EOF between frames ends the session. A partial outer length gives a transport error. EOF after a complete length receives a protocol reply. [Stream entry point](src/main.rs)

- **Store and selection.** Each operation sees one snapshot. For each reached face, the checker uses an explicitly selected snapshot root, otherwise the earliest snapshot root, otherwise the earliest root staged earlier in this manifest. It follows references in both segments of the selected root. It checks cycles against the union of edges from every root. Re-admission checks the item again and advances the head even when the item table already contains those bytes. [Store](src/store.rs)
- **Failures and cones.** The checker resolves every available syntactic reference for the cone and omits the subject. The listed cone is in strictly increasing face order. The first face beyond the fixed bound stops the operation before typing. Item malformation, segment size and cone overflow produce the four-byte unlisted marker. An empty listed cone encodes count zero. Earlier staged successes in a semantic stop carry commit flag zero. [Cones and evidence](src/evidence.rs)
- **Durability.** The journal stores the complete successful frame, including its original item segments, new head and receipts as one transaction. Failed admissions and frame errors go into a separate attempts directory. The attempt key is the snapshot head and frame digest. Each occurrence survives. Oversized frames retain their declared length and digest. Short frames retain the bytes that arrived and the original length. Completed probes produce a reply without a log entry. The server holds an exclusive writer lock, syncs and publishes the transaction before replying, and recovers the snapshot by replaying published records. [Journal](src/journal.rs)
- **Receipt replay.** History supports retrieval by frame digest, by attempt key and by committed receipt digest. To check an external claim, B rebuilds the named snapshot, checks the original frame digest, then executes the complete frame with its original selection and budget. It compares every receipt field except the two recorded fuel measurements. An uncommitted receipt cannot provide evidence. [History and replay](src/history.rs)
- **Probes.** Both probes share the native inference and conversion code. Inference returns the canonical encoding of §12.3’s syntactic type or its unrepresentable marker. Conversion distinguishes unequal types, nonconvertible terms of one type, and convertible terms. Every probe reply contains an outcome, reason string and consumed fuel. The encoder and decoder distinguish a probe error inside status five from an error in the frame itself. [Typing](src/typing.rs) · [Reply codec](src/reply.rs)

## Checker-carried tests under rule 12.13

| Required check | Observation |
|---|---|
| Private recursor judgment | A counter inside the successful sort judgment observes the synthesized recursor term while the private family environment is active. Both visibility cases increment it. The run harness also checks the count for each accepted family with a supplied description. |
| Injected digest collision | A test hash maps different face and root preimages to the same digest. The real frame preflight passes unequal bytes to admission. Both snapshot and same-frame collisions yield `refused.collision`, preserve the original declarations and record both full preimages. Resubmitting the failed frame adds another attempt under the same key. |
| Injected cone bound | With bound one, inputs that otherwise pass, fail typing or cross the internal depth limit stop at `unsupported.cone`, consume zero fuel and encode `FFFFFFFF`. The store remains at its prior head. Separate cases exercise precedence over an unresolved reference and exhaustion, a public reference with oversized hidden bytes, and a frame cut inside its first public segment. Reply bytes and attempt records are checked. |

The restart test leaves a partially written temporary transaction beside committed history, reopens the journal and verifies the recovered head, attempts and receipts. It also checks writer exclusion and refusal to open a damaged published record. The executable test submits several requests through one pipe and checks their concatenated replies. [Checker-carried tests](src/store_tests.rs) · [Restart and stream tests](tests/support/journal.rs)

## Coverage boundaries

| Sections | Implemented in B | Work outside this checker |
|---|---|---|
| 1–2 | The seven term rules, universe polymorphism, equality and inequality over all valuations within the stated limits, capture-avoiding substitution, WHNF conversion with β, ζ, transparent δ, derived ι and function η, and budgeted outcomes. | Rule 1.10 migration of old constrained declarations. Rule 2.4 leaves common fuel accounting open. The calculus has no cumulativity or proof irrelevance. |
| 3 | Description admission, both environments, derived constructor and recursor types, field-universe checks, large-elimination decision, private recursor checking and derived ι. Tests include hand-written expected types and reductions. | Translation and expressibility audits for the historical family corpus. The supplied law-1 descriptions are the accepted input language. |
| 4 | Native opacity of definitions and families, hidden-body checking, discriminator rules and selector visibility. The evidence codec preserves the opaque bit. | Generating Lean source, verifying opacity in an export, and invoking a Lean toolchain under rules 4.5 and 4.7. |
| 6 | Typed posits, exact sets from both segments, support, wall labels and the restriction on dependence on a heard posit. | The policy side table in rule 6.7, legacy bridges, migration of the firewall theorems, and library-level boundary proofs. |
| 8 | Revision-3 canonical bytes, identities, root variants, union-cycle checks, ordered selection, serialized operations, durable commit and attempt logs, head chain and replay. | Legacy identity migration and collision inventory, cross-law succession, defect registry, revision freezing and release governance. B implements the one provisional law identifier pinned in the contract. |
| 12 | One independent native key, checked native receipts, selection compatibility of replayed evidence, both evidence codecs, the reply protocol, both probes and the three self-tests. | Running the other key, issuing two-key badges, source-fidelity judgments, retired-version policy, legacy-referee comparisons and randomized differential testing between keys. Lean vectors exercise the codec and its recorded fields. Actual Lean export and execution require an exporter and toolchain. |

B's default byte limits are 16 MiB per public segment, hidden segment and input probe record, and 64 MiB per frame. The library accepts other valid profiles. Semantic limits and fuel choices are specified below under B7 and B8. Journal recovery is pinned to the producing checker and profile. Moving persisted evidence across checker versions requires the relevant version for replay. Restart tests exercised interrupted publication and corrupt-record detection on this filesystem. Physical power-loss testing was outside this run.

## Verification

Rust and Cargo were both version 1.100.1. The phase-end load averages were 10.91, 8.92 and 8.81. Process-list access was denied by the sandbox. The build used one job and the tests used one thread. Focused checks preceded the single full phase-end run. The full suite ran offline, including the SHA-256 known answers, derivation tests, both fixture directories and the binary transport test. Cargo reported 0.33 seconds for the library tests and 2.98 seconds for the integration tests. **Wall time was 5.60 seconds** including incremental test compilation and Cargo overhead, measured after the standalone development build. The binary and doc-test targets had no additional unit or documentation tests.

```sh
cd wen-kernel-b
CARGO_NET_OFFLINE=true cargo build --locked --offline -j 1
CARGO_NET_OFFLINE=true cargo test --locked --offline -j 1 -- --test-threads=1 --nocapture
```

The clean-room repository uses `history.git/` as its Git directory and the clean-room root as its work tree. Inspect its commits with `git --git-dir=history.git log --oneline`. The sandbox protected the conventional `.git` path during slice 1. No network access or external checker was used.

## Specification questions

The following entries reproduce the complete [question register](SPEC_QUESTIONS.md). No vector requires a competing verdict or a deciding sentence to adjudicate a disagreement.

### B1. Competing faults inside one record

Rules 2.5 and 8.23(3) fix the order across records and between the size, decoding and duplicate checks. Within a single malformed record, a reader could report the earliest offending byte or the first violated condition found during a structural pass. Rule 2.5 allows a reason belonging to any genuine fault of that input. B checks wire tags, counts, levels and index ranges on reading, then checks loose bounds at root uses and compares the reconstructed segments. A cutoff after 256 unary level constructors can already require a child at forbidden depth 257. B reports `malformed.level-depth` at that point.

### B2. Index range and noncanonical structure

Section 8.3.4 requires rejection for an out-of-range slot, a forward child and an invalid loose bound. The text specifies the malformed outcome but does not name an individual code for each index error. One could group all three under scope. B uses `malformed.noncanonical` for node-table address and ordering violations, following the meaning of “孩子的下标不小于自己的下标” in the canonical-walk paragraph. It uses `malformed.scope` when an address is valid but the denoted term requires more binders than its slot supplies. The `public-hidden-slot` and `loose-bound` runs exercise this distinction.

### B3. A posit list containing its own face

Section 8.3.5 says “严格升序，按 32 字节的无符号字典序；不含自己”. Rule 6.4 also treats self-exclusion as a consequence of the face being inside its own preimage. A reader could leave the issue to the later exact-set check or explicitly enforce the record constraint. B enforces self-exclusion when the canonical public bytes are available. It uses `malformed.noncanonical` for a sorted list containing the resulting face, reserving `malformed.posit-order` for an ordering violation. No supplied input realizes this SHA-256 fixed point.

### B4. An incomplete outer length

Rule 8.24 specifies the reply for EOF after a declared length L and before all L bytes arrive. It gives no frame or digest for zero to three bytes of the length prefix itself. A transport could synthesize an empty truncated frame or report a framing I/O error. B returns `UnexpectedEof` from the stream reader. Until all four bytes arrive, there is no L and no identifiable frame body to hash.

### B5. An unordered selection face followed by a short root

Rule 8.24(5) orders frame faults by reading. Section 8.3.8 writes the face before the root, while calling the two a selection pair. A reader could validate an entire pair before comparing it with the preceding pair. B compares the face as soon as its 32 bytes arrive. At that point a repeated or descending face already determines `malformed.frame-selection`, including when its root is short.

### B6. A wrong probe count followed by a short slot list

Section 12.3 requires the operation's exact operand count and a complete record. If q is wrong and the remaining list is short, either arity or truncation identifies a genuine defect. B reports `malformed.probe-arity` upon reading q, before consuming that list. The operation and q suffice to decide this condition.

### B7. Fuel units and evaluation order

Rules 2.3 and 2.4 allow implementation-specific accounting. B charges typing, conversion, weak-head reduction and nontrivial rewrites. Checker 0.2.0 also charges each visited node during computed-level validation, substitution, structural equality, positivity, imax guard discovery and collection of maxima in valuation cases. It charges visiting binders and stripping pending application arguments. Operations share the frame's budget. Exhaustion spends the remaining grant and gives `exhausted.fuel`. Wire decoding and canonicality, reference resolution, cone construction and exact-set comparison are structural checks and consume zero fuel. The version identifies this schedule for replay.

### B8. Limits on internal typing calculations

Rules 1.5 and 8.20 permit implementation-specific semantic limits. Checker 0.2.0 bounds a materialized term at height 1,024, genuine judgment nesting at 512, and each computed level at depth 1,024 and 32,768 nodes. Telescopes and spines are traversed by loops. A literal telescope fits at most 1,023 binders. A description requires parameters + indices + constructors + 2 ≤ 1,024, at most 1,024 fields per constructor and at most 1,024 local binders per recursive field. Its synthesized terms must also fit. This keeps both the stored expressions and the derived recursor bounded. Level comparison branches on at most 12 distinct guard parameters after its equality and zero shortcuts. A semantic limit gives `unsupported.limit`. The wire depth of 256 and the `infer_closed` unrepresentable answer retain their law-defined meanings. Semantic work uses one scoped 64 MiB worker stack at a time. The default byte limits are 16 MiB per public segment, hidden segment and probe record, and 64 MiB per frame. Each receipt records the active profile.

### B9. Simultaneous semantic defects

Rules 2.5, 6.4, 6.6 and 8.23 fix the pre-typing sequence and allow the order of semantic failures to depend on the checker. A record could, for example, both omit a posit and have an ill-typed body. After resolution, the cone limit, unresolved references, cycles and collisions, B checks equality with the computed posit set, the heard-posit restriction, then the declaration. A hidden definition's signature and body are checked before its typed discriminator condition. This uses facts already available from the checked dependencies and makes each stop reproducible. Within a family, field and result-index typing precede the universe-bound check, as required by rule 3.4.

### B10. Reason codes for inconsistent evidence

Section 12.2 names codes for the cone bound, cone order, length of a string and invalid UTF-8. It also requires the reason to agree with the outcome, fuel use to fit the grant and a committed receipt to be an acceptance. It leaves the particular malformed codes for violations of these last conditions open. B treats an unknown code or a mismatched outcome as `malformed.tag`, invalid numeric fuel as `malformed.bound` and an inconsistent commit flag as `malformed.flag`. A reason containing a non-ASCII character gives the explicitly prescribed `malformed.utf8`. B checks envelope metadata for agreement between its receipts. Inconsistent repeated metadata and out-of-order ordinals give `malformed.noncanonical`. These choices reuse the codes for the failing fields.

### B11. Publishing a transaction on disk

Rule 8.23(6–7) defines what must survive restart and which failures belong to the external attempt log. It leaves the local storage format and crash boundary to the implementation. A checksummed record with an end marker in a single file, or a separate atomically published file for each operation, could satisfy the rule. B uses a file per operation. It syncs the complete file, renames it under a writer lock into the published sequence, and syncs the containing directory before returning a reply. It keeps commits and attempts in sibling directories. Recovery ignores an unpublished temporary file, checks each published checksum and replays each record with its saved profile. A damaged published record stops recovery. This distinguishes interrupted writes from damaged durable history.

### B12. Answered probes and the attempt log

Rule 8.23(7) calls for recording failed admissions and frame-level failures. Rule 12.11 requires a read-only probe to leave the snapshot identical. A service could keep an additional trace of all requests, including probes whose operand fails to type. B treats status `0x05` as an answered query in every case and emits its wire answer without adding an entry to either journal. A probe request that fails at the frame layer receives the frame error and creates an attempt. This follows the status boundary in rule 8.24.

### B13. Decoding a probe answer in isolation

Rule 8.24 gives a probe answer one status and binds it to the request digest. In §12.3, both probe operations use payload tags zero and one with different meanings. A decoder could expose uninterpreted payload bytes until the request is available, or take the operation as an argument. B's typed reply decoder takes the request's probe operation for status `0x05`. Its stream server already knows that operation. This gives tags zero and one the meaning fixed by the request.

## Source lines

Counts are physical lines, including comments and blank lines. Paths are relative to the crate.

| Rust source file | Lines |
|---|---:|
| [src/derivation_tests.rs](src/derivation_tests.rs) | 297 |
| [src/evidence.rs](src/evidence.rs) | 203 |
| [src/expr.rs](src/expr.rs) | 202 |
| [src/family.rs](src/family.rs) | 168 |
| [src/frame.rs](src/frame.rs) | 282 |
| [src/history.rs](src/history.rs) | 62 |
| [src/identity.rs](src/identity.rs) | 70 |
| [src/item.rs](src/item.rs) | 287 |
| [src/journal.rs](src/journal.rs) | 119 |
| [src/lib.rs](src/lib.rs) | 27 |
| [src/main.rs](src/main.rs) | 26 |
| [src/reply.rs](src/reply.rs) | 162 |
| [src/sha256.rs](src/sha256.rs) | 125 |
| [src/store.rs](src/store.rs) | 345 |
| [src/store_tests.rs](src/store_tests.rs) | 456 |
| [src/syntax.rs](src/syntax.rs) | 103 |
| [src/table.rs](src/table.rs) | 183 |
| [src/typing.rs](src/typing.rs) | 367 |
| [src/universe.rs](src/universe.rs) | 232 |
| [src/wire.rs](src/wire.rs) | 115 |
| [tests/support/description.rs](tests/support/description.rs) | 129 |
| [tests/support/evidence.rs](tests/support/evidence.rs) | 143 |
| [tests/support/journal.rs](tests/support/journal.rs) | 107 |
| [tests/support/json.rs](tests/support/json.rs) | 120 |
| [tests/support/mod.rs](tests/support/mod.rs) | 65 |
| [tests/support/runs.rs](tests/support/runs.rs) | 205 |
| [tests/vectors.rs](tests/vectors.rs) | 426 |
| **Total** | **5,026** |

## Vector inventory

Every ID below passed. Rows group the IDs by kind and contract case.

### Revision 3

| Kind | Case | Passing vector IDs |
|---|---|---|
| law | C00 | `law-id` |
| item | C01 | `eq`, `nat`, `nat-structural`, `obs`, `obs-refl`, `one` |
| item | C02 | `j-template`, `legacy-j`, `len-cons`, `map-cons`, `path`, `path-capture`, `path-capture-wrong`, `path-elim-type`, `path-false`, `path-ih`, `plen-step`, `q`, `q-false`, `q-ih`, `tree`, `tree-false`, `tree-ih`, `tree-size`, `vec`, `vec-false`, `vec-ih` |
| item | C02b | `bool`, `bool-struct`, `dbool`, `dbool-struct`, `wrong-boolean` |
| item | C03 | `shared-once`, `shared-tree` |
| item | C04 | `two` |
| item | C06 | `obs-refl-beta` |
| item | C07 | `proof-x` |
| item | C08 | `one-hidden`, `refl-shown` |
| item | C09 | `different-obs`, `obs-copy`, `obs-two`, `same-obs` |
| item | C10 | `posits-extra` |
| item | C11 | `posits-missing` |
| item | C11b | `hidden-use`, `inherited`, `inherited-missing`, `obs-statement`, `one-edge`, `one-edge-missing` |
| item | C12 | `hidden-data-no-disc`, `hidden-family-no-disc`, `hidden-proof-disc`, `shown-def-disc` |
| item | C12b | `cross-family` |
| item | C13 | `hidden-user`, `same-data-a`, `same-data-b` |
| item | C14 | `self-proof` |
| item | C14b | `via-helper` |
| item | C14c | `bad-family-base`, `negative-self` |
| item | C15 | `late-lemma`, `late-proof` |
| item | C16 | `first-self-hidden`, `first-self-shown` |
| item | C16b | `nil-length` |
| item | C17 | `hidden-rec`, `hidden-vec` |
| item | C18 | `box-levels`, `box-swapped`, `poly-box` |
| item | C19 | `empty-obs` |
| item | C20 | `about-heard`, `heard`, `heard-about-obs`, `uses-heard` |
| item | C21 | `proof-y` |
| item | D01 | `small-data-motive`, `small-extra-level`, `small-iota`, `small-p` |
| item | D02 | `dependent-capture`, `dependent-iota`, `dependent-swap`, `dependent-tree` |
| item | D03 | `opaque-client`, `opaque-ctor`, `opaque-empty`, `opaque-rec`, `opaque-single` |
| item | D04 | `no-cumulativity`, `poly-k`, `poly-k-swap`, `universal-bound` |
| item | D06 | `let-heard`, `let-observation`, `let-omitted` |
| item | D07 | `a-via-b`, `a-zero`, `b-via-a`, `b-zero`, `third-root` |
| item | P03 | `add` |
| item | R01 | `cut-face`, `cut-last` |
| item | R02 | `extra-hidden`, `extra-public` |
| item | R03 | `ctor-of-def`, `ctor-two`, `selector-tag` |
| item | R04 | `field-tag`, `legacy-fix`, `legacy-inductive`, `legacy-self` |
| item | R05 | `free-level`, `free-param`, `free-rec-index`, `free-signature` |
| item | R06 | `cross-segment-dup`, `duplicate-node`, `duplicate-posits`, `postorder`, `prop-arrow`, `public-hidden-slot`, `reversed-posits`, `shared-sort`, `two-obs-type`, `unreachable`, `visibility-flag` |
| item | R07 | `deep-level`, `level-imax`, `level-max`, `level-u` |
| item | R08 | `absent` |
| item | R09 | `eq-no-level`, `rec-no-level` |
| item | R10 | `field-too-high` |
| item | R11 | `fuel-chain` |
| item | R12 | `levels-255`, `levels-256`, `loose-bound`, `rec-levels-256`, `rec-levels-257`, `universe-count` |
| item | R14 | `oversize`, `oversize-hidden` |
| item | R15 | `atomic-bad`, `atomic-good`, `atomic-user` |
| frame | C01 | `before-proof-frame`, `examples-frame` |
| frame | C02 | `indexed-families-frame`, `j-template-frame`, `legacy-j-frame`, `len-cons-frame`, `map-cons-frame`, `path-capture-frame`, `path-capture-wrong-frame`, `path-elim-type-frame`, `path-false-frame`, `path-ih-frame`, `plen-step-frame`, `q-false-frame`, `q-ih-frame`, `tree-false-frame`, `tree-ih-frame`, `tree-size-frame`, `vec-false-frame`, `vec-ih-frame` |
| frame | C02b | `booleans-frame`, `dbool-struct-frame`, `wrong-boolean-frame` |
| frame | C03 | `shared-once-frame`, `shared-tree-frame` |
| frame | C04 | `siblings-inserted-frame`, `siblings-short-frame` |
| frame | C05 | `order-ab-frame`, `order-ba-frame` |
| frame | C06 | `obs-refl-beta-frame`, `proof-replay-frame` |
| frame | C07 | `select-a-frame`, `select-b-frame`, `staged-default-frame` |
| frame | C08 | `visibility-frame` |
| frame | C09 | `different-obs-frame`, `observations-frame`, `same-obs-frame` |
| frame | C10 | `posits-extra-frame` |
| frame | C11 | `posits-missing-frame` |
| frame | C11b | `hidden-use-frame`, `inherited-frame`, `inherited-missing-frame`, `obs-statement-frame`, `one-edge-frame`, `one-edge-missing-frame` |
| frame | C12 | `family-disc-frame`, `hidden-data-no-disc-frame`, `hidden-family-no-disc-frame`, `hidden-proof-disc-frame`, `shown-def-disc-frame` |
| frame | C12b | `cross-family-frame` |
| frame | C13 | `hidden-user-a-frame`, `hidden-user-b-frame`, `intentional-frame` |
| frame | C14 | `self-proof-frame` |
| frame | C14b | `helper-frame`, `via-helper-frame` |
| frame | C14c | `before-negative-frame`, `negative-self-frame` |
| frame | C14d | `same-frame-cycle-frame` |
| frame | C15 | `late-lemma-frame`, `late-proof-frame` |
| frame | C16 | `first-self-hidden-frame`, `first-self-shown-frame` |
| frame | C16b | `staged-vec-frame` |
| frame | C17 | `hidden-rec-frame`, `hidden-vec-frame` |
| frame | C18 | `box-deps-frame`, `box-levels-frame`, `box-swapped-frame`, `poly-box-frame` |
| frame | C19 | `support-self-frame` |
| frame | C20 | `about-heard-frame`, `heard-about-obs-frame`, `heard-frame`, `uses-heard-frame` |
| frame | C21 | `outer-a-frame`, `outer-b-frame` |
| frame | D01 | `small-data-motive-frame`, `small-extra-level-frame`, `small-iota-frame`, `small-p-frame` |
| frame | D02 | `dependent-capture-frame`, `dependent-iota-frame`, `dependent-swap-frame`, `dependent-tree-frame` |
| frame | D03 | `opaque-client-frame`, `opaque-client-selected-frame`, `opaque-ctor-frame`, `opaque-empty-frame`, `opaque-rec-frame`, `opaque-single-frame` |
| frame | D04 | `no-cumulativity-frame`, `poly-k-frame`, `poly-k-swap-frame`, `universal-bound-frame` |
| frame | D05 | `eta-functions-frame`, `relevant-proofs-frame` |
| frame | D06 | `let-heard-frame`, `let-observation-frame`, `let-omitted-frame` |
| frame | D07 | `a-first-frame`, `a-last-frame`, `b-first-frame`, `b-last-frame`, `cycle-base-frame`, `snapshot-explicit-frame`, `snapshot-first-frame` |
| frame | D08 | `decode-before-duplicate-frame` |
| frame | P02 | `infer-succ-frame` |
| frame | P03 | `add-frame`, `conv-add-frame` |
| frame | P04 | `open-universe-frame` |
| frame | P05 | `depth-imax-zero-frame`, `depth-limit-frame` |
| frame | P06 | `different-types-frame` |
| frame | P07 | `three-operands-frame`, `two-operands-frame` |
| frame | P08 | `let-values-frame` |
| frame | P09 | `ill-typed-frame` |
| frame | R01 | `cut-face-frame`, `cut-last-frame` |
| frame | R02 | `extra-hidden-frame`, `extra-public-frame` |
| frame | R03 | `ctor-of-def-frame`, `ctor-two-frame`, `rec-of-hidden-frame`, `selector-tag-frame` |
| frame | R04 | `field-tag-frame`, `legacy-fix-frame`, `legacy-inductive-frame`, `legacy-self-frame` |
| frame | R05 | `free-level-frame`, `free-param-frame`, `free-rec-index-frame`, `free-signature-frame` |
| frame | R06 | `cross-segment-dup-frame`, `duplicate-node-frame`, `duplicate-posits-frame`, `postorder-frame`, `prop-arrow-frame`, `public-hidden-slot-frame`, `reversed-posits-frame`, `shared-sort-frame`, `two-obs-type-frame`, `unreachable-frame`, `visibility-flag-frame` |
| frame | R07 | `deep-level-frame`, `level-imax-frame`, `level-syntax-frame` |
| frame | R08 | `absent-frame` |
| frame | R09 | `eq-no-level-frame`, `rec-no-level-frame` |
| frame | R10 | `field-too-high-frame` |
| frame | R11 | `enough-fuel-frame`, `no-fuel-frame` |
| frame | R12 | `levels-255-frame`, `levels-256-frame`, `loose-bound-frame`, `rec-levels-256-frame`, `rec-levels-257-frame`, `universe-count-frame` |
| frame | R13 | `duplicate-pair-frame`, `eof-before-trailing-frame`, `frame-size-frame`, `frame-suffix-frame`, `interleaved-duplicates-frame`, `mid-public-frame`, `missing-selection-frame`, `outer-complete-frame`, `outer-eof-frame`, `selection-order-frame`, `short-header-frame`, `unknown-law-frame`, `unknown-op-frame`, `zero-items-frame` |
| frame | R14 | `oversize-frame`, `oversize-hidden-frame` |
| frame | R15 | `after-rollback-frame`, `atomic-frame` |
| run | C01 | `before-proof-run`, `examples-run` |
| run | C02 | `indexed-families-run`, `j-template-run`, `legacy-j-run`, `len-cons-run`, `map-cons-run`, `path-capture-run`, `path-capture-wrong-run`, `path-elim-type-run`, `path-false-run`, `path-ih-run`, `plen-step-run`, `q-false-run`, `q-ih-run`, `tree-false-run`, `tree-ih-run`, `tree-size-run`, `vec-false-run`, `vec-ih-run` |
| run | C02b | `booleans-run`, `dbool-struct-run`, `wrong-boolean-run` |
| run | C02c | `closed-cert-corpus` |
| run | C03 | `shared-once-run`, `shared-tree-run` |
| run | C04 | `siblings-inserted-run`, `siblings-short-run` |
| run | C05 | `order-ab-run`, `order-ba-run` |
| run | C06 | `obs-refl-beta-run`, `proof-replay-run` |
| run | C07 | `select-a-run`, `select-b-run`, `staged-default-run` |
| run | C08 | `visibility-run` |
| run | C09 | `different-obs-run`, `observations-run`, `same-obs-run` |
| run | C10 | `posits-extra-run` |
| run | C11 | `posits-missing-run` |
| run | C11b | `hidden-use-run`, `inherited-missing-run`, `inherited-run`, `obs-statement-run`, `one-edge-missing-run`, `one-edge-run` |
| run | C12 | `family-disc-run`, `hidden-data-no-disc-run`, `hidden-family-no-disc-run`, `hidden-proof-disc-run`, `shown-def-disc-run` |
| run | C12b | `cross-family-run` |
| run | C13 | `hidden-user-a-run`, `hidden-user-b-run`, `intentional-run` |
| run | C14 | `self-proof-run` |
| run | C14b | `helper-run`, `via-helper-run` |
| run | C14c | `before-negative-run`, `negative-self-run` |
| run | C14d | `same-frame-cycle-run` |
| run | C15 | `late-lemma-run`, `late-proof-run` |
| run | C16 | `first-self-hidden-run`, `first-self-shown-run` |
| run | C16b | `staged-vec-run` |
| run | C17 | `hidden-rec-run`, `hidden-vec-run` |
| run | C18 | `box-deps-run`, `box-levels-run`, `box-swapped-run`, `poly-box-run` |
| run | C19 | `support-self-run` |
| run | C20 | `about-heard-run`, `heard-about-obs-run`, `heard-run`, `uses-heard-run` |
| run | C21 | `outer-a-run`, `outer-b-run` |
| run | D01 | `small-data-motive-run`, `small-extra-level-run`, `small-iota-run`, `small-p-run` |
| run | D02 | `dependent-capture-run`, `dependent-iota-run`, `dependent-swap-run`, `dependent-tree-run` |
| run | D03 | `opaque-client-replay-run`, `opaque-client-run`, `opaque-client-selected-run`, `opaque-ctor-run`, `opaque-empty-run`, `opaque-rec-run`, `opaque-single-run` |
| run | D04 | `no-cumulativity-run`, `poly-k-run`, `poly-k-swap-run`, `universal-bound-run` |
| run | D05 | `eta-functions-run`, `relevant-proofs-run` |
| run | D06 | `let-heard-run`, `let-observation-run`, `let-omitted-run` |
| run | D07 | `a-first-run`, `a-last-run`, `b-first-run`, `b-last-run`, `cycle-base-run`, `snapshot-explicit-run`, `snapshot-first-run` |
| run | D08 | `decode-before-duplicate-run` |
| run | D09 | `hidden-size-attempt-run`, `truncated-attempt-run` |
| run | P02 | `infer-succ-run` |
| run | P03 | `add-run`, `conv-add-run` |
| run | P04 | `open-universe-run` |
| run | P05 | `depth-imax-zero-run`, `depth-limit-run` |
| run | P06 | `different-types-run` |
| run | P07 | `three-operands-run`, `two-operands-run` |
| run | P08 | `let-values-run` |
| run | P09 | `ill-typed-run` |
| run | R01 | `cut-face-run`, `cut-last-run` |
| run | R02 | `extra-hidden-run`, `extra-public-run` |
| run | R03 | `ctor-of-def-run`, `ctor-two-run`, `rec-of-hidden-run`, `selector-tag-run` |
| run | R04 | `field-tag-run`, `legacy-fix-run`, `legacy-inductive-run`, `legacy-self-run` |
| run | R05 | `free-level-run`, `free-param-run`, `free-rec-index-run`, `free-signature-run` |
| run | R06 | `cross-segment-dup-run`, `duplicate-node-run`, `duplicate-posits-run`, `postorder-run`, `prop-arrow-run`, `public-hidden-slot-run`, `reversed-posits-run`, `shared-sort-run`, `two-obs-type-run`, `unreachable-run`, `visibility-flag-run` |
| run | R07 | `deep-level-run`, `level-imax-run`, `level-syntax-run` |
| run | R08 | `absent-run` |
| run | R09 | `eq-no-level-run`, `rec-no-level-run` |
| run | R10 | `field-too-high-run` |
| run | R11 | `enough-fuel-run`, `no-fuel-run` |
| run | R12 | `levels-255-run`, `levels-256-run`, `loose-bound-run`, `rec-levels-256-run`, `rec-levels-257-run`, `universe-count-run` |
| run | R13 | `duplicate-pair-run`, `eof-before-trailing-run`, `frame-size-run`, `frame-suffix-run`, `interleaved-duplicates-run`, `mid-public-run`, `missing-selection-run`, `outer-complete-run`, `outer-eof-run`, `selection-order-run`, `short-header-run`, `unknown-law-run`, `unknown-op-run`, `zero-items-run` |
| run | R14 | `oversize-hidden-run`, `oversize-run` |
| run | R15 | `after-rollback-run`, `atomic-run` |
| receipt | C07 | `receipt-x-a`, `receipt-x-b` |
| receipt | C21 | `inner-a`, `inner-b`, `outer-a`, `outer-b` |
| receipt | D07 | `a-last-receipt-0`, `b-last-receipt-0`, `snapshot-explicit-receipt-0`, `snapshot-explicit-receipt-1`, `snapshot-first-receipt-0`, `snapshot-first-receipt-1` |
| receipt | D08 | `decode-before-duplicate-receipt-2` |
| receipt | D09 | `hidden-size-attempt-receipt-0` |
| receipt | D10 | `replay-budget` |
| receipt | P01 | `receipt-cut`, `receipt-eq`, `receipt-nat`, `receipt-nat-structural`, `receipt-obs`, `receipt-obs-refl`, `receipt-one`, `receipt-rejected`, `receipt-staged`, `unlisted-cone-encoding` |
| receipt | R11 | `exhausted-receipt` |
| receipt | R13 | `duplicate-pair-receipt-1`, `interleaved-duplicates-receipt-2`, `outer-complete-receipt-0` |
| receipt | R14 | `oversize-receipt-0` |
| receipt | R16 | `cone-max-truncated`, `invalid-checker-name`, `listed-on-malformed`, `marker-on-accept`, `receipt-cone-bound`, `string-max`, `string-over` |
| reply | D05 | `eta-functions-reply`, `relevant-proofs-reply` |
| reply | D07 | `a-last-reply`, `b-last-reply`, `snapshot-explicit-reply`, `snapshot-first-reply` |
| reply | D08 | `decode-before-duplicate-reply` |
| reply | D09 | `hidden-size-attempt-reply`, `truncated-attempt-reply` |
| reply | P01 | `atomic-reply`, `cut-last-reply`, `examples-reply` |
| reply | P02 | `infer-succ-reply` |
| reply | P03 | `conv-add-reply` |
| reply | P04 | `open-universe-reply` |
| reply | P05 | `depth-imax-zero-reply`, `depth-limit-reply` |
| reply | P06 | `different-types-reply` |
| reply | P07 | `three-operands-reply`, `two-operands-reply` |
| reply | P08 | `let-values-reply` |
| reply | P09 | `ill-typed-reply` |
| reply | R11 | `no-fuel-reply` |
| reply | R13 | `duplicate-pair-reply`, `frame-size-reply`, `frame-suffix-reply`, `interleaved-duplicates-reply`, `mid-public-reply`, `missing-selection-reply`, `outer-complete-reply`, `outer-eof-reply`, `selection-order-reply`, `short-header-reply`, `unknown-law-reply`, `unknown-op-reply`, `zero-items-reply` |
| reply | R14 | `oversize-reply` |
| lean | D10 | `lean-completed`, `lean-flipped` |
| lean | P10 | `lean-nat` |
| lean | R16 | `lean-cone-bound`, `lean-marker-cone-bound` |

### Closed certificate

| Kind | Case | Passing vector IDs |
|---|---|---|
| item | C02c | `and`, `and-left`, `and-right`, `box`, `closed`, `closed-cert`, `empty`, `not`, `wrong-proof` |
| frame | C02c | `closed-cert-reject-frame`, `manifest` |
| run | C02c | `closed-cert-accept`, `closed-cert-reject-run` |

## Review round 1

**Checker 0.2.0 passed all 597 revision-3 vectors, all 13 closed-certificate fixtures, and all 42 Rust tests. The final full offline run took 2.71 seconds.** The original checker returned `unsupported.limit` on each of the three generated scale cases. The revised checker admitted the 120-constructor family, the 384-binder definition and its 384-argument application, and the 400-deep constructor value.

| Review finding | Change and evidence |
|---|---|
| Package renaming changed receipt identity | The receipt name is the fixed constant `wen-kernel-b`. The checker version is independently fixed at `0.2.0` for the revised limits and fuel schedule. A second build of the same source under Cargo package `daoli-wen-kernel-b`, package version `9.8.7`, produced the identical 3,319-byte admission reply. It reopened the first build’s journal and returned the identical 141-byte probe reply. Historical 0.1.0 receipts retain their version pin and require that checker for replay. |
| Each binder consumed recursive call depth | Inference walks consecutive Π and λ binders in loops. Product sorts are assembled inside out, preserving the literal `imax` structure. Conversion walks binder pairs with one extending context and checks the terminal codomains at a common universe. Application inference checks the head once and consumes the arguments in order. WHNF maintains a stack of pending arguments through β, ζ, δ and ι. Substitution and probe serialization use explicit postorder stacks. Tests cover 384 successive β steps, equal and unequal terms under 320 lambdas, and conversion of 400-deep data after unfolding a separate stored definition. |
| Level traversals had little fuel cost | Validation, simultaneous level substitution, structural equality, positivity, guard discovery and each valuation’s maximum collection charge for every node visited. Π inference also bounds the sum of collected domain-level sizes before building the product sort. A nested `imax` comparison that finished under the original 12-unit budget now exhausts it. Additional tests exhaust validation and substitution mid-walk and compare the resulting universal order with explicit valuations. Wire-format checks keep their zero-fuel behavior. |
| Staging copied the full store and history | An admission overlay borrows the snapshot and owns the changed faces and declarations. The public in-memory store retains its history API. History sits outside the snapshot and overlay. Journal execution prepares once, writes the transaction and publishes the changes after sync. Recovery still rechecks the original frames. After 1,100 separate generated admissions, a test observed exactly one staged face and declaration for the next item, with the snapshot and history intact before publication. A forced journal write error preserved the head, roots and history both live and after reopening. Adding a root to an existing face can still copy that face’s root and edge collections. |
| WHNF assumed valid levels and selectors | Delta and recursor reduction check the reference’s level count. The recursor takes a checked slice for its family levels and checks constructor level arity before ι. A missing constructor branch leaves the major premise stuck. Checked context lookup returns `unsupported.limit` on an impossible internal index. A regression that previously panicked on a zero-level large recursor now returns `refused.level-count`. Tests also exercise a missing binding and an out-of-range constructor. |
| A subset test could accept a truncated inner cone | The receipt-only predicate documents its necessary-condition and replay requirements. The store-backed predicate walks from the inner subject’s exact root, follows the outer selection through stored references, and compares the entire sorted result with the inner cone. Removing the only transitive dependency makes that test fail. Provenance still requires replay. |
| Different resource profiles obscured comparison | The executable defaults to 16 MiB per public segment, hidden segment and probe record, and 64 MiB per frame. Profile-pinned vectors still run at their supplied limits. The harness records unsupported and exhausted runs by separate reason codes. Both closed-certificate runs and all generated positive scale cases completed within the new limits. |

**Effective limits.** Materialized term height is 1,024. A literal telescope or application spine therefore has at most 1,023 binders or arguments. Genuine judgment nesting is limited to 512. A description requires `p + m + c + 2 ≤ 1024`, so at most 1,022 constructors with zero parameters and indices. A constructor may have up to 1,024 fields and a recursive field up to 1,024 local binders. Synthesized types must fit the term and level limits too. Each internal level has depth at most 1,024 and at most 32,768 nodes. A comparison that requires case enumeration supports 12 distinct guard parameters. Semantic work uses a 64 MiB scoped stack. These values and the active byte limits appear in the receipt version string. The canonical wire level-depth bound remains 256. Crossing a semantic cap gives `unsupported.limit`. The over-nested let test checks the listed cone, encodable reply and rollback.

**Verification.** The full run used `CARGO_NET_OFFLINE=true cargo test --locked --offline -j1 -- --test-threads=1 --nocapture`. Its 27 library tests took 0.50 seconds and 15 integration tests took 1.68 seconds. Wall time includes Cargo overhead with compiled test artifacts. Load averages before the final run were 6.02, 7.52 and 8.01. Process listing was sandbox-restricted. An earlier full run exposed one hand-written boundary test that still assumed the 64 KiB default. It reproduced in isolation. The corrected test checks both profiles and passed in isolation and in the final suite.

Across the supplied runs B recorded **five unsupported** outcomes (one `unsupported.law`, four `unsupported.size`), **one exhausted** outcome (`exhausted.fuel`), and **zero** `unsupported.limit` outcomes. Each matched the fixture. The 1,100-item store and the large families and terms were generated in this room. Measuring the migrated library and comparing the two keys remain the later integration step.
