# Questions from checker B

These entries document checker B’s readings of law 1, revision 3. The supplied vector expectations agree with these readings.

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
