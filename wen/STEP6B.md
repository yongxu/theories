# Step 6B — compiler proofs and independent replay

Pinned Lean 4.30.0-rc2 checks three universal propositions about total compiler algorithms. Each property also has a closed μCIC formulation. The live harness generates a theorem certificate and caller-owned goal frames for each, checks the root and a wrong goal with op 1, and exports the verified environment with op 2. The pinned Lean checks that exported source a second time against an independent root signature. The DCERTs contain the compact μCIC implementations described below. The universal theorems apply to the formal algorithms. Evidence about the Rust and self-hosted 文 implementations comes from the live comparisons.

## What Lean proves

| Source | Universal result and its domain | Checks that distinguish a false implementation |
|---|---|---|
| [Taint preservation](proofs/TaintPreservation.lean) | For each typable term in a named, lexical Nat/proof/function fragment, lowering succeeds and the ANF effect includes the entire source effect. Effects track strata, offer IDs and effect-variable IDs. The pure case gives exactly clean S1. The proof relates a source traversal to an independent traversal that joins the effects of lowered children. | Dropping a capture, dead proof let, or erased proof argument loses a specific S2 offer. Each counterexample includes a typing derivation and a failed subset obligation. Binder type effects enter the parent before erasure. |
| [Three surfaces](proofs/TriSurfaceRoundtrip.lean) | A canonical expression in a recursive propositional fragment prints and reparses to the same AST in each surface. The parser consumes actual Unicode scalar text. Its local expression `Expr.bound` denotes only the nearest binder (de Bruijn index 0). It distinguishes that reference from a global, descends through quantifiers, negations and binary equivalence, and recognizes voice, named roles and scaled comparison. The premises bound UTF-8 bytes, tokens and nesting. | On `P`, fuel 80 succeeds and 79 gives `FuelExhausted`. Each PR1–PR5 witness keeps the other four conditions, gives the printed characters and establishes a changed AST or parse failure. |
| [Finite witnesses](proofs/FiniteWitnessSoundness.lean) | A successful, in-bounds, nondegenerate replay produces SHA-256-framed DCERT v1 bytes accepted by a total checker for the emitted declaration and proof format. Its checks include the declaration, goal type, proof arguments, measurement profile, checksum and byte budget. The goal binds the claim's measured row. | Each of seven templates has a concrete model with successful replay. Swapping the expected claim rejects the certificate. A separate semantic theorem uses the measured observations to refute the closed row claim. |

The finite fragment allows arbitrary finite carrier sizes and addresses, with Boolean observations. It represents distances and clock/storage quantities at unit precision and checks a supplied two-edge lasso. The 73 violating measurement profiles split as 1 Modal, 1 Enriched, 1 GfpScc, 31 CompetingClocks, 37 CoupledPairScale, 1 ParamIndep and 1 AntiRanking. The general Rust μCIC checker additionally synthesizes inductive recursors, infers dependent types and checks conversion for arbitrary DCERT declarations. The formal byte budget bounds the accepted packet length.

## Independent kernel and runtime evidence

The taint certificate’s input has resolved slots and effects indexed by stratum and obligation. Lowering builds an ANF tree. A separate fold computes its effect from instruction annotations and child effects. Induction on the typing derivation establishes preservation. Kernel op 1 checks the theorem with an independently supplied root type and a clean-S1 bound, then rejects the wrong root with `E-CERT-ROOT-MISMATCH`. Op 2 returns Lean source that passes an independent signature check and reports zero axiom dependencies. The [correspondence proof](scripts/oracles/TaintCorrespondence.lean) relates the rich model's subset relation and the certificate's effect order pointwise. For typed inputs whose observed effects agree, both outputs agree. The three mutation examples discharge that input premise. [Kernel source model](scripts/cert_sources/Taint.lean) · [Independent goal encoder](scripts/taint_cert.py)

The surface certificate runs a trie lexer on bits and a stack parser over its lexical units. Its codewords realize the three concrete UTF-8 vocabularies. A prefix route proves a token is present in the dictionary independently of printing or parsing a complete expression. Printing and parsing check the surface vocabulary and size bounds. The proof uses the five scope conditions, the input type, these checks and the printer-derived fuel bound. The rich printer assigns binder labels in preorder. The compact printer reuses `v1` for the nearest binder. For every canonical input, both print/parse paths recover the same resolved de Bruijn tree. On the fragment where binder labels agree, the correspondence also proves equality of the UTF-8 output. For two nested ASCII quantifiers the first differing bit is 230 (most-significant bit first). Unused foreign-dialect tokens have reserved 0xff routes, outside canonical printer output. [Kernel parser](scripts/cert_sources/Surface.lean) · [Dictionary and parser correspondence](scripts/cert_sources/SurfaceCorrespondence.lean)

The finite certificate specializes replay to observed rows. Its seven constructors fix each claim’s arity. It checks indices and nondegeneracy, evaluates the template predicate and compares the measured bits. The emitter constructs the wire header, root word, declaration, measured goal and witness application from the selected template and measured bits. The checker consumes those fields against the caller’s goal, checks the pinned 32-byte digest for that row and requires end of input. Shared constant fragments encode the template prelude and closed type. The compact budget sums the field widths for the input claim. The standalone algorithm computes SHA-256 and decodes a proof grammar. A zero-axiom representative theorem proves that every successful standalone emission equals a canonical row’s bytes. Exhaustive evaluation compares the exported implementation across all 348 measurement assignments. [Kernel replay and checker](scripts/cert_sources/Finite.lean) · [Canonical row coverage](scripts/cert_sources/FiniteRows.lean) · [Certificate generator](scripts/finite_cert.py)

[The live harness](tests/phase4b_live.mjs) compiles three actual mutations of the 文 compiler in memory and compares their ANF audits with Stage 0 and the original compiler. It also evaluates the Lean printer, passes the emitted UTF-8 to core WASM and compares parsed role-tagged ASTs. All 18 printed buffers reproduced core’s canonical bytes across the three surfaces, including nested and sibling quantifiers. For a clean let value annotated with S2, offer 17 and effect variable 2, Stage 0 retains all three on the enclosing function, closure instruction and lifted worker. These executions measure correspondence on the named inputs.

The Step 3 kernel accepted all 73 concrete byte images from the Lean finite emitter and rejected a neighboring goal for each. The seven-template matrix adds 42 cross-template mismatches. Two different CompetingClocks measurements reject each other's goals. Changing a Modal witness and recomputing the checksum reaches the independent type checker, which returns `E-KERNEL-TYPE-MISMATCH`. Core WASM op 6 also produces its own Modal certificates that bind an actual finite predicate and edge table. Three pass in kernel WASM and all six swapped model goals fail.

## PRC5 five-plane audit closure

| Finding | Kernel invariant exercised by the regression suite |
|---|---|
| A-1 | Normalized positivity checks extend and restore the local context under Π, λ and let binders. |
| A-2 | Inductive applications preserve the identity of every universe and effect parameter. |
| A-3 | Eta conversion checks the other term’s Π domain and effects. Conversion restores the caller’s context on budget exhaustion. |
| A-4 | Lambda effects include the domain annotation. A let-bound local carries both domain and value effects. Closed checking scans the term and expected type and validates the caller’s effect bound. |
| A-5 | Iota-generated induction hypotheses instantiate universe and effect parameters and carry the capture effect through the minor premise. |
| A-6 | Lean export traverses terms and universe levels on heap frames under the request budget. Telescope normalization sees prior parameters. Two-pass name allocation reserves family names before ordinary declarations. |
| A-7 | Both taint-ID sets must increase strictly on the wire. The caller supplies a closed root effect bound. The verifier binds the vocabulary, parameter counts, universe constraints and root type. |

The twelve ported regressions include 5,000-deep export, a predicativity check for `Box : Type 0`, and proof irrelevance across distinct propositions. The exporter also exercises both application spines and a 5,000-deep level on a 64 KiB native stack. [PRC5 regressions](crates/daoli-kernel/tests/audit_a1_a7_regressions.rs) · [Kernel integration tests](crates/daoli-kernel/tests/k_atk_suite.rs)

## Certificates and release artifacts

| Theorem certificate | Root ID | DCERT bytes | SHA-256 of the payload checked by op 1 |
|---|---:|---:|---|
| Taint preservation | 103 | 78,837 | `3a4a4a34c902e4d4a4c965e3a93c8ba4273febb65c4b97a7db205e25a296707d` |
| Three-surface round trip | 337 | 157,147 | `f5d18a777f73932a62c0eca71237ec5e19bf8d0789b063e4937421dc9c69ec9c` |
| Finite-witness soundness | 768 | 254,998 | `83b09e8aebbf4e3c38da96d8995ed41b3a96075981010b3c3c97afa226538538` |

Kernel op 1 checks the goal vocabulary and the theorem environment independently, compares every trusted declaration and checks the root type and effect, returning the root `stratum` alongside `steps`, `level_branches`, `traversals`, `alloc_bytes`, and `arena_used`. In v1.1, `daoli-kernel-wasm` raises the request arena hard cap from 16 MiB to 128 MiB (with a 1 MiB unwind reserve probed on `charge_alloc`—including Lean 4 export text and escaped JSON output—so live exhaustion returns `E-LIMIT:MEMORY_BUDGET` rather than a WASM trap), reports compiled budget ceilings in op 4 (`1 GiB` cumulative work-meter ceiling for caller-budgeted `op 5` / `op 6`), enforces the FW2 clean-`S1` transitive-cone gate (`eff_params == 0`) on Lean 4 export (`op 2` / `op 6`), adds a structural fast path in `level_eq` (charging `level_branch` only after the first valuation, so syntactically identical levels with >=63 parameters succeed instead of rejecting at branch cap while distinct parameter counts >=63 still reject), and performs iterative lazy same-head delta, move-out NF decomposition, and PI-before-App completeness (propagating `E-LIMIT` errors) while keeping K-reduction and structure eta out of the kernel. Default op 1 / op 2 behavior remains 200k steps / 4,096 branches / 2M traversals / 1,024 depth / 32 MiB work cap; nonzero caller budgets supplied to op 1's 4-word header are clamped to the compiled ceilings (reported in op 4). The release gate requires fewer than 524,288 bytes (512 KiB) and zero module imports. [Verifier](crates/daoli-kernel/src/dcert.rs) · [Request arena](crates/daoli-kernel-wasm/src/lib.rs)

| Release WASM | Bytes | Imports | SHA-256 of the module |
|---|---:|---:|---|
| Kernel | 178,251 | 0 | `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9` |
| Core | 558,324 | 0 | `ea1b11535f7f7ac3e4cdd5630002fa8c6075fe78f9c036e35c731a42a71381c7` |
| Stage 0 | 483,758 | 0 | `1bca9a8708140faa8edaf2565a527ce80f94718da9cc5810c8f35f607555541b` |
| Self-hosted stages 2 and 3 | 76,414 each | 0 | `bb9977ee8963552a24d748cc4a95db37e2dbadbe4906325d3a54251b9bfb2dce` |

## Reproduction

From the repository root, run the full 13-stage verification with the pinned Lean toolchain and Node 23.11.0 installed.

```sh
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/run_all.mjs
```

The integrated release passed 94 Rust tests, 280 differential checks and 159 Stage 0 WASM checks. PRC1 covered 50 main, 10 holdout and 7 Phase 3 fresh envelopes and all 14 manifest entries. PRC2 covered 132 frozen cases, PRC3 covered 15 landed cases and the FB4 Ville stream first crossed at index 17. All three theorem exports matched the independent Lean signatures with zero axiom dependencies. The Python 3.11 bridge passed ten optimized-mode tests across seven public functions and four binaries. [Differential inventory](tests/diff_results.json) · [Bridge tests](bridge/test_wasm_backend.py)

The full runner executed all 13 stages and exited 1 with 12 passing. At merge base `36a628138a`, Stage 12 reported 28 board rows, 26 clauses and zero owner flags. The active HC-TRAIN-8 head holds the landing queue. The board checker returned exit 1 because the committed branch reaches strict, core run, shared laws, proof uses and render. The three Lean manifest checks passed. [Command transcript](tests/step6b-verification.log)

The [verifier](scripts/verify_phase4b_proofs.py) checks each expected signature and each fully qualified axiom report under `-DwarningAsError=true`. Its negative controls replace a public theorem by `True` and inject wrappers using `propext`, `funext` and `Classical.choice`. The three wrappers type-check and exit 0 in Lean. The verifier rejects their dependency reports. Use `--standalone-only` to run the logical proof checks independently of the WASM gate. The [literal translation command](scripts/phase4b_translate_exact.py) also serializes the full rich Lean roots and their separately elaborated goal types for inspection.

To keep the generated proof and goal frames for inspection, run the fixture generator with an output directory.

```sh
python3 -B daoli-wasm/scripts/phase4b_certificates.py daoli-wasm/target/phase4b-certs
```

A goal frame supplies the transitive vocabulary, expected root type and clean-S1 bound to op 1. The verifier takes the type from that frame and infers the proof from the theorem bundle. The wrong frames encode distinct closed propositions. In the kernel order the only effect below clean S1 is clean S1.
