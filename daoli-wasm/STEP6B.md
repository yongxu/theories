# Step 6B — compiler proofs and independent replay

Pinned Lean 4.30.0-rc2 checks three universal propositions about total compiler algorithms. Each property also has a closed μCIC formulation. The live harness generates a theorem certificate and caller-owned goal frames for each, checks the root and a wrong goal with op 1, and exports the verified environment with op 2. The pinned Lean checks that exported source a second time against an independent root signature. The two sets of algorithms and their correspondence have the scopes below.

## What Lean proves

| Source | Universal result and its domain | Checks that distinguish a false implementation |
|---|---|---|
| [Taint preservation](proofs/TaintPreservation.lean) | For each typable term in a named, lexical Nat/proof/function fragment, lowering succeeds and the ANF effect includes the entire source effect. Effects track strata, offer IDs and effect-variable IDs. The pure case gives exactly clean S1. The proof relates a source traversal to an independent traversal that joins the effects of lowered children. | Dropping a capture, dead proof let, or erased proof argument loses a specific S2 offer. Each counterexample includes a typing derivation and a failed subset obligation. Binder type effects enter the parent before erasure. |
| [Three surfaces](proofs/TriSurfaceRoundtrip.lean) | A canonical expression in a recursive propositional fragment prints and reparses to the same AST in each surface. The parser consumes actual Unicode scalar text. It resolves local/global references, descends through quantifiers, negations and binary equivalence, and recognizes voice, named roles and scaled comparison. The premises bound UTF-8 bytes, tokens and nesting. | On `P`, fuel 80 succeeds and 79 gives `FuelExhausted`. Each PR1–PR5 witness keeps the other four conditions, gives the printed characters and establishes a changed AST or parse failure. |
| [Finite witnesses](proofs/FiniteWitnessSoundness.lean) | A successful, in-bounds, nondegenerate replay produces SHA-256-framed DCERT v1 bytes accepted by a total checker for the emitted declaration and proof format. Its checks include the declaration, goal type, proof arguments, measurement profile, checksum and byte budget. The goal binds the claim's measured row. | Each of seven templates has a concrete model with successful replay. Swapping the expected claim rejects the certificate. A separate semantic theorem uses the measured observations to refute the closed row claim. |

The finite fragment allows arbitrary finite carrier sizes and addresses, with Boolean observations. It represents distances and clock/storage quantities at unit precision and checks a supplied two-edge lasso. The 73 violating measurement profiles split as 1 Modal, 1 Enriched, 1 GfpScc, 31 CompetingClocks, 37 CoupledPairScale, 1 ParamIndep and 1 AntiRanking. The general Rust μCIC checker additionally synthesizes inductive recursors, infers dependent types and checks conversion for arbitrary DCERT declarations. The formal byte budget bounds the accepted packet length.

## Independent kernel and runtime evidence

The taint certificate’s input has resolved slots and effects indexed by stratum and obligation. Its total recursion constructs target instructions of the preserved effect. Kernel op 1 checks the theorem with an independently supplied root type and a clean-S1 bound, then rejects the wrong root with `E-CERT-ROOT-MISMATCH`. Op 2 returns Lean source that passes an independent signature check and reports zero axiom dependencies. The [correspondence proof](scripts/oracles/TaintCorrespondence.lean) relates the rich model's subset relation and the certificate's effect order pointwise. For typed inputs whose observed effects agree, both outputs agree. The three mutation examples discharge that input premise. [Kernel source model](scripts/cert_sources/Taint.lean) · [Independent goal encoder](scripts/taint_cert.py)

The surface certificate runs a trie lexer on bits and a stack parser over its lexical units. Its codewords realize the three concrete UTF-8 vocabularies. A prefix route proves a token is present in the dictionary independently of printing or parsing a complete expression. The proof covers the recursive AST, five scope conditions, input type, limits and exact fuel. The rich printer uses preorder binder labels; the compact printer reuses `v1` for the nearest binder. For every canonical input, both print/parse paths recover the same resolved de Bruijn tree. On the fragment where binder labels agree, the correspondence also proves equality of the UTF-8 output. For two nested ASCII quantifiers the first differing bit is 230 (most-significant bit first). Unused foreign-dialect tokens have reserved 0xff routes, outside canonical printer output. [Kernel parser](scripts/cert_sources/Surface.lean) · [Dictionary and parser correspondence](scripts/cert_sources/SurfaceCorrespondence.lean)

The finite certificate specializes replay to observed rows. Its seven constructors fix each claim’s arity. It checks indices and nondegeneracy, evaluates the template predicate and compares the measured bits. Its emitter selects the corresponding complete DCERT frame from a compressed table. Its byte checker consumes the magic and version, checks the budget and compares the entire remaining payload and checksum with the frame for the independently expected negation. The standalone algorithm computes SHA-256 and decodes a proof grammar. A zero-axiom representative theorem proves that every successful standalone emission equals a canonical row’s bytes. Exhaustive evaluation compares the exported implementation across all 348 measurement assignments. [Kernel replay and checker](scripts/cert_sources/Finite.lean) · [Canonical row coverage](scripts/cert_sources/FiniteRows.lean) · [Certificate generator](scripts/finite_cert.py)

[The live harness](tests/phase4b_live.mjs) compiles three actual mutations of the 文 compiler in memory and compares their ANF audits with Stage 0 and the original compiler. It also evaluates the Lean printer, passes the emitted UTF-8 to core WASM and compares parsed role-tagged ASTs. All 18 printed buffers reproduced core’s canonical bytes across the three surfaces, including nested and sibling quantifiers. Stage 0 retains the binder annotation's offer and effect variable. These executions measure correspondence on the named inputs.

The Step 3 kernel accepted all 73 concrete byte images from the Lean finite emitter and rejected a neighboring goal for each. The seven-template matrix adds 42 cross-template mismatches. Two different CompetingClocks measurements reject each other's goals. Changing a Modal witness and recomputing the checksum reaches the independent type checker, which returns `E-KERNEL-TYPE-MISMATCH`. Core WASM op 6 also produces its own Modal certificates that bind an actual finite predicate and edge table. Three pass in kernel WASM and all six swapped model goals fail.

## Certificates and release artifacts

| Theorem certificate | Root ID | DCERT bytes | SHA-256 of the payload checked by op 1 |
|---|---:|---:|---|
| Taint preservation | 87 | 15,517 | `16861a584ca94775033bd95067440f18bf36d2302127be069dbadacdb22db486` |
| Three-surface round trip | 329 | 108,475 | `8ff7b725d1adf0f40799b0a41a3cd3575b30282790ef74d0ab71f6fccf5cda1c` |
| Finite-witness soundness | 933 | 234,551 | `b3528ff9f8f94ea06e0e1b8afd73f0748ec92bf64cac2661a467a43ac2cdf813` |

The two larger universal certificates exhausted resources in the original Step 3 binary. The release used here reuses freed blocks inside the 16 MiB request arena, substitutes into owned terms during beta and let reduction, recognizes reflexive applications with empty effect arguments, and simplifies closed universe offsets. Conversion still checks binder effects and shares the existing request budget. The kernel size gate is 150 KiB. [Conversion](crates/daoli-kernel/src/check.rs) · [Substitution](crates/daoli-kernel/src/term.rs) · [Universes](crates/daoli-kernel/src/level.rs) · [Request arena](crates/daoli-kernel-wasm/src/lib.rs)

| Release WASM | Bytes | Imports | SHA-256 of the module |
|---|---:|---:|---|
| Kernel | 150,367 | 0 | `920022a196861496441daebaccfed2c3c11342a5777f683a7fa323946bf75d5f` |
| Core | 517,184 | 0 | `52e763051416749c4b1bca85c63e64e00511fd28d573975b9892b4b75c319d57` |
| Stage 0 | 482,284 | 0 | `deac727c1b6b3c654906455de87777a0eb1e3477a64ed1dc5b01d685ba84f2fa` |
| Self-hosted stages 2 and 3 | 75,925 each | 0 | `05b5108a90474d0691d5f980ac8f5f98f89f10e6cb6abe204d4105647c1cb4cc` |

## Reproduction

The workspace requires the local Rust toolchain, pinned Lean and Node 23.11.0. For a fresh checkout, build the three release WASM modules before running the Node tests. The proof harness generates certificates and independent goal frames in temporary directories. The host term extractor reads elaborated expressions using the pinned Lean metaprogramming library. Each logical proof imports only Init.

```sh
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
cargo build --manifest-path daoli-wasm/Cargo.toml --release --target wasm32-unknown-unknown -p daoli-kernel-wasm -p daoli-core-wasm -p daoli-stage0-wasm
cargo test --manifest-path daoli-wasm/Cargo.toml
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_phase4b_proofs.mjs
python3 -B daoli-wasm/scripts/verify_phase4b_proofs.py
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_bootstrap_phase4b.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_kernel_wasm.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_stage0_wasm.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/diff_harness.mjs
```

The [verifier](scripts/verify_phase4b_proofs.py) checks each expected signature and each fully qualified axiom report under `-DwarningAsError=true`. Its negative controls replace a public theorem by `True` and inject wrappers using `propext`, `funext` and `Classical.choice`. The three wrappers type-check and exit 0 in Lean. The verifier rejects their dependency reports. Use `--standalone-only` to run the logical proof checks independently of the WASM gate. The [literal translation command](scripts/phase4b_translate_exact.py) also serializes the full rich Lean roots and their separately elaborated goal types for inspection.

To keep the generated proof and goal frames for inspection, run the fixture generator with an output directory.

```sh
python3 -B daoli-wasm/scripts/phase4b_certificates.py daoli-wasm/target/phase4b-certs
```

A goal frame supplies an expected type and the clean-S1 bound to op 1. The verifier takes the type from that frame and infers the proof from the theorem bundle. The wrong frames encode distinct closed propositions. In the kernel order the only effect below clean S1 is clean S1.
