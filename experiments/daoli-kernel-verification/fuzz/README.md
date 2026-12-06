# PRC5 differential and property suite

Worker 8's local test suite for Seeing the Way (见道). This advances the verification map by putting Rust universe conversion, taint preservation, checking, certificates, and resource limits against independent executable oracles. It does not change the kernel or any metatheory files.

Run from the repository root:

```sh
python3 -B -O experiments/daoli-kernel-verification/fuzz/run_fuzz_suite.py
# Or under EXACT_LEAN=0 (skips Lean replay, runs production WASM + runtime models):
python3 -B -O experiments/daoli-kernel-verification/fuzz/run_fuzz_suite.py --no-lean --no-rust
# Or probe built production WASM binaries directly (Node 23):
node --no-maglev experiments/daoli-kernel-verification/fuzz/wasm_prod_probe.mjs [--wasm-dir PATH]
```

The runner discovers `daoli-wasm/crates/daoli-kernel` in this repository, in the sibling `prc4-kernel-fixes` worktree, or via the Git common worktree root (`git rev-parse --git-common-dir`). Override with `--kernel-path PATH`, `--wasm-dir PATH`, `--no-lean` (`EXACT_LEAN=0`), or `--no-rust`. `--seed 0x505243500008` is the default. Rust uses specified SplitMix64 streams; Python uses `random.Random(seed + trial)`; `wasm_prod_probe.mjs` uses `BigInt` SplitMix64.

Cargo builds offline with `PATH="$HOME/.cargo/bin:$PATH"` and `CARGO_BUILD_JOBS=2`. The dependency-free runner is staged under `fuzz/.runs/`; Cargo home, targets, lockfiles, generated Lean sources, and logs stay there. The external crate is read only. Lean must already be installed as `leanprover/lean4:v4.30.0-rc2`; the suite checks its reported version and uses `-DwarningAsError=true`. At most two Lean processes run together. No network access, paid runs, commits, or pushes are performed.

The command always writes [fuzz-report.json](fuzz-report.json), including failure details, source fingerprints, exact counts, process exit codes, and artifact locations. A property failure, panic/abort, missing campaign, infrastructure failure, or Lean differential failure makes it exit **1**. All Python gates use explicit checks, so `-O` cannot erase them. Rust assertions remain enabled in release builds, with overflow checks also enabled. Native aborts in deep-tree tests are isolated in a subprocess and recorded.

## Retained differential finding (`oracle_known_quirk`)

**The strict Lean suite currently fails a single universe reflexivity replay (`oracle_known_quirk`), rather than declaring an all-green result.** Greedy reduction found this six-node level:

```lean
def reflexivity.{u, v} :
    Sort (imax 1 (max u v)) = Sort (imax 1 (max u v)) := rfl
```

Lean 4.30.0-rc2 rejects even this reflexivity control with `(kernel) application type mismatch`. The original sampled identity is `L = max L L`; Rust accepts it and the valuation grid agrees. Since the control contains no Rust output, this is classified in [`matrix.json`](../matrix.json) (`P1.1`) as `oracle_known_quirk` — a Lean `v4.30.0-rc2` upstream `Sort (imax 1 (max u v)) = rfl` elaborator quirk, **distinct from Rust kernel soundness** (see [IMAX-MAX-REFLEXIVITY-DIAGNOSTIC.md](findings/IMAX-MAX-REFLEXIVITY-DIAGNOSTIC.md)). No change to the oracle or weakening of the test hides it. Lean's error recovery introduces `sorryAx`; the explicit axiom guard rejects that too.

Reproduce directly:

```sh
lean +leanprover/lean4:v4.30.0-rc2 -DwarningAsError=true \
  experiments/daoli-kernel-verification/fuzz/findings/imax-max-reflexivity.lean
```

The [idempotence reproducer](findings/imax-max-idempotence.lean), [reflexivity control](findings/imax-max-reflexivity.lean), and their original compiler logs are retained. The receipt records the exact generating trial and seed. `shrink_levels.py` reduces the sampled identity with real Lean calls; the result is **1-minimal under subtree deletion and zero replacement**, after 144 candidates, not a claim of a global minimum. No kernel source was patched.

## Campaign coverage

| Campaign | Trials | What is checked |
|---|---:|---|
| 1: random symbolic levels | 10,000 pairs | Depth ≤6, parameters 0–3, all five constructors. Every pair is evaluated at all 625 valuations in `{0,1,2,3,5}⁴` (6,250,000 valuations); Rust `leq` and `eq` must be sound there; `can_be_zero` agrees with existence on the grid. Also check equality/order coherence and generated algebraic identities. |
| 1: constraints | 2,000 | A random DAG and a graph with an explicitly forced cycle per trial. |
| 1: Lean levels | 256 identities | Idempotence, zero identity, max commutation, and imax-zero are checked by Rust; a batch of identities genuinely depending on all four parameters is exported as `Sort L₁ = Sort L₂ := rfl`. Every definition is audited with `Lean.collectAxioms`. The grid is not claimed to establish universal completeness. |
| 2: taint poset | 10,000 | Well-formed S1/S2/S3/U effects, reflexivity, antisymmetry, transitivity, join bounds/leastness/commutativity/associativity, substitution monotonicity, U rejection, validation, and `{1}`/`{2}` incomparability. Invalid raw annotations are separately rejected by `validate`. |
| 2: non-interference | 10,000 | 20 independently seeded perturbations per generated environment. Compare exact inferred type/effect and checked effect of constants, definition bodies, closures, and unused lets before/after metadata additions/replacements and unrelated S2 declarations. Six negative boundaries per trial cover dropped taint, unused let, Lam domain effect, U binder/signature, and erased Prop argument taint. |
| 3: accepted environments | 500 | Random well-typed terms over Bool/Nat/Prop, Pi/Lam/App/Let, Type 0/1, transparent/opaque Def, Thm, universe-polymorphic indexed equality, parameterized Or/wrapped families, Nat recursors and iota conversion. Generation is grammar-directed over a fixed family of inductive schemas, not arbitrary dependent syntax. |
| 3: negative cases | 5,000 | Non-positive occurrences through transparent aliases, predicatively invalid Box, partial declarations, non-identity effect instantiations, Or/wrapped-index large elimination, distinct-Prop proof misuse, malformed application, unbound variables, and U declarations. |
| 3: certificates | 500 bundles | Encode/decode structural equality, byte-identical re-encoding, verification, mismatched root goal, and truncated/single-bit-mutated/trailing-byte inputs through both decode and verify. Four rehashed unsorted/duplicate taint-set cases additionally reach the canonical decoder checks past SHA-256. |
| 4A: kernel terms | 2,000 | Actual Rust `Term` values accepted by `infer_type_with_ctx` and `check_closed_term`, evaluated by a separate source interpreter and ANF interpreter. Source Nat recursion is recursive; ANF recursion is iterative. Check results, effect inclusion, clean S1 preservation, and two kernel-typed False/partial-application value boundaries per trial. |
| 4A: executable semantic model | 2,000 | Independently type-checked terms with relevance erasure, trailing proof thunks, dead-let/Prop effect accumulation, and predecessor-relation accessibility callbacks. Compare callback invocation counts as well as values. |
| 4A: prod WASM erasure | 40 | Direct `daoli_stage0_wasm.wasm` (498,340 B) execution via `daoli_host.mjs` across MVP (`op 1`), tail-call (`op 2`), and ANF audit (`op 3`): trailing-proof thunks (`False.elim`/`False.rec`, delayed vs forced trapping workers), `Fin` bounds before erasure (including big-Nat > 64 bits), `Acc.rec` recursive callbacks, `FW2` taint preservation (`dead let`, erased `Prop` args, closure capture, callee propagation, `prc-zh-grammar-v1`), and `wen-ucic-v1` `dcert` lowering. |
| 4B: exact arithmetic model | 5,000 | 64–1,024-bit operands, base-2³⁰ per-product carry multiplication, normalized Knuth D division, Euclid GCD, canonical signed Rat, and PRC1/PRC2 decimal-string codecs against Python `int`/`Fraction`. Explicit add-back, all-one limbs, negative denominator, 2/4, zero, and division-by-zero boundaries. |
| 4B: prod WASM exact arithmetic | 275 | Direct `daoli_core_wasm.wasm` (577,456 B) `op 5` & `op 6` probes via `daoli_host.mjs`: `add`/`sub`/`mul`/`div`, coprime normalization, `-0`/unreduced/negative-denominator/div-by-zero rejection, 180-digit & 128-bit+ denominators against an exact `BigInt` oracle, and modal refutation `DCERT\x01` emission + negative controls. |
| 4C: arena model | 3,000 | Shared Pair DAGs through depth 60, multi-root forwarding, Closure/Thunk edges, raw-limb preservation, linear promoted-node counts, no scratch-pointer escape, checked u32 address limits, and allocation rollback. |
| 4C: kernel resource limits | 2,000 | 1,000 checker/whnf/defeq trials and 1,000 decoder/exporter trials on 5,000-deep terms. Vary traversal/depth/step/allocation budgets and require `Err(Limit...)`; retain a successful large-budget export. |
| 4C: prod WASM kernel & arena | 24 | Direct `daoli_kernel_wasm.wasm` (178,251 B) `op 1`/`op 4`/`op 5`/`op 6` probes via `daoli_host.mjs`: cross-verification of `daoli_core_wasm` `op 6` `dcert`, `alloc_probe` headroom and `E-LIMIT:MEMORY_BUDGET` enforcement without WASM traps, level-branch budgets & `E-KERNEL-LEVEL-CYCLE`, `u32` ABI pointer-wrap rejection (`0n`), `FW2` S2/S3 gates, and tampered/trailing/truncated/wrong-goal `dcert` rejection. |

Every accepted campaign-3 environment is exported with `export_env_to_lean4_with_budget` and compiled by real Lean. All ten authored declarations in each environment—not just the root—are audited for empty transitive axiom sets (5,000 declaration audits). Namespaces isolate batched replays; a failed batch is replayed member-by-member for exact attribution. A deliberately injected transitive axiom is a negative control for the axiom gate.

## Evidence boundary

`daoli-kernel` is the production target for campaigns 1–3, 4A input typing/effects, and 4C resource limits, and [wasm_prod_probe.mjs](wasm_prod_probe.mjs) (`4A.prod_wasm_erasure`, `4B.prod_wasm_exact_arithmetic`, `4C.prod_wasm_kernel_arena`, **339/339 passed**) directly exercises the compiled release WASM binaries (`daoli_stage0_wasm.wasm`, `daoli_core_wasm.wasm`, `daoli_kernel_wasm.wasm`) via `daoli_host.mjs` (`0` imports, `0` floats). Remaining model-only boundaries: `4A` covers a typed computational fragment and `wen-ucic-v1` lowering rather than a full dependent μCIC elaborator; `4C.arena` forwarding-pointer layout and promotion rollback remain an executable Python model complementing `daoli_kernel_wasm` `RequestArena` probes; and `4B.exact_arithmetic` separately models the published PRC1/PRC2 decimal-string codecs.

Counts describe sampled tests, not proofs of soundness or completeness. No failing case is discarded or reclassified as a pass to meet a quota. Generated artifacts are reproducible under `.runs/`; retained minimized findings and the summary receipt are outside that ignored build directory.
