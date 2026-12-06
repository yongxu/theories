# `tools/lean_to_dcert` — Out-of-Band Lean 4 → `DCERT\x01` Exporter & 3-Grade Census

Out-of-band exporter and independent verifier bridging compiled Lean 4 `.olean`s into `daoli-kernel` v1.1 (`DCERT\x01`) without adding any in-source `#daoli_export` command to `Becoming.*`.

## Components

- **`Dump.lean`**: Single-process `importModules` exporter (`LEAN_NUM_THREADS=1`).
  - Walks only authored theorem/def dependency cones (excludes `._unsafe_rec` stubs by `isUnsafe` / `safety != .safe`, not by name).
  - Fail-closed in `S1/0ax` mode on `sorryAx`, `unsafe`/`partial`, `opaque`/`implemented_by`, `Quot`, `Classical.choice`, `propext` (including `*.mk.injEq`), mutual/nested inductives, and `strLit` above cap.
  - Desugars `Expr.mdata` (strip), `Expr.proj S k s` (synthesizes transparent `S._proj_k` using `S.rec` dependent motive), `Expr.lit (.natVal n)` (unary `< 64`, base-16 Horner over `Nat.add`/`Nat.mul` `>= 64`), `I.rec` motive-level rotation (`[m, u0..]` → `[u0.., m]`), and universe level normalization (`imax 1 (max u v) → max u v`, `imax 0 b → b`, `imax a 0 → 0`, `imax a (succ c) → max a (succ c)`).
  - Performs safe O(|DAG|) scoped `let`-sharing CSE on large proof/def bodies (`val` only, never `ty`) to prevent exponential DAG-to-tree blowup without altering statement syntax.
  - Applies verified zero-axiom twins only when the lowered statement is syntactically identical to the original:
    1. Fable K-free `eq_of_heq` twin + transparent `Init` equality combinators (`Eq.symm`, `congrArg`, `Eq.trans`, `heq_of_eq`) + direct `Nat.rec` twins for `Nat.{add,mul,pred,sub,ble,beq,eq_of_beq_eq_true}`;
    2. K-free `Becoming.OplaxHistory.bcRight_val_eq_of_eq` twin (`Eq.rec` on `hw` + `HEq` projection + `eq_of_heq`);
    3. General single-constructor structure η desugaring (`PUnit.rec` for `Unit`/`PUnit` equalities and `S.rec` for single-constructor `rfl` binders, alongside `Becoming.Kernel.DissipativeOpen` `Prod.rec` eta-free twins).
  - Reads `Daoli.DSL.provenance` when loaded (falls back cleanly on pure `Becoming.Kernel.*`), tags `declared_stratum`, and marks `goal_source: "lean-exported"`.
- **`encode.mjs`**: Encodes `Dump.lean` JSON into `"DCERT\x01"` + `.goal.dcert` via `daoli-wasm/runtime/daoli_host.mjs` (with git-common-dir fallback for worktree runs), verifies with `daoli-kernel` v1.1 `op 5` using staged budget escalation strictly clamped to `op 4` ceilings (`max_steps=200M`, `max_traversals=2B`, `max_alloc_bytes=1GiB`) while honoring explicit caller caps, checks `kernel_stratum <= declared_stratum` (`E-FW2-TAINT-DROP`), and roundtrip-exports via `op 6`.
- **`census.py`**: Runs single-process 3-grade classification (`dual_checked`, `lean_checked_0ax` with failure buckets `{nat_depth, k_like, struct_eta, proj, nested_ind, string_lit, budget, other}`, and `lean_checked_std3_cited` `host_lean_only` hash-pinned). Automatically refreshes stale local `Init`-only `.olean`s in an ephemeral overlay without touching main `.lake` or Mathlib, and supports `--preserve-std3-from` to retain pinned `Std3` rows without invoking Mathlib.
- **`test_lean_to_dcert.py`**: Roundtrip + 6 mandatory tamper/negative-control tests + targeted regression tests for `imax` normalization, `struct_eta`, `k_like` / direct `Nat.rec` twins, and staged budget escalation.

## Commands

```sh
# Run unit & negative-control suite
python3 -B -O -m unittest discover -s tools/lean_to_dcert -v

# Verify a binary .dcert + .goal.dcert pair via CLI helper
python3 -B -O -m daoli.verify_dcert_cmd <cert.dcert> <goal.dcert> --export-lean out.lean --json

# Run L0-kernel census (9 core Init-only modules, serial Lean)
LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 python3 -B -O tools/lean_to_dcert/census.py --preset l0 --out l0-census.json

# Run full 14-module Init-only census preserving pinned Std3 sample (zero Mathlib)
LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 python3 -B -O tools/lean_to_dcert/census.py --preset l0-census --preserve-std3-from experiments/wall3-fixed-point/lean-dcert-census.json --out experiments/wall3-fixed-point/lean-dcert-census.json
```
