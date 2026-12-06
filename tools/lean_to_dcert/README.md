# `tools/lean_to_dcert` — Out-of-Band Lean 4 → `DCERT\x01` Exporter & 3-Grade Census

Out-of-band exporter and independent verifier bridging compiled Lean 4 `.olean`s into `daoli-kernel` v1.1 (`DCERT\x01`) without adding any in-source `#daoli_export` command to `Becoming.*`.

## Components

- **`Dump.lean`**: Single-process `importModules` exporter (`LEAN_NUM_THREADS=1`).
  - Walks only authored theorem/def dependency cones (excludes `._unsafe_rec` stubs by `isUnsafe` / `safety != .safe`, not by name).
  - Fail-closed in `S1/0ax` mode on `sorryAx`, `unsafe`/`partial`, `opaque`/`implemented_by`, `Quot`, `Classical.choice`, `propext` (including `*.mk.injEq`), mutual/nested inductives, and `strLit` above cap.
  - Desugars `Expr.mdata` (strip), `Expr.proj S k s` (synthesizes transparent `S._proj_k` using `S.rec` dependent motive), `Expr.lit (.natVal n)` (unary `< 64`, base-16 Horner over `Nat.add`/`Nat.mul` `>= 64`), and `I.rec` motive-level rotation (`[m, u0..]` → `[u0.., m]`).
  - Applies verified twins only when the lowered statement is syntactically identical to the original:
    1. Fable K-free `eq_of_heq` twin;
    2. `Becoming.Kernel.DissipativeOpen` `Prod.rec` eta-free twins.
  - Reads `Daoli.DSL.provenance` when loaded (falls back cleanly on pure `Becoming.Kernel.*`), tags `declared_stratum`, and marks `goal_source: "lean-exported"`.
- **`encode.mjs`**: Encodes `Dump.lean` JSON into `"DCERT\x01"` + `.goal.dcert` via `daoli-wasm/runtime/daoli_host.mjs`, verifies with `daoli-kernel` v1.1 `op 5` (caller budget clamped to `op 4` ceilings), checks `kernel_stratum <= declared_stratum` (`E-FW2-TAINT-DROP`), and roundtrip-exports via `op 6`.
- **`census.py`**: Runs single-process 3-grade classification (`dual_checked`, `lean_checked_0ax` with failure buckets `{nat_depth, k_like, struct_eta, proj, nested_ind, string_lit, budget, other}`, and `lean_checked_std3_cited` `host_lean_only` hash-pinned).
- **`test_lean_to_dcert.py`**: Roundtrip + 6 mandatory tamper/negative-control tests.

## Commands

```sh
# Run unit & negative-control suite
python3 -B -O -m unittest discover -s tools/lean_to_dcert -v

# Verify a binary .dcert + .goal.dcert pair via CLI helper
python3 -B -O -m daoli.verify_dcert_cmd <cert.dcert> <goal.dcert> --export-lean out.lean --json

# Run L0-kernel census (serial Lean)
LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 python3 -B -O tools/lean_to_dcert/census.py --preset l0 --out experiments/wall3-fixed-point/lean-dcert-census.json
```
