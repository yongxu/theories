# `Becoming` Palomar Challenge / Solution Facade

A zero-axiom, `Init`-only (zero Mathlib) Palomar-format `Challenge.lean` / `Solution.lean` facade for the `Becoming` core kernel (`leanprover/lean4:v4.30.0-rc2`).

## Attribution & License

This facade adapts the Challenge / Solution / `comparator.json` / `formalization.yaml` structure from [`PalomarRegistry/PalomarTemplate`](https://github.com/PalomarRegistry/PalomarTemplate) (commit `2891de4c48955af824969a263d31b25e7a9a1406`), licensed under the **Apache License 2.0** (`Apache-2.0`). A verbatim copy of the upstream license and template files is stored in [`sources/ai-formal-proofs-2026/palomar-and-ym-methodology/`](../../../../sources/ai-formal-proofs-2026/palomar-and-ym-methodology/).

## Structure

- `lean-toolchain`: pinned to `leanprover/lean4:v4.30.0-rc2`.
- `lakefile.toml`: zero-Mathlib `Init`-only Lake project pointing at `../GenerativeCore.lean` and `../becoming/Becoming/{Prelude,CoreHelpers,Kernel/{Modal,DissipativeOpen,Enriched,Diagonal},FinitePrefixFirewall}.lean`, with `-DwarningAsError=true` on all proved modules (`GenerativeCore`, `BecomingKernel`, and `Solution`).
- `Challenge.lean` (121 lines): trusted statement surface declaring 14 core theorems (using `by sorry` placeholders per Palomar convention) across:
  - **P1** (Quotient blindness, window coarsening, exact contextual summaries)
  - **P2** (`Modal.Gfp` step viability, carrier-polymorphic cyclic dissipative invariance, `VSimulation` absorbing radius transfer)
  - **P3** (Crossed-context anti-ranking, monotone scalar collapse)
  - **P4** (Lawvere diagonal unsaid, open unfolding non-return)
  - **Dual Non-Entailment** (`FinitePrefixFirewall` verification limits and `ParamIndep.cannot_entail` parameter-independence firewall)
- `Solution.lean`: proves all 14 `Challenge` theorems directly from `Becoming.*` with `0` `sorry` and `#print axioms` = `[]`.
- `comparator.json`: specifies `permitted_axioms: []` (strictly stronger than Palomar's 3-axiom cap) and `enable_nanoda: true`.
- `formalization.yaml`: Palomar v0.4 metadata record.

## Verification

Run from this directory:

```bash
LEAN_NUM_THREADS=2 lake build
```

Verify `#print axioms` = `[]` and exact `Challenge` vs `Solution` theorem type equality:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms BecomingPalomar.p1_fiberSplit_refutes_closed_cert
-- ... (all 14 theorems report no axioms)
EOF
```

Note: As documented in Palomar and `Becoming` (`验 ⊭`), a green `lake build` and empty `#print axioms` establish formal type-checking and statement-to-solution equivalence under `Init` alone; they do not substitute for empirical validation of theorem premises on real systems.
