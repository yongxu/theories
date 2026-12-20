# Reactivating Retired Formal Material (`history/pieces/formal-retired/`)

Every file in this directory passed both Mandatory Pre-Archive Gates (Gate 1 unique-witness extraction + Gate 2 triple-anchored vault registration) and is preserved verbatim for anti-amnesia provenance (`DE-32`). Routine `rg` ignores `history/`; use `python3 -B -O history/query.py <term>` to locate retired modules and theorems in `<0.15s`.

## 4-Step Reactivation / Promotion Checklist

1. **Verify the gap against live `formal/Dao/`**: Confirm the needed theorem or countermodel is not already live under `extracted_witnesses` or `superseded_by` (check via `python3 -B -O history/query.py --refs <decl>`).
2. **Isolate the minimal verified fragment**: Extract *only* the atomic definition/theorem/witness needed — never restore wrapper barrels, spliced `"Vs"` conjunctions, or unused imports (`DE-11..DE-14`).
3. **Promote into Tier 2 Extension (not Tier 1 Kernel)**: Place the minimal fragment in the matching axiom-pure sub-namespace (e.g., `Dao.Core.Extensions`, `Dao.Core.Models`, or `Dao.Alignment.Theory`), with `set_option genInjectivity false` for zero-axiom modules, standardized 4-part docstring, and exact scope caveats (`DE-30`).
4. **Verify & update ledger**: Run `python3 -B -O formal/scripts/check_architecture.py`, `(cd formal && ./lakew build <Module> Dao.Test.Axioms)`, and update the corresponding `RET-*` entry in `history/archaeology/data/lean_retired.json` (plus `python3 -B -O history/archaeology/build_atlas.py --strict`).
