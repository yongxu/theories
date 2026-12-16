# Palomar-Style Thin Challenge Facade (`palomar/`)

> **Three-minute external audit entry for the `Becoming` / Daoli formal core (`0` axioms, `Init`-only, `Lean v4.30.0-rc2`).**
> *Status: strictly local Palomar-ready contract (`AGENTS.md` Rule 7). Not submitted to an external registry.*

Instead of requiring an external reviewer to navigate 596 core modules and 139 extended domains first, this directory exposes the **12 core theorems** of [KERNEL.md](../theories/becoming/KERNEL.md) inside a **96-line, zero-import** file ([Challenge.lean](Challenge.lean)) modeled on [`PalomarRegistry/PalomarTemplate`](https://github.com/PalomarRegistry/PalomarTemplate):

- **[Challenge.lean](Challenge.lean)** — Pure `Init`-only advertised statements (`≤ 100` lines, `0` imports, `by sorry` placeholders per Palomar convention).
- **[Solution.lean](Solution.lean)** — Zero-`sorry`, zero-axiom (`[]`) proofs delegating to `Becoming.Kernel.*`, `Becoming.FinitePrefixFirewall`, `Becoming.RuleCapture.Locked` / `Becoming.Pace.stays_turned` (proving the genuinely rule-stateful `leR g g' →` closure lock directly without the memoryless `RuleCapture.ReadsShare` degeneracy), and `Becoming.SeamLoop`.
- **[comparator.json](comparator.json)** — Machine-readable contract listing the 12 theorems, 2 reducible helper definitions, and `"permitted_axioms": []` (`"enable_nanoda": false` pending `nanoda` alignment with `v4.30.0-rc2`).
- **[formalization.yaml](formalization.yaml)** — Palomar `v0.4` metadata and line-level alignment ledger.
- **[verify_palomar.py](verify_palomar.py)** & **[test_palomar.py](test_palomar.py)** — Compiles the transitive `Becoming` slice + `Challenge.lean` + `Solution.lean` into a temporary directory using `lean +leanprover/lean4:v4.30.0-rc2`, runs a Lean 4 kernel definitional type comparator, verifies `#print axioms` = `[]` for all 12 theorems, and runs 2 negative tamper tests.
- **Provenance Matrix:** [PROVENANCE.md](../theories/becoming/topics/PROVENANCE.md) ([中文](../theories/becoming/topics/PROVENANCE.zh.md)) documents classical precedents vs. original contributions for all 12 theorems.

## Run in ~10 seconds

```bash
python3 -B -O palomar/verify_palomar.py
python3 -B -O -W error -m unittest palomar/test_palomar.py -v
```
