# Beyond Copenhagen Ontic Foundations (`CFP6` · Reserved Slot: `paper18`)

- **Main paper (English, Western mathematical-physics style with parenthetical Chinese repository glosses):** [`paper-en.md`](paper-en.md) — *Beyond Copenhagen Ontic Foundations: Machine-Checked Proofs of PBR $\psi$-Onticity, Peres–Mermin Contextuality, Busch Born-Rule Uniqueness, and Falsifiable Collapse Bounds*
- **Bilingual repository overviews:** [`BEYOND-COPENHAGEN-FOUNDATIONS.md`](../../theories/becoming/topics/BEYOND-COPENHAGEN-FOUNDATIONS.md) · [`BEYOND-COPENHAGEN-FOUNDATIONS.zh.md`](../../theories/becoming/topics/BEYOND-COPENHAGEN-FOUNDATIONS.zh.md)
- **Stratum 1 Lean 4 formal package (`5` modules, `145` authored theorems, `62` definitions, `9` types, `45` `HeadlineContracts`, `21/21` mandatory tampers & semantic walls):** [`experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/quantum-ontic-foundations-verification.json)
  - [`QuantumOnticFoundations/PBRTheorem.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/PBRTheorem.lean)
  - [`QuantumOnticFoundations/ContextualityMagicSquare.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/ContextualityMagicSquare.lean)
  - [`QuantumOnticFoundations/BornRuleUniqueness.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/BornRuleUniqueness.lean)
  - [`QuantumOnticFoundations/ObjectiveCollapseBounds.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/ObjectiveCollapseBounds.lean)
  - [`QuantumOnticFoundations.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations.lean) · [`HeadlineContracts.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/HeadlineContracts.lean)
- **Machine-checked citation ledger (`45` unique core theorem anchors `L1.1`–`L5.6`):** [`citations.json`](citations.json) · [`verify_citations.py`](verify_citations.py)
- **Independent dual-family blind review audit log:** [`companion/REFEREE-AUDIT-LOG.md`](companion/REFEREE-AUDIT-LOG.md)
- **Coordination & catalog note:** Sits beside `CFP1`–`CFP3` and sibling tracks `MultiObserverNoGo` (`CFP4`, reserved `paper16`) and `QuantumUniqueness` (`CFP5`, reserved `paper17`). Catalog wiring (`papers/CATALOG.json`, `papers/README.md`, `lakefile.toml`, `periphery-manifest.json`, `lean-architecture.json`, `_process/FOUNDATION-FREEZE-v1.json`) is intentionally left untouched on this branch for coordinator `HC1` merge-train integration (reserved slot: `paper18` / row `CFP6`).

## Local Verification Commands (`AGENTS.md` Rule 7: Local Only)

```bash
# 1. Fresh snapshot build of all 5 Lean 4 modules, Lake --no-build upstream trace & leaf
#    .olean byte check, kernel axiom & syntactic premise audit, 45 HeadlineContracts,
#    repo-root frozen-path verification, and 21 mandatory tamper controls
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/check_quantum_ontic_foundations.py

# 2. Fast re-verification against the saved receipt without rerunning tampers
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/check_quantum_ontic_foundations.py --check-only

# 3. Verify all 45 theorem citations, live source & checker SHA-256 digests, untruncated Lean
#    headers, all 21 tamper results, zero broken links, and 1-to-1 sync with paper-en.md §6.2
python3 -B -O papers/beyond-copenhagen-ontic-foundations/verify_citations.py --strict-lines --gate
```
