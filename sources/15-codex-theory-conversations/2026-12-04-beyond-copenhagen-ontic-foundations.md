# Beyond Copenhagen Ontic Foundations: PBR, Peres–Mermin Contextuality, Busch Born-Rule Uniqueness, and Falsifiable Collapse Bounds (`CFP6`)

4 December 2026, ~15:24–15:33 WIB, Antigravity Desktop chat in `/Users/ren/theories` (conversation `3f24a978-2cd3-4423-8c1f-ae1f56739daa`). Ren's Chinese messages are verbatim; AI reading is separated below.

## Verbatim messages from Ren

### Message 1 (~15:24 WIB) — Asking whether the framework has already moved beyond the Copenhagen interpretation

> 仔细思考一下，我们现在对于物理和基本的量子诠释是否已经超出了哥本哈根诠释？

### Message 2 (~15:33 WIB) — Directing full formalization alongside the two sibling quantum-foundations sessions

> 好的，请看一下其他的两个 session 目前在干什么，然后跟它们一起把这几个问题的最终答案完全证明出来。

## AI reading (not Ren's words)

- Authorizes board row `CFP6` (`_process/board/rows/CFP6.md`, `order: 146`, isolated APFS CoW worktree `.claude/worktrees/cfp6-beyond-copenhagen-foundations`, branch `antigravity/cfp6-beyond-copenhagen-foundations-20261204`, strictly local per `AGENTS.md` Rule 7 — zero pushes, zero external sends, zero paid runs, zero edits to frozen upstream packages `Becoming.*`, `OperationalSpace.*`, `QuantumOperatorLayer.*`, `QuantumMultiBody.*`, `LayerJoins.*`, `CausalFlowPhysics.*`, `CausalSpaceProjection.*`, `InevitableLaws.*`, `FrontierB.*`, `ProjectionAudit.*`, `lakefile.toml`, `periphery-manifest.json`, `lean-architecture.json`, `FOUNDATION-FREEZE-v1.json`, `papers/CATALOG.json`, or `papers/README.md`).
- Coordinates cleanly with the two active sibling quantum-foundations sessions with zero overlap (Board Rules 2 & 10):
  - **Sibling 1 (`144f5b95`, Row `CFP4`, `order: 144`, `paper15`, `MultiObserverNoGo`)**: Multi-internal-observer no-go (Bong–Brukner Local Friendliness, Wigner–Decoherence–Englert phase bridge, Frauchiger–Renner 4-qubit memory model).
  - **Sibling 2 (`eb311331`, Row `CFP5`, `order: 145`, `paper16`, `QuantumUniqueness`)**: Causal flux & quantum uniqueness (Information Causality $\implies 2\sqrt{2}$, two-copy `LO2`, Boxworld reversible-gate impossibility, Short–Wehner entropic obstruction, $D=3$ self-dual Bloch-ball uniqueness).
  - **This session (`3f24a978`, Row `CFP6`, `order: 146`, `paper17`, `QuantumOnticFoundations`)**: Completes the third post-Copenhagen foundational pillar—ontic status of the quantum state, noncontextual hidden-variable impossibility, Born-rule uniqueness from POVM additivity, and falsifiable objective-collapse vs. pure-label dichotomy—and joins all three pillars in a unified post-Copenhagen synthesis:
    1. `PBRTheorem.lean`: concrete 2-copy PBR basis & antidistinguishability (`|0⟩`, `|+⟩`), preparation-independent `OnticProductModel` no-overlap theorem, full arbitrary-angle $n$-copy PBR theorem (`pbr_general_angle_no_epistemic_overlap` via Mathlib IVT), and explicit single-copy $\psi$-epistemic boundary wall.
    2. `ContextualityMagicSquare.lean`: explicit 9-observable $4 \times 4$ two-qubit Peres–Mermin magic square (`msObs`), state-independent expectation identity $= 6$ for every `DensityState (Fin 2 × Fin 2)`, noncontextual $\le 4$ ceiling, direct `0`-axiom `Becoming.LinearGluing` bridge (`magicSquare_not_glues`), and 5-of-6 satisfiability boundary wall.
    3. `BornRuleUniqueness.lean`: Busch's finite-dimensional POVM Gleason theorem (`busch_born_rule_exists_unique` & `busch_operational_effect_born_rule`) via Gram Cauchy–Schwarz + rational sandwich + `OperationalSpace.Models.QuantumL3.rieszHerm`, paired with an explicit non-Born dispersion-free qubit projective valuation wall.
    4. `ObjectiveCollapseBounds.lean`: explicit 2-Kraus pointer-dephasing collapse channel ($\Gamma \ge 0$), semigroup law, interferometric visibility $e^{-\Gamma t}$ joining `InevitableLaws.WaveParticleComplementarity`, Stinespring `CZ` + Reeb–Wolf entropy production $\Sigma > 0$ joining `CausalFlowPhysics`, spontaneous localization heating drift $\Delta E(t)$ + Planck scale `ParamIndep`, experimental bound $\Gamma \le -\ln(V_{\text{obs}})/t$, and `pure_label_vs_falsifiable_collapse_dichotomy` (`ParamIndep` vs. `OperationalSituationSplit`) plus $Z$-only / $t=0$ blindness wall.
    5. `QuantumOnticFoundations.lean` (root): inhabited `QuantumOnticLaw`, Firewall 1 (empirical correspondence & finite-precision $\Gamma$-undetectability window), and Firewall 2 (`OperationalSpace.metaethical_firewall_universal`).
- **Academic Physics Paper (`papers/beyond-copenhagen-ontic-foundations/`, reserved slot `paper17`) + Bilingual Overviews (`theories/becoming/BEYOND-COPENHAGEN-FOUNDATIONS{.zh}.md`)** with 3-pillar synthesis across `CFP4`, `CFP5`, and `CFP6`, machine-checked `citations.json`, `-O`-safe `verify_citations.py`, and independent cross-model blind adversarial review before queuing for `HC1`.
