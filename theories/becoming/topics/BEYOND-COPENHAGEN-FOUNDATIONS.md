# Beyond Copenhagen Ontic Foundations (`BEYOND-COPENHAGEN-FOUNDATIONS` · `CFP6`)

[Home](../../../README.md) · [中文](BEYOND-COPENHAGEN-FOUNDATIONS.zh.md) · [Paper 18 (EN)](../../../papers/beyond-copenhagen-ontic-foundations/paper-en.md) · [Paper README](../../../papers/beyond-copenhagen-ontic-foundations/README.md) · [Formal Kernel `KERNEL`](../KERNEL.md) · [Canonical Map](CANONICAL-MAP.md) · [Causal Flow Physics](CAUSAL-FLOW-PHYSICS.md) · [Causal Spaces & Projections](CAUSAL-SPACES-AND-PROJECTIONS.md) · [Inevitable Laws & Loss](INEVITABLE-LAWS-AND-LOSS.md) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md) · [Direction](../../../_process/DIRECTION.md) · [Workboard](../../../_process/BECOMING-WORKBOARD.md)

*4 December 2026 (`CFP6` · Reserved Slot: `paper18`, anchored to [Ren's 4 December instruction](../../../sources/15-codex-theory-conversations/2026-12-04-beyond-copenhagen-ontic-foundations.md), extending the post-Copenhagen foundations program alongside `CFP1`–`CFP3` and sibling tracks `MultiObserverNoGo` / `CFP4` / `paper16` and `QuantumUniqueness` / `CFP5` / `paper17`).*

> **Core Structural Finding (Three-Pillar Post-Copenhagen Map, Strict Three-Strata Discipline):** Across the repository's quantum foundations line, unformalized Copenhagen textbook assumptions ("the wavefunction is merely a bookkeeping rule over classical outcomes behind an unanalyzed classical cut") are replaced by machine-checked conditional theorems across three complementary tracks—while explicitly preserving interpretive freedom where empirically underdetermined (`stage4_measurement_interpretation_firewall`): **first** structurally (`CFP1`–`CFP5`)—unitary emergence, Reeb–Wolf entropy production, exact projection factorizations, Bong–Brukner Local Friendliness / Frauchiger–Renner multi-observer obstructions (`MultiObserverNoGo`, `CFP4`: `4` modules, post-audit `105` theorems / `59` defs / `9` types, `oneFriend_lf_chsh_le_two`, `frauchiger_renner_nogo`), and Information Causality / $D=3$ Bloch-ball uniqueness (`QuantumUniqueness`, `CFP5`: `6` modules, `221` theorems, `71/71` `HeadlineContracts`, `25/25` tampers, `five_regime_funnel_witness_holds`, `prBox_multi_pillar_obstruction`, plus Boxworld continuous-path / entanglement-generation no-go while constructing 8 discrete single-gbit symmetries); and **second** ontically (`QuantumOnticFoundations`, `CFP6`)—under discrete preparation independence multi-copy antidistinguishability excludes point-mass epistemic overlap (`PBR`), no noncontextual `±1` valuation recovers two-qubit observables (`Peres–Mermin` `= 6` vs. `≤ 4`), additive POVM probability forces a unique Born density state (`Busch`), and two-Kraus pointer dephasing yields empirically testable visibility bounds (`Γ ≤ -log v_obs / t`, `Σ > 0` on `|+⟩` under `CZ`) alongside verbal label freedom. Equally sharp boundary walls (Firewall 1) and evaluative independence (Firewall 2, **生生**) block any metaphysical overreach.

---

## 1. Three-Pillar Post-Copenhagen Landscape (`CFP1`–`CFP6`)

```mermaid
flowchart TD
    Core["Immanent Unfolding · Structural Grain (理) & Seeing from Within (见道)"]

    subgraph P1["Pillar I: Decoherence, Horizons & Multi-Observer No-Go"]
        CFP13["CFP1–CFP3: CausalFlowPhysics · CausalSpaceProjection · InevitableLaws<br/>CZ pinching · Reeb–Wolf Σ > 0 · Englert V²+D² ≤ 1 · Interpretive label firewall"]
        CFP4["Sibling Track CFP4 (MultiObserverNoGo · paper16)<br/>Bong–Brukner Local Friendliness (AOE + LocalAgency) · Frauchiger–Renner 4-qubit memory"]
    end

    subgraph P2["Pillar II: Operational Quantum Reconstruction"]
        CFP5["Sibling Track CFP5 (QuantumUniqueness · paper17)<br/>Information Causality ⇒ 2√2 · LO2 · Boxworld continuous-path no-go · D = 3 Bloch ball"]
    end

    subgraph P3["Pillar III: CFP6 QuantumOnticFoundations (This Package · paper18)"]
        M1["1. PBR ψ-Ontic Theorem<br/>Atomic-weight amplitude ratio t ∈ (0,1] n-copy IVT + 2-copy<br/>Wall: n = 1 Fin 3 (Z,X) overlap + Fin 2 ontic witness"]
        M2["2. Peres–Mermin Contextuality<br/>Score = 6 ∀ ρ vs ≤ 4 · 0-axiom LinearGluing<br/>Wall: 5-of-6 contexts satisfiable (Situational)"]
        M3["3. Busch POVM Born Uniqueness<br/>Gram P ≤ (Tr P)·I ⇒ ∃! ρ for additive effects<br/>Wall: d = 2 Fin 2 {0,1} non-Born projective valuation"]
        M4["4. Objective Collapse Bounds<br/>2-Kraus dephasing · Γ ≤ -log v_obs / t · Σ > 0 on |+⟩<br/>Wall: pointer-only Z & t = 0 blindness"]
    end

    FW1["Firewall 1 (Rule 2 · Empirical Correspondence)<br/>Collapse undetectability window (traceDist < ε)<br/>Atomic prep independence, POVM additivity, calibration"]
    FW2["Firewall 2 (ParamIndep · metaethical_firewall_universal)<br/>Unitary/ontic laws omit (Γ,r_C) & never entail 生生 or Unrestricted"]

    Core --> P1 & P2 & P3
    M1 & M2 & M3 & M4 -. "bounded by" .-> FW1
    M1 & M2 & M3 & M4 -. "independent of" .-> FW2
```

---

## 2. Four Modules & Sharp Boundary Walls (`QuantumOnticFoundations`)

| Module | Proved Structural Results | Sharp Countermodel / Boundary Wall | Empirical Premise (`Firewall 1`) | Honest Open Boundary |
|---|---|---|---|---|
| [`PBRTheorem.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/PBRTheorem.lean) | Concrete 2-copy antidistinguishability (`\|0⟩, \|+⟩`); general amplitude ratio $t \in (0, 1]$ $n$-copy IVT + unitary `H^{⊗ n} D_β` exclusion of shared-point `OnticOverlapWitness` for discrete/atomic weights (`HasSum`) | **Single-copy wall** (`single_copy_epistemic_overlap_possible`): explicit `Fin 3` `n = 1` $\psi$-epistemic model reproducing $Z$ and $X$ statistics on `\|0⟩, \|+⟩` with overlap `1/2`; explicit `Fin 2` deterministic ontic witness (`deterministicOnticPBRModel_reproducesBorn`) | Discrete preparation weights (`HasSum`) and **preparation independence** across multi-copy tests (`M.prodWeight`) | Continuous atomless $\Lambda$ measures, infinite-dimensional QFT & non-independent/retrocausal loopholes |
| [`ContextualityMagicSquare.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/ContextualityMagicSquare.lean) | Complex $4 \times 4$ Peres–Mermin involutions; state-independent quantum score `= 6` for **every** `DensityState (Fin 4)` vs. classical ceiling `≤ 4` & convex mixtures; `0`-axiom `Becoming.Gluing` / `Becoming.LinearGluing` obstruction under matched `within` and `Respects` | **5-of-6 wall** (`peres_mermin_five_contexts_satisfiable`, `peres_mermin_operational_situational_split`): dropping any single line `d` yields a `±1` model matching 5 line triple-product expectations while 6th splits `≤ 4` vs. `6` | Noncontextual pre-existing assignments across all six commuting parity lines | Continuous-variable KS bounds & state-preparation fidelity calibration |
| [`BornRuleUniqueness.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/BornRuleUniqueness.lean) | Spectral-theorem-free Gram + Cauchy–Schwarz proof of `P ≤ (Tr P).re • 1` + scalar-shift split; Busch finite-dimensional POVM Gleason uniqueness (`∃! ρ` for every `EffectProbabilityMeasure n`); `OperationalSpace.Effect` bridge | **Qubit ($d = 2$) projective wall** (`qubit_projective_nonborn_valuation_exists`): explicit `{0, 1}`-valued dispersion-free valuation on qubit projectors obeying complement additivity (`-Im P_01` final tie-break) yet realized by no `DensityState (Fin 2)` | **Full POVM effect additivity** on convex combinations / noisy measurements rather than orthogonal projectors alone | Infinite-dimensional type-III von Neumann factors; physical origin of single-shot relative frequencies |
| [`ObjectiveCollapseBounds.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/ObjectiveCollapseBounds.lean) | Explicit 2-Kraus pointer-dephasing semigroup (`collapseChannel`); exact visibility `exp(-Γ t)` linked to `InevitableLaws.fringeVisibility`; `Γ ≤ -log(vObs)/t`; `CZ` Stinespring equivalence + Reeb–Wolf `Σ > 0` on `∣+⟩`; externally stipulated 1D heating drift `> 0`; unitary-vs.-dephasing split + `stage4` label firewall | **Pointer / zero-time blindness wall** (`collapse_blind_on_pointer_only_or_zero_time`): `Z`-pointer statistics and `t = 0` are invariant for all `Γ ≥ 0`; **Omitted-parameter scale wall** (`collapse_scale_paramIndep_firewall`): `PureUnitaryStructureLaw` omits `(Γ, r_C)` | Unitary interferometer isolation and calibrated lower bound $0 < v_{\rm obs} \le e^{-\Gamma t}$ with finite precision $\varepsilon > 0$ | Infinite-dimensional spatial CSL/DP models & experimental gravitational/environmental noise floor |
| [`QuantumOnticFoundations.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations.lean) | Inhabited joint `QuantumOnticLaw cfg` (including `cfg.d`) summarizing the 4 within-package modules; **Firewall 1** collapse undetectability window (`traceDist < ε`) + `bellReleaseTrace`; **Firewall 2** via `OperationalSpace.metaethical_firewall_universal` & `ParamIndep` | Arbitrary small positive `Γ` hides beneath any empirical tolerance `ε > 0`; evaluative targets (`Becoming.Unrestricted`, **生生**) remain non-entailed | Operational correspondence recognized empirically (`Rule 2`), never certified for all time | Ethical orientation (**生生**) held openly beside physics without conflation |

---

## 3. Interpretive Seam with `CGG v3.0` (`CognitiveSubstrate` · `W2`/`W3` Host-Bridge Boundary)

- **Seam observation (explicitly labeled as an architectural interpretation):** Independently verified alongside this line, `CGG2` (`CognitiveSubstrate`, landed on `main` @ `46b92b9616`, `118` authored theorems; combined with `CGG1` [`158` theorems] and `CGG3` [`55` theorems] into `331` `0`-axiom theorems under separate provenance) ran a `125`-theorem Ring 1–3 stress test (`39` core + `31` extension = `70` absorbed, `26` requiring Mathlib host bridge, `29` residual `W2` continuous real analysis & `W3` complex PSD operator walls).
- **`CFP6` aligns cleanly with that boundary:** `ContextualityMagicSquare`'s `Becoming.LinearGluing`/`Gluing` obstruction stays at strict `0` axioms `[]`; `BornRuleUniqueness`'s `psd_le_trace_smul_one` removes full spectral decomposition from Busch's theorem (requiring only Gram factorization `L * Lᴴ` + Cauchy–Schwarz, sharpening `W3`); and PBR IVT phase existence plus `collapseChannel` (`exp`/`log` + Reeb–Wolf `Σ > 0` on `|+⟩`) inhabit the `W2`/`W3` Mathlib bridge. Operationally, `LiveCognition`'s `surprise_witnesses_blindness` / `refine_splits_blind_fiber` mirrors `CFP6`'s 5-of-6 magic-square fiber split and `Z`-pointer vs. `X`-coherence split.

---

## 4. Local Reproducible Verification (`AGENTS.md` Rule 7: Local Only)

```bash
# 1. Fresh snapshot compile of all 5 Lean 4 modules, Lake --no-build upstream trace & leaf
#    .olean byte check, kernel axiom & syntactic premise audit, 45 HeadlineContracts,
#    repo-root frozen-path check, and all 21 mandatory tamper & semantic-wall controls
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/check_quantum_ontic_foundations.py

# 2. Fast receipt & source digest cross-check without rerunning tampers
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/check_quantum_ontic_foundations.py --check-only

# 3. Verify all 45 theorem anchors, SHA-256 digests, untruncated Lean headers, 21 tamper
#    results, zero broken markdown links, and 1-to-1 sync with Paper 18 §6.2
python3 -B -O papers/beyond-copenhagen-ontic-foundations/verify_citations.py --strict-lines --gate
```
