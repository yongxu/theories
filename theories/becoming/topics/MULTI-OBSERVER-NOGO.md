# Multi-Observer No-Go: Local Friendliness, Decoherence Phase Bridge, and Frauchiger–Renner (`CFP4`)

[Home](../../../README.md) · [中文](MULTI-OBSERVER-NOGO.zh.md) · [Academic Paper (EN)](../../../papers/multi-observer-local-friendliness/paper-en.md) · [Paper README](../../../papers/multi-observer-local-friendliness/README.md) · [Causal-Flow Physics](CAUSAL-FLOW-PHYSICS.md) · [Spaces & Projections](CAUSAL-SPACES-AND-PROJECTIONS.md) · [Inevitable Laws](INEVITABLE-LAWS-AND-LOSS.md) · [Formal Kernel](../KERNEL.md) · [Tests](../../../TESTS.md)

*4 December 2026 (Row `CFP4`, anchored in [Ren's 4 December directive](../../../sources/15-codex-theory-conversations/2026-12-04-multi-observer-local-friendliness-and-frauchiger-renner.md)).*

## 1. What upgrades here?

For a **single measuring device**, [`CausalSpaceProjection.stage4_measurement_interpretation_firewall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean) (`P5.10`) proves a purely logical underdetermination check (`ParamIndep`): collapse, Everett, and hidden-variable labels are indistinguishable when stipulated to give the same single-observer operational laws.

`MultiObserverNoGo` removes the external Heisenberg cut and treats the observer's laboratory and memory register as subsystems inside the same unitary causal flow:

```mermaid
flowchart TD
    S1["Single-Observer Firewall (CFP2 P5.10)<br/>Logical underdetermination via ParamIndep"] -->|"treat observer as internal subsystem"| LF["Local Friendliness (Bong et al. 2020)<br/>AOE + LocalAgency ⇒ |CHSH| ≤ 2<br/>Strictly weaker than Bell (3-setting PR-box = 4)"]
    S1 -->|"4-qubit memory circuit (R, Fbar, S, F)"| FR["Frauchiger–Renner (2018)<br/>P(ok,ok) = 1/12 > 0 & hRun ∧ (Q)∧(C)∧(S) → False<br/>Non-vacuous perspectival model drops (C)"]
    LF -->|"couple friend memory to bath (CFP1)"| Bridge["Decoherence–Broadcastability Bridge<br/>S₁F = √2(1 + Re c₀₁) · S₂F = (1+Re cA)(1+Re cB)/√2 − Im cA Im cB<br/>Englert (CFP3): D ≥ √(2√2 − 2) ⇒ |S₁F|, |S'₁F| ≤ 2"]
    FR -->|"non-commuting readout disturbance"| Bridge
    Bridge --> Quad["Interpretation-Cost Quadrilemma<br/>3 LF 2-of-3 witnesses + FR witness"]
    Quad --> FW1["Firewall 1: microscopic qubit N=1 ⇏ macroscopic η > √2−1"]
    Quad --> FW2["Firewall 2: physics ⇏ evaluative target (生生)"]
```

## 2. Premise–Theorem–Boundary Ledger

| Module | Exact premises | Machine-checked result | Honest boundary |
|---|---|---|---|
| [`LocalFriendliness.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/LocalFriendliness.lean) | Finite outcome tables with `AOE` (`a = c` when read) + `LocalAgency` (free-choice & locality marginals) | `oneFriend_implies_noSignaling`, `oneFriend_lf_chsh_le_two`, `twoFriend_lf_chsh_le_two`, `bellLocal_threeSetting_chsh_le_two`, `lf_strictly_weaker_than_bell`, `hasLocalAgency_without_aoe_can_signal` | Joint `AOE + LocalAgency` implies yet strictly strengthens `NoSignaling` via `(b, c)`/`(a, c)` marginals, whereas standalone `LocalAgency` without `AOE` permits Alice-from-Bob signaling |
| [`WignerDecoherencePhase.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean) | 3-qubit (`S₁, C, S₂`) & 4-qubit (`S₁, C, S₂, D`) controlled-unitary couplings with finite unitary baths `(V, ω)` | `oneFriend_quantum_chsh_exact`, `oneFriend_quantum_chsh_alt_exact`, `oneFriend_quantum_refutes_lf`, `oneFriend_englert_closes_both_chsh`, `twoFriend_quantum_chsh_exact`, `twoFriend_one_sided_full_decoherence_kills_lf`, `biased_bath_separates_oneFriend_and_twoFriend`, `wigner_reversal_entropy_accounting_bridge` | Finite-dimensional Hilbert spaces; fixed-setting CHSH restoration; 2-Friend uses independent wing baths; `M2.14` pairs two separate initialized `CFP1` protocols (`|+⟩⊗I/2 → CZ` with `c₀₁=0, D=0` vs. `bellPhiPlus → bellDisentangleU`) |
| [`FrauchigerRenner.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/FrauchigerRenner.lean) | Explicit 4-qubit unitary circuit (`CNOT → Ctrl-H → CNOT`) + occurring-run `hRun` and flattened `(Q), (C), (S)` | `fr_four_qubit_eq_hardy_embed`, `fr_ok_ok_prob_eq_one_twelfth` (`1/12 > 0`), `fr_three_zero_transitions`, `frauchiger_renner_nogo`, `fr_perspectival_model_satisfies_Q_and_S`, `fr_superobserver_basis_disturbs_friend`, `fr_lab_proj_noncommutes_with_pointer` | Run-conditional flattened first-order reconstruction (`hRun → Q ∧ C ∧ S → False`); nested modal knowledge operators $K_i K_j$ lie outside the flattened encoding; dropping `(C)` leaves `(Q)` & `(S)` non-vacuous |
| [`MultiObserverNoGo.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo.lean) | Combined `MultiObserverSystem`, `CandidateFriendTable`, `ParamIndep` | `single_observer_underdetermination_vs_multi_observer_nogo`, `interpretation_cost_quadrilemma` (all 3 LF 2-of-3 witnesses + FR `(Q)∧(S)∧¬(C)`), `perspectivalTableWitness_drops_only_aoe`, `multi_observer_firewall1_macroscopic_wall`, `multi_observer_firewall2_not_entails`, `multi_observer_cannot_entail_target` | Microscopic `N=1` qubit violations never entail macroscopic coherence preservation (Firewall 1); dynamics never choose `生生` (Firewall 2) |

## 3. Four-Way Interpretation-Cost Matrix

Accepting isolated superobserver interference (`MatchesIsolatedQuantum`) forces giving up at least one of the following assumptions (`interpretation_cost_quadrilemma`):

| Interpretation / Physical Route | What is dropped | What is kept (verified witness) | Empirical / structural cost |
|---|---|---|---|
| **Objective Collapse / Macroscopic Decoherence** | `MatchesIsolatedQuantum` (`decoheredTableWitness` reuses `x = 0` decohered `czFamily` table) | `HasAOE ∧ HasLocalAgency ∧ ¬ MatchesIsolatedQuantum` | Predicts testable breakdown of $S_{\mathrm{1F}} > 2$ above collapse scale (Firewall 1 leaves that scale open) |
| **Nonlocal / Bohmian Hidden Variables** | `HasLocalAgency` (`(b, c)` jointly depend on `x`) | `HasAOE ∧ ¬ HasLocalAgency ∧ MatchesIsolatedQuantum` (`nonlocalTableWitness`) | Unrevealed friend outcome `c` correlates in joint `(b, c)` distribution with Alice's setting `x` |
| **Relational (RQM) / Perspectival / Everett** | `HasAOE` / Cross-agent `(C)` | `¬ HasAOE ∧ HasLocalAgency ∧ MatchesIsolatedQuantum` (`perspectivalTableWitness`) + `FRQuantumSoundness ∧ FRSingleOutcome ∧ ¬ FRConsistency` (`perspectivalCertain`) | Facts are relative to causal interfaces; fixed-setting CHSH violations close once distinguishability reaches $D \ge \sqrt{2\sqrt{2}-2}$ (or phase coherence drops to $\|\operatorname{Re} c_{01}\| \le \sqrt{2}-1$) |
| **Superdeterminism** | Free choice / setting independence | Drops measurement independence outside `OneFriendModel` / `CandidateFriendTable` | Statistical correlation between past records and future choices |

## 4. Cross-Session Synergy (`CFP4` × `CFP5` × `CFP6`)

- **With `CFP1`–`CFP3` (landed):** Reuses `CausalFlowPhysics.pointerControlledUnitary`, `decoherenceFactor`, `cz_einselection_entropy_and_classicality`, `past_hypothesis_necessary_bell_countermodel`, `CausalSpaceProjection.hadamardU`, `stage4_measurement_interpretation_firewall`, and `InevitableLaws.englert_wave_particle_inequality` with zero duplicated definitions and zero `UniversalKernel` imports.
- **With `CFP5` (`QuantumUniqueness`, reserved slot `paper17`):** While `CFP5` explains from causal information bounds (`InformationCausality`, `LocalOrthogonality`) why quantum correlations stop at Tsirelson's $2\sqrt{2}$ rather than the PR-box value $4$, `CFP4` uses that same PR-box separation (`lf_strictly_weaker_than_bell`) to show Local Friendliness is strictly weaker than Bell's theorem and maps how decoherence controls the transition inside $2 < S \le 2\sqrt{2}$.
- **With `CFP6` (`QuantumOnticFoundations`, reserved slot `paper18`):** `CFP4` supplies the multi-observer relational/perspectival no-go pillar (`MultiObserverNoGo` frozen metadata recorded on the [workboard](../../../_process/BECOMING-WORKBOARD.md)), complementing `CFP6`'s PBR $\psi$-onticity, Peres–Mermin contextuality, Busch Born rule, and falsifiable collapse bounds (`BEYOND-COPENHAGEN-FOUNDATIONS.md`).

## 5. Reproduce Verification Locally (`AGENTS.md` Rule 7)

Verified package state: `4` Lean modules (`105` authored theorems, `59` definitions, `9` types), `30` `HeadlineContracts` examples, `21/21` passing tamper controls, standard Lean axioms only (`multi-observer-nogo-verification.json` SHA-256 prefix `6d90eb8b25b1`).

```sh
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/check_multi_observer_nogo.py
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/check_multi_observer_nogo.py --check-only
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/test_multi_observer_nogo_tampers.py
python3 -B -O papers/multi-observer-local-friendliness/verify_citations.py --strict-lines --gate
```
