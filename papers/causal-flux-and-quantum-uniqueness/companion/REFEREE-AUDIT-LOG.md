# Paper 17 referee audit log

## Verification evidence

The post-Round 2 clean-snapshot receipt is dated `20261204T220438Z` (2026-12-04 22:04:38 UTC), using `leanprover/lean4:v4.30.0-rc2` with `python_optimize: true`. Its SHA-256 is `ebb36b910b5425e1987f6f8a7ad5cccd100e31ca8d7bd7e90dcdbe63b4711594`. [Verification receipt](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/quantum-uniqueness-verification.json)

This receipt supersedes the post-Round 1 snapshot `4e584e3f8b9d51617a47e56bf9356777372acfd6fdab60b0b014ac364f136ad4` (`20261204T182044Z`) and pre-audit snapshot `b121d60e950796d074b07a9fad85497b0c2a4b2600f8d93e2a09262b19a637f8` (`20261204T125717Z`) after full Round 2 remediation of the dual-family blind review (`cx -m astra`: 0 Critical / 6 Major / 3 Minor; `claude -p --model opus`: MINOR REVISION, 1 Major ref + 6 Minor) following the slot shift to **Paper 17** (`paper17`).

| Check | Result |
|---|---|
| Authored declarations | 227 theorems, 114 definitions, and 7 types across six modules |
| Standalone headline contracts | 78 direct theorem contracts + 1 bundle projection contract (`QuantumUniquenessLaw`) verified in `HeadlineContracts.lean` (`headline_contracts_verified: true`) |
| Tamper & mutation controls | 31/31 passed (`tampers_checked: true`), including tightened definition-mutation controls (`def_mutation_ballepr_zero`, `def_mutation_prbox_uniform`), `uniqueness_law_dim4_wall`, and `gate3b_law_trivial_field_rejected` |
| Anti-drift gates | `scanned_theorems: 227`, `gate2_underscore_premises: 0`, `gate3a_empty_firewall2: 0`, `gate3b_law_trivial_field_violations: 0`, `gate3b_prop_bundle_violations: 0`, `gate3b_tuple_conjunctions: 0`, `gate4_scope_valid: true` |
| Source and axioms | Zero `sorry`, zero `UniversalKernel` imports. Standard axioms `{Classical.choice, Quot.sound, propext}` plus two explicitly pinned 0-axiom `{}` theorems (`almost_quantum_static_law_cannot_separate` L755 and `quantum_uniqueness_open_frontier_wall` L319). |
| Frozen paths | `frozen_paths_checked_untouched: true` (covers all frozen kernel/physics/frontier paths, `lakefile.toml`, `periphery-manifest.json`, and shared catalog/index files) |
| Paper 17 citation anchors | 50/50 verified in `--strict-lines --gate` mode with zero line shifts, `required_claim_terms`, `forbidden_claim_patterns`, and pinned `{}` zero-axiom checks. [Manifest](../citations.json) · [Manuscript §6.2](../paper-en.md#62-theorem-to-lean-verification-table) |

## Sources bound to the receipt

| Authored module | SHA-256 |
|---|---|
| [QuantumUniqueness](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness.lean) | `8e04e92335723532a23553d8bebf12c44e90eb4ae386818b6835e3ee0a29bf54` |
| [QuantumUniqueness.InformationCausality](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/InformationCausality.lean) | `75f3f334c589308e3381143c01337f98a8e2ee181a39969cb93a2ee23ef7b09b` |
| [QuantumUniqueness.LocalOrthogonality](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/LocalOrthogonality.lean) | `f3120d2b7315fd842ed011a14d83ad8d5072cbc347e398c423a2d0de9d559d5a` |
| [QuantumUniqueness.BoxworldDynamicalTriviality](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/BoxworldDynamicalTriviality.lean) | `24139984f5030243e4d3318e3e48c3cc6dd56d9b0e55d532fd5945b7923362de` |
| [QuantumUniqueness.EntropicObstruction](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/EntropicObstruction.lean) | `1dbc7edc37948c3368e676a3ac68760d346c337766967af1c5919a6c593b42f0` |
| [QuantumUniqueness.BlochBallUniqueness](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/BlochBallUniqueness.lean) | `64686b03b37aa722daafc7fed88ff6b4392d5fa03594119dc8dfbeec1a590b61` |

| Package checker input | SHA-256 |
|---|---|
| [HeadlineContracts.lean](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/HeadlineContracts.lean) | `2be31ce6feff571ce6d52e401e06e9523c40d8e5a6b25bd5ca6bfd2c97ee7443` |
| [check_quantum_uniqueness.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/check_quantum_uniqueness.py) | `ce1fe90236aaf895439e2edfdf527613440629192d668e930580a13f5a909ff6` |
| [test_quantum_uniqueness_tampers.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/test_quantum_uniqueness_tampers.py) | `e4dce440de4068eb6a331eb42d96016014287a8e8ed5b90205f07ebd85b8f854` |

The Paper 17 citation checker has SHA-256 `0d71a8ef76e1eb7ffd78b9b9740b68c722e577a19140edf913a39cd7dc6bb973`. [verify_citations.py](../verify_citations.py)

| Mandatory tamper / mutation control | Receipt result |
|---|---|
| `almost_quantum_static_separation_wall` | `passed` |
| `bloch_ball_dim4_epr_wall` | `passed` |
| `boxworld_reversible_entangling_wall` | `passed` |
| `bundle_field_drop` | `passed` |
| `char_literal_positive_control` | `passed` |
| `check_only_receipt_mismatch` | `passed` |
| `def_mutation_ballepr_zero` | `passed` |
| `def_mutation_prbox_uniform` | `passed` |
| `environment_attribute` | `passed` |
| `environment_extern` | `passed` |
| `environment_implemented_by` | `passed` |
| `environment_unsafe` | `passed` |
| `evaluative_independence_wall` | `passed` |
| `forbidden_imports` | `passed` |
| `frozen_paper_catalog_guard` | `passed` |
| `gate3a_empty_firewall2_rejected` | `passed` |
| `gate3b_law_trivial_field_rejected` | `passed` |
| `gate3b_prop_bundle_without_param_rejected` | `passed` |
| `gate3b_tuple_conjunction_rejected` | `passed` |
| `headline_type_drift` | `passed` |
| `lexical_injection` | `passed` |
| `missing_or_renamed_tamper_receipt` | `passed` |
| `positive_control` | `passed` |
| `pr_box_entropy_wall` | `passed` |
| `pr_box_ic_wall` | `passed` |
| `pr_box_lo2_wall` | `passed` |
| `source_hygiene` | `passed` |
| `uniqueness_law_dim4_wall` | `passed` |
| `unreferenced_axiom_leak` | `passed` |
| `unused_kernel_premise` | `passed` |
| `unused_variable_warning` | `passed` |

## Round 1 Independent Dual-Family Blind Audit

| Family / reviewer | Session and execution | Initial verdict and summary |
|---|---|---|
| OpenAI Codex (`cx -m astra`) | Read-only blind audit of Lean package, checker, Paper 17 manuscript, and bilingual guides | Identified overclaiming in the original title/Figure 1 (`NSBox → ℂ²`), `y`-leak in Alice's depolarization shift, non-isotropic IC gap (Allcock et al. 2009), `CausalInfoFlux` / `FiveRegimeFunnelWitness` padding, `SO(D)` vs planar `SO(2)` transitivity, `BallBip` ansatz assumptions, `d ≥ 2` real-vs-complex wording, and verifier claim-term hardening. |
| Anthropic Claude (`claude -p --model opus`) | Read-only blind audit of Lean package, receipts, Paper 17 manuscript, and bilingual guides | Independently flagged the same scope/calibration gaps (`NSBox → BallBip` bridge vs external literature, `D = 4` loophole in unpadded root law, `uniformBox` vs physical $\tilde{Q} \setminus Q$, fixed CHSH `X/Y` entropy comparison vs rank-1 readout, counterfactual `ClassicalJointPRDist`, exact-table `EmpiricalPrefixMonitor` limits, and `diag(1,1,-1)` chiral sector qualification). |

## Remediation ledger (Lean + Paper 17 + Guides + Verifier)

| Item | Resolution and verified evidence | Status |
|---|---|---|
| R1. Slot shift (provisional 16 → `Paper 17`) | Updated all references across `paper-en.md`, `README.md`, `citations.json`, `verify_citations.py`, `REFEREE-AUDIT-LOG.md`, `QUANTUM-UNIQUENESS.md`, and `QUANTUM-UNIQUENESS.zh.md`; `verify_citations.py` rejects stale slot-16 labels. | Closed |
| R2. Title, Abstract & Figure 1 scope | Reframed title to *Four Post-Quantum Obstructions and Conditional Self-Dual Bloch-Ball Uniqueness ($D=3$)*; separated Branches A, B, C in Figure 1 with dotted external reconstruction arrows (`Masanes–Müller`, `CDP`, `Dakić–Brukner`); withdrew any claim of deriving $\mathbb{C}^2$ from `NSBox` alone. | Closed |
| R3. Pillar 1 local depolarization & Allcock gap | Fixed `depolarizeTableFun` to `(a ⊕ γ ⊕ βx, b ⊕ γ ⊕ αy ⊕ αβ)` (no `y` on Alice); renamed `SatisfiesDepolarizedVanDamIC`; deleted `CausalInfoFlux`; added `allcock_biased_box_passes_depolarized_ic_exceeds_uffink` (L609); described `vanDamTreeSuccess` honestly as the i.i.d. bias-product recurrence over 1-box decoding. | Closed |
| R4. Pillar 2 `LO₂` & $\tilde{Q}$ schema | Qualified `lo2Clique` / `4/√5 - 1` as specific to the 5-event clique on isotropic boxes, `quantum_projective_satisfies_lo` (L500) to binary inputs/outcomes, and `almost_quantum_static_law_cannot_separate` (L755, `{}`) as a 0-axiom `ParamIndep` logical schema while citing Navascués et al. (2015) externally. | Closed |
| R5. Pillar 3 Boxworld dynamics | Clarified continuous no-go applies to reversible `RevAuto`, non-product `prBoxState` stays `4` under `id`, and full `SLOC ⋊ S₂` classification belongs to Gross et al. (2010). | Closed |
| R6. Pillar 4 entropy scope | Clarified `gbitBipMinMeasEnt` uses the four fixed CHSH `X/Y` settings (apples-to-apples vs `bellPhiPlus` rank-1 readout), `ConsistentCausalEntropyOnPRBox` axiomatizes Short–Wehner / Al-Safi–Short table constraints, `ClassicalJointPRDist` assumes counterfactual 4-variable independence, and `QuantumL3` Reeb–Wolf is a one-sided reference. | Closed |
| R7. Pillar 5 Bloch-ball transitivity & ansatz | Added Householder all-pairs pure-state transitivity `ballGPT_orthogonal_pure_transitive` (L438); narrowed `ballGPT_continuous_reversible_ge_two` (L710) to planar `SO(2)`; specified `1 ≤ D` on `ballBip_pairing_unique` (L1338); documented local tomography (`dim = (D+1)^2`) and `ballBipInner` normalization as explicit ansatz premises (`selfDual_ansatz_epr_candidate_forces_D_eq_three` L1538); clarified 4-vector Gram matrix & `diag(1,1,-1)` `+1/2` pairing; corrected `$d ≥ 2$` real-vs-complex wording (`CausalSpaceProjection`). | Closed |
| R8. Root contingent law & Firewalls | Removed deleted `FiveRegimeFunnelWitness` / `QuantumQubitRealization`; anchored tightened unpadded `QuantumUniquenessLaw` (`quantumUniquenessLaw_forbids_dim_four` L167, `prBox_inadmissible_under_uniqueness_law` L186); qualified `EmpiricalPrefixMonitor` (L255) as exact-table CHSH only; pinned `quantum_uniqueness_open_frontier_wall` (L315, `{}`). | Closed |
| R9. Literature & verifier hardening (Round 1) | Added Allcock et al. (2009), Al-Safi & Short (2011), Müller & Masanes (2013), and 2014 JMP Bloch-ball citation (refined in R10); hardened `citations.json` + `verify_citations.py` (`required_claim_terms`, `30` tamper controls, `78 + 1` contracts, `227/114/7` counts, `2` `{}` theorems, `paper17` guard). | Closed |

## Round 2 Independent Dual-Family Blind Audit

| Family / reviewer | Session and execution | Round 2 verdict and summary |
|---|---|---|
| OpenAI Codex (`cx -m astra`) | Read-only blind audit of Lean package, checker, Paper 17 manuscript, verifier, and bilingual guides | **0 Critical / 6 Major / 3 Minor.** Flagged `gate3b` trivial law-field hole in `check_quantum_uniqueness.py`, permissive `def_mutation_*` regexes and non-exhaustive `--check-only` comparator, Ref 15 author/journal error + missing Uffink (2002), Allcock correlator asymmetry vs marginal uniformity + Pawłowski bridge, `bellPhiPlus` CHSH-setting entropy (`≈ 1.1096` vs `Z ⊗ Z` `log 2` vs rank-1 `0`), `ballEPRMat` `det = +1` reflection convention, `T` / `T + 1` Firewall 1 phrasing, and `verify_citations.py` negative `forbidden_claim_patterns` + `{}`-to-`propext` pinning. |
| Anthropic Claude (`claude -p --model opus`) | Read-only blind audit of Lean package, receipts, Paper 17 manuscript, verifier, and bilingual guides | **MINOR REVISION (1 Major + 6 Minor).** Independently caught Ref 15 bibliographic mismatch (corrected to Masanes, Müller, Augusiak & Pérez-García 2014, JMP 55, 122203) plus 6 Minor calibrations: Pawłowski bridge on `allcockBiasedBox`, Fritz et al. (2013) 10-event `LO₂` clique (`E = 3/4`), 16 extreme product rays generating effects and constant continuous `RevAuto` paths, planar `SO(2)` vs Householder `O(D)` transitivity, `P2.6` (Std 3) vs `P2.7` (`{}`) axiom contrast, and `verify_citations.py` `forbidden_claim_patterns` + `{}` pinning. |

## Round 2 Remediation Ledger

| Item | Resolution and verified evidence | Status |
|---|---|---|
| R10. Ref 15 & external-literature precision | Corrected Ref 15 to Masanes, Müller, Augusiak, and Pérez-García (2014), *J. Math. Phys.* **55**, 122203 ([arXiv:1111.4060](https://arxiv.org/abs/1111.4060), DOI `10.1063/1.4903510`); added Uffink (2002), *PRL* **88**, 230406 as Ref 21; attributed Pawłowski et al. (2009) for operational IC $\to$ depolarized IC and Fritz et al. (2013) 10-event `LO₂` clique (`E = 3/4`) in `paper-en.md`, `QUANTUM-UNIQUENESS.md`, and `QUANTUM-UNIQUENESS.zh.md`. | Closed |
| R11. Lean checker & tamper hardening (`31/31`) | Added `gate3b_law_trivial_field_violations` gate and `gate3b_law_trivial_field_rejected` tamper test (`31/31` passing controls); tightened `def_mutation_prbox_uniform` & `def_mutation_ballepr_zero` to require exact `Uniform` / `zero` targets; hardened `--check-only` receipt comparator (`check_quantum_uniqueness.py` SHA-256 `ce1fe90236aa...`); updated Lean docstrings in `QuantumUniqueness.lean` and submodules. | Closed |
| R12. Prose & anchor mathematical calibration | Calibrated `allcockBiasedBox` (uniform marginals, asymmetric correlators, `221/200 > 1` on `P1.7` L614), `bellPhiPlus` entropy (`≈ 1.1096` nats at CHSH optimal settings, `log 2` under `Z ⊗ Z`, `0` on rank-1 readout), `P2.6` (`StaticLOAndTsirelson`, Std 3) vs `P2.7` (0-axiom `{}`), 16 extreme product rays and constant continuous `RevAuto` paths, planar `SO(2)` + all-pairs Householder `O(D)` transitivity, `ballEPRMat 3 1` reflected `det = +1` convention vs `ballBellRefl i` (`det = -1`) without needing a product bound (`P5.7`–`P5.12` L1342–1626), and Firewall 1 switch at `T` before `T + 1` (`P6.10` L283). | Closed |
| R13. Verifier negative gates & zero-axiom pinning | Upgraded `verify_citations.py` (`0d71a8ef76e1...`) and `citations.json` with `forbidden_claim_patterns`, `FORBIDDEN_MANUSCRIPT_TOKENS`, `gate3b_law_trivial_field_violations == 0`, `31` mandatory tampers, tightened claim terms (`P1.7`, `P2.6`, `P2.7`, `P6.10`), and symmetric `{}` zero-axiom pinning rejecting `{}`-to-`Std 3` swaps on `P2.7` and `P6.11`. | Closed |

## Pre-submission self-audit (Post-Round 2, 5 December 2026)

- `python3 -B -O papers/causal-flux-and-quantum-uniqueness/verify_citations.py --strict-lines --gate` — verifies all 50 anchors (`P1.1`–`P6.13`), complete normalized headers, `required_claim_terms`, `forbidden_claim_patterns`, `FORBIDDEN_MANUSCRIPT_TOKENS`, exact lines, pinned `{}` axioms, all 6 module SHA-256s, all 3 checker SHA-256s, 31/31 tamper controls, `78 + 1` contracts, and all anti-drift gates (`gate3b_law_trivial_field_violations = 0`).
- `python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/check_quantum_uniqueness.py --check-only` — exits 0 against the clean receipt `ebb36b910b54...`.
- Relative link, line-anchor, and hygiene sweep across [paper-en.md](../paper-en.md), [README.md](../README.md), [QUANTUM-UNIQUENESS.md](../../../theories/becoming/topics/QUANTUM-UNIQUENESS.md), [QUANTUM-UNIQUENESS.zh.md](../../../theories/becoming/topics/QUANTUM-UNIQUENESS.zh.md), and this log — zero broken links, zero unresolved placeholders, zero stale slot-16 labels, zero forbidden manuscript tokens, and zero links to individual board row files or unlanded sibling tracks.
