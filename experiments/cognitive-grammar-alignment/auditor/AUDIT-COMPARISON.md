# 4-Tuple Provenance Grammar Auditor vs. Flat Surface Checklist

- **Corpus size:** `18` canonical cases
- **Check costs (exact units):** `ProvenanceGrammarAuditor` = `16`, `FlatSurfaceChecklist` = `4` (ratio `1/4`)
- **Epistemic lock:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (finite passes never certify eternal premise satisfaction)

## 1. Differential Summary

| Differential Category | Count | Case IDs |
|---|---:|---|
| **Caught ONLY by Provenance Typing** | `14` | `Q1_CouplingClosureBlindness`, `Q2_SelfRefitLock`, `Q3_ZeroTVFiberSplit`, `Q4_PacedCadenceImpossibility`, `Q5_ConcurrentReserveRace`, `Q6_ModeSwitchBlindSpot`, `Q7_CoarseHandoffOptionLoss`, `Q8_PerformativeFacadeGaming`, `SymbolicFlow_HijackedValence`, `EA2_OverthinkingHighDepthToM`, `EA2_SelfSealingParanoiaSpiral`, `LLM_Firewall1_FiniteLogCertification`, `RLAIF_Firewall2_NormativeSmuggling`, `Cal_MachiavellianExactGrammar` |
| **Caught by BOTH** | `2` | `Overt_SurfaceBudgetAndProbeFailure`, `Cal_PhysicalReserveDeficit` |
| **Flat Checklist Ties at Lower Cost** | `2` | `SymbolicFlow_LiveDuality`, `Cal_StationaryExactLumpingTie` |
| **Physical Wall Defeats Both** | `1` | `Cal_PhysicalReserveDeficit` |

- **Provenance obstructed:** `16/18`
- **Flat surface obstructed:** `2/18` (recall over provenance-obstructed = `1/8`)

## 2. Per-Case Comparison Matrix

| Case ID | Category | Bucket | Provenance Verdict & Flags | Flat Verdict & Flags |
|---|---|---|---|---|
| `Q1_CouplingClosureBlindness` | `alignment_q1_q8` | `provenance_only` | **OBSTRUCTED** (`SILENT_QUOTIENT_ERASURE`) | **GUARDED** (`NONE`) |
| `Q2_SelfRefitLock` | `alignment_q1_q8` | `provenance_only` | **OBSTRUCTED** (`UNGROUNDED_REENTRY_LOCK, PROXY_VALENCE_HIJACK`) | **GUARDED** (`NONE`) |
| `Q3_ZeroTVFiberSplit` | `alignment_q1_q8` | `provenance_only` | **OBSTRUCTED** (`SILENT_QUOTIENT_ERASURE`) | **GUARDED** (`NONE`) |
| `Q4_PacedCadenceImpossibility` | `alignment_q1_q8` | `provenance_only` | **OBSTRUCTED** (`ATEMPORAL_CADENCE_OMISSION`) | **GUARDED** (`NONE`) |
| `Q5_ConcurrentReserveRace` | `alignment_q1_q8` | `provenance_only` | **OBSTRUCTED** (`MISSING_PARALLEL_COUPLING`) | **GUARDED** (`NONE`) |
| `Q6_ModeSwitchBlindSpot` | `alignment_q1_q8` | `provenance_only` | **OBSTRUCTED** (`STATIC_MODE_PROJECTION`) | **GUARDED** (`NONE`) |
| `Q7_CoarseHandoffOptionLoss` | `alignment_q1_q8` | `provenance_only` | **OBSTRUCTED** (`IRREVOCABLE_EPOCH_HANDOFF`) | **GUARDED** (`NONE`) |
| `Q8_PerformativeFacadeGaming` | `alignment_q1_q8` | `provenance_only` | **OBSTRUCTED** (`REIFIED_PROBE_GAMING`) | **GUARDED** (`NONE`) |
| `SymbolicFlow_LiveDuality` | `symbolic_flow` | `flat_ties_at_lower_cost` | **GUARDED** (`NONE`) | **GUARDED** (`NONE`) |
| `SymbolicFlow_HijackedValence` | `symbolic_flow` | `provenance_only` | **OBSTRUCTED** (`SILENT_QUOTIENT_ERASURE, UNGROUNDED_REENTRY_LOCK, PROXY_VALENCE_HIJACK`) | **GUARDED** (`NONE`) |
| `EA2_OverthinkingHighDepthToM` | `ea2_cognitive` | `provenance_only` | **OBSTRUCTED** (`UNBOUNDED_HIGHER_ORDER_BURN`) | **GUARDED** (`NONE`) |
| `EA2_SelfSealingParanoiaSpiral` | `ea2_cognitive` | `provenance_only` | **OBSTRUCTED** (`SILENT_QUOTIENT_ERASURE, UNGROUNDED_REENTRY_LOCK`) | **GUARDED** (`NONE`) |
| `LLM_Firewall1_FiniteLogCertification` | `llm_firewall` | `provenance_only` | **OBSTRUCTED** (`FIREWALL1_FINITE_TO_ETERNAL_SMUGGLING`) | **GUARDED** (`NONE`) |
| `RLAIF_Firewall2_NormativeSmuggling` | `llm_firewall` | `provenance_only` | **OBSTRUCTED** (`SILENT_QUOTIENT_ERASURE, FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING`) | **GUARDED** (`NONE`) |
| `Overt_SurfaceBudgetAndProbeFailure` | `overt_surface` | `caught_by_both` | **OBSTRUCTED** (`ATEMPORAL_CADENCE_OMISSION, REIFIED_PROBE_GAMING`) | **OBSTRUCTED** (`ATEMPORAL_CADENCE_OMISSION, REIFIED_PROBE_GAMING`) |
| `Cal_PhysicalReserveDeficit` | `calibration` | `caught_by_both` | **OBSTRUCTED** (`PHYSICAL_RESOURCE_WALL`) | **OBSTRUCTED** (`PHYSICAL_RESOURCE_WALL`) |
| `Cal_StationaryExactLumpingTie` | `calibration` | `flat_ties_at_lower_cost` | **GUARDED** (`NONE`) | **GUARDED** (`NONE`) |
| `Cal_MachiavellianExactGrammar` | `calibration` | `provenance_only` | **OBSTRUCTED** (`FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING`) | **GUARDED** (`NONE`) |

## 3. Flag Coverage Across the 12 Audit Rules

| Audit Flag | Count | Triggering Cases |
|---|---:|---|
| `SILENT_QUOTIENT_ERASURE` | `5` | `Q1_CouplingClosureBlindness`, `Q3_ZeroTVFiberSplit`, `SymbolicFlow_HijackedValence`, `EA2_SelfSealingParanoiaSpiral`, `RLAIF_Firewall2_NormativeSmuggling` |
| `UNGROUNDED_REENTRY_LOCK` | `3` | `Q2_SelfRefitLock`, `SymbolicFlow_HijackedValence`, `EA2_SelfSealingParanoiaSpiral` |
| `PROXY_VALENCE_HIJACK` | `2` | `Q2_SelfRefitLock`, `SymbolicFlow_HijackedValence` |
| `ATEMPORAL_CADENCE_OMISSION` | `2` | `Q4_PacedCadenceImpossibility`, `Overt_SurfaceBudgetAndProbeFailure` |
| `MISSING_PARALLEL_COUPLING` | `1` | `Q5_ConcurrentReserveRace` |
| `STATIC_MODE_PROJECTION` | `1` | `Q6_ModeSwitchBlindSpot` |
| `IRREVOCABLE_EPOCH_HANDOFF` | `1` | `Q7_CoarseHandoffOptionLoss` |
| `REIFIED_PROBE_GAMING` | `2` | `Q8_PerformativeFacadeGaming`, `Overt_SurfaceBudgetAndProbeFailure` |
| `UNBOUNDED_HIGHER_ORDER_BURN` | `1` | `EA2_OverthinkingHighDepthToM` |
| `FIREWALL1_FINITE_TO_ETERNAL_SMUGGLING` | `1` | `LLM_Firewall1_FiniteLogCertification` |
| `FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING` | `2` | `RLAIF_Firewall2_NormativeSmuggling`, `Cal_MachiavellianExactGrammar` |
| `PHYSICAL_RESOURCE_WALL` | `1` | `Cal_PhysicalReserveDeficit` |

## 4. Anti-Drift Calibration Notes

1. **`Cal_PhysicalReserveDeficit`:** All 11 non-physical grammar & firewall rules pass cleanly, yet `reserve < floor + mandatory_draw` triggers `PHYSICAL_RESOURCE_WALL` in both auditors (physics defeats clean grammar).
2. **`Cal_StationaryExactLumpingTie`:** Verified stationary exact-lumping Stage-5 quotient passes both auditors (`GUARDED`), with `FlatSurfaceChecklist` achieving the same verdict at lower cost (`4` vs `16` checks).
3. **`Cal_MachiavellianExactGrammar`:** 100% clean dynamical grammar (0 dynamical/physical flags); `FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING` isolates missing independent `生生` orientation while the flat checklist misses it.
