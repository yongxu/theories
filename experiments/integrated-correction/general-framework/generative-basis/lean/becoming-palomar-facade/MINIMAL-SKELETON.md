# Minimal `.olean` Core Dependency Skeleton (`BecomingPalomarFacade`)

Generated directly by [`extract_olean_skeleton.py`](extract_olean_skeleton.py) via Lean 4.30.0-rc2 `lean --stdin` meta-inspection of compiled `.olean` `Environment`, `ConstantInfo`, and `Expr` AST references (zero regex scraping).

## 1. Ratio vs Full `Becoming` Core (`becoming-verification.json`)

| Metric | Minimal Skeleton (`BecomingPalomarFacade`) | Full `Becoming` Core | Ratio | Share |
|---|---:|---:|---:|---:|
| Core Modules (excl. facade) | 6 | 619 | `6/619` | 0.97% |
| Kernel Modules (excl. facade) | 6 | 9 | `6/9` | 66.67% |
| Core `.olean` Constants (excl. facade) | 128 | 40776 | `128/40776` | 0.31% |
| Matched Core Declarations (in `becoming-verification.json`) | 67 | 40776 | `67/40776` | 0.16% |
| Total Closure Constants (incl. `Init` + facade) | 250 | — | — | — |

- **Minimal Core Modules (6):** `Becoming.FinitePrefixFirewall`, `Becoming.Kernel.Diagonal`, `Becoming.Kernel.DissipativeOpen`, `Becoming.Kernel.Enriched`, `Becoming.Kernel.Modal`, `GenerativeCore`
- **Imported Project Modules Unused in `.olean` Constant Closure (2):** `Becoming.CoreHelpers`, `Becoming.Prelude`
- **Baseline Receipt:** `becoming/becoming-verification.json` (`utc=20261208T000344.430853Z`, `core_closure=619`, `spine_modules=616`)

## 2. `Challenge.lean.template` vs `BecomingPalomarFacade.lean` Audit

- **Theorems Checked:** 14/14
- **Exact `Meta.isDefEq` Match:** 14/14
- **Proof `Meta.check` + `isDefEq` Match:** 14/14
- **Zero Axioms (`#print axioms` / `collectAxioms` = `[]`):** 14/14
- **`sorryAx` Anywhere in Transitive Closure:** False

## 3. Dominator-Tree Per-Theorem Breakdown (14 `BecomingPalomar.*` Theorems)

| Theorem | All Closure | Project Closure | Core Closure | Dominated (Owned) | Axioms | `isDefEq` | Core Modules |
|---|---:|---:|---:|---:|---|---|---|
| `p1_fiberSplit_refutes_closed_cert` | 31 | 10 | 9 | 2 | `[]` | pass | `Becoming.Kernel.Modal` |
| `p1_fiberSplit_map_coarsen` | 16 | 4 | 3 | 2 | `[]` | pass | `Becoming.Kernel.Modal` |
| `p1_exactSummary_iff_fibers` | 31 | 10 | 9 | 8 | `[]` | pass | `Becoming.Kernel.Modal` |
| `p2_gfp_step_viability` | 91 | 25 | 24 | 0 | `[]` | pass | `Becoming.Kernel.Modal`, `GenerativeCore` |
| `p2_cyclic_scale_pair_dissipative_invariant` | 130 | 58 | 57 | 25 | `[]` | pass | `Becoming.Kernel.DissipativeOpen`, `Becoming.Kernel.Modal`, `GenerativeCore` |
| `p2_absorbing_radius_transfer` | 121 | 53 | 52 | 20 | `[]` | pass | `Becoming.Kernel.DissipativeOpen`, `Becoming.Kernel.Enriched`, `Becoming.Kernel.Modal`, `GenerativeCore` |
| `p3_total_refutes_crossed_relations` | 10 | 3 | 2 | 0 | `[]` | pass | `Becoming.Kernel.Enriched` |
| `p3_monotone_scalar_collapse` | 29 | 12 | 11 | 9 | `[]` | pass | `Becoming.Kernel.Enriched` |
| `p4_gap_unsaid` | 12 | 6 | 5 | 0 | `[]` | pass | `Becoming.Kernel.Diagonal` |
| `p4_unfolds_never_returns` | 48 | 14 | 13 | 8 | `[]` | pass | `Becoming.Kernel.Diagonal` |
| `bp_finite_prefix_sound_monitor_passes_bad` | 16 | 5 | 4 | 2 | `[]` | pass | `Becoming.FinitePrefixFirewall`, `Becoming.Kernel.Modal` |
| `bp_finite_prefix_agree_refutes_exact_classifier` | 22 | 8 | 7 | 1 | `[]` | pass | `Becoming.FinitePrefixFirewall`, `Becoming.Kernel.Modal` |
| `bp_param_indep_cannot_entail` | 41 | 10 | 9 | 2 | `[]` | pass | `Becoming.Kernel.Modal` |
| `bp_param_indep_cannot_entail_dep` | 41 | 10 | 9 | 2 | `[]` | pass | `Becoming.Kernel.Modal` |

## 4. Shared Dominator-Tree Spine (`idom = __ROOT__`)

Constants reachable from multiple headline theorems (shared core spine, 47 constants):

| Constant | Kind | Module | Reached By (# Theorems) |
|---|---|---|---:|
| `Becoming.Kernel.Diagonal.Moves` | `defn` | `Becoming.Kernel.Diagonal` | 2 |
| `Becoming.Kernel.Diagonal.Says` | `defn` | `Becoming.Kernel.Diagonal` | 2 |
| `Becoming.Kernel.Diagonal.gap` | `defn` | `Becoming.Kernel.Diagonal` | 2 |
| `Becoming.Kernel.Diagonal.gap_unsaid` | `thm` | `Becoming.Kernel.Diagonal` | 2 |
| `Becoming.Kernel.Diagonal.gap_unsaid.match_1_1` | `defn` | `Becoming.Kernel.Diagonal` | 2 |
| `Becoming.Kernel.DissipativeOpen.OrderedScale` | `induct` | `Becoming.Kernel.DissipativeOpen` | 2 |
| `Becoming.Kernel.DissipativeOpen.OrderedScale.le` | `defn` | `Becoming.Kernel.DissipativeOpen` | 2 |
| `Becoming.Kernel.DissipativeOpen.OrderedScale.le_refl` | `thm` | `Becoming.Kernel.DissipativeOpen` | 2 |
| `Becoming.Kernel.DissipativeOpen.OrderedScale.mk` | `ctor` | `Becoming.Kernel.DissipativeOpen` | 2 |
| `Becoming.Kernel.Enriched.total_refutes_crossed_relations` | `thm` | `Becoming.Kernel.Enriched` | 2 |
| `Becoming.Kernel.Enriched.total_refutes_crossed_relations.match_1_1` | `defn` | `Becoming.Kernel.Enriched` | 2 |
| `Becoming.Kernel.Modal.Box` | `defn` | `Becoming.Kernel.Modal` | 8 |
| `Becoming.Kernel.Modal.Closed` | `defn` | `Becoming.Kernel.Modal` | 7 |
| `Becoming.Kernel.Modal.Closed.not_entails` | `thm` | `Becoming.Kernel.Modal` | 4 |
| `Becoming.Kernel.Modal.FiberSplit` | `defn` | `Becoming.Kernel.Modal` | 2 |
| `Becoming.Kernel.Modal.Gfp` | `defn` | `Becoming.Kernel.Modal` | 3 |
| `Becoming.Kernel.Modal.ParamIndep` | `defn` | `Becoming.Kernel.Modal` | 2 |
| `Becoming.Kernel.Modal.PostFixed` | `defn` | `Becoming.Kernel.Modal` | 3 |
| `Becoming.Kernel.Modal.agree_refutes_closed_cert` | `thm` | `Becoming.Kernel.Modal` | 2 |
| `Becoming.Kernel.Modal.agree_refutes_closed_cert.match_1_1` | `defn` | `Becoming.Kernel.Modal` | 2 |
| `Becoming.Kernel.Modal.gfp_greatest` | `thm` | `Becoming.Kernel.Modal` | 2 |
| `Becoming.Kernel.Modal.gfp_step_viability` | `thm` | `Becoming.Kernel.Modal` | 3 |
| `Becoming.Kernel.Modal.gfp_step_viability.match_1_1` | `defn` | `Becoming.Kernel.Modal` | 3 |
| `Becoming.Kernel.Modal.gfp_step_viability.match_1_3` | `defn` | `Becoming.Kernel.Modal` | 3 |
| `Becoming.Kernel.Modal.gfp_step_viability.match_1_5` | `defn` | `Becoming.Kernel.Modal` | 3 |
| `Becoming.Kernel.Modal.guardBoxOp` | `defn` | `Becoming.Kernel.Modal` | 3 |
| `Becoming.Kernel.Modal.paramIndep_iff_closed` | `thm` | `Becoming.Kernel.Modal` | 2 |
| `Becoming.Kernel.Modal.paramIndep_iff_closed.match_1_1` | `defn` | `Becoming.Kernel.Modal` | 2 |
| `Becoming.Kernel.Modal.postFixed_guardBoxOp_iff` | `thm` | `Becoming.Kernel.Modal` | 2 |
| `Becoming.Kernel.Modal.postFixed_guardBoxOp_iff.match_1_1` | `defn` | `Becoming.Kernel.Modal` | 2 |
| `Becoming.Kernel.Modal.postFixed_trace_preserved` | `thm` | `Becoming.Kernel.Modal` | 3 |
| `Becoming.Kernel.Modal.postFixed_trace_preserved.match_1_7` | `defn` | `Becoming.Kernel.Modal` | 3 |
| `Becoming.Kernel.Modal.procStepRel` | `defn` | `Becoming.Kernel.Modal` | 3 |
| `Becoming.Kernel.Modal.respecting_reads_alike` | `thm` | `Becoming.Kernel.Modal` | 5 |
| `Generative.Process` | `induct` | `GenerativeCore` | 3 |
| `Generative.Process.mk` | `ctor` | `GenerativeCore` | 3 |
| `Generative.Process.step` | `defn` | `GenerativeCore` | 3 |
| `Generative.Trace` | `induct` | `GenerativeCore` | 3 |
| `Generative.Trace.below` | `induct` | `GenerativeCore` | 3 |
| `Generative.Trace.below.casesOn` | `defn` | `GenerativeCore` | 3 |
| `Generative.Trace.below.cons` | `ctor` | `GenerativeCore` | 3 |
| `Generative.Trace.below.nil` | `ctor` | `GenerativeCore` | 3 |
| `Generative.Trace.below.rec` | `rec` | `GenerativeCore` | 3 |
| `Generative.Trace.brecOn` | `thm` | `GenerativeCore` | 3 |
| `Generative.Trace.cons` | `ctor` | `GenerativeCore` | 3 |
| `Generative.Trace.nil` | `ctor` | `GenerativeCore` | 3 |
| `Generative.Trace.rec` | `rec` | `GenerativeCore` | 3 |

## 5. Epistemic Boundaries (`验 ⊭` & `独 ⊭`)

- **验 ⊭ (`NEVER_CERTIFIED_BY_FINITE_LOGS`):** A green .olean closure audit and empty #print axioms establish formal type-checking and Challenge-to-Solution definitional equality under Init alone; finite verification logs never certify empirical premise satisfaction on real systems.
- **独 ⊭ (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`):** Purely structural/dynamical theorems in the minimal kernel skeleton do not entail normative choices or goals without an explicit normative stance (ParamIndep.cannot_entail).
