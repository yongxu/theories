import CorpusCoevolution.Threshold
import CorpusCoevolution.RenewalAndCollapse
import CorpusCoevolution.Boundaries
import CorpusCoevolution.KernelBridge

/-!
# CorpusCoevolution — Root Barrel (`WM4`, `0` axioms)

AI-written (Row `WM4`, 7 December 2026). Import-only root module exposing the zero-axiom
(`import Init`-only, `[]` axiom profile) formalization of multi-generation `Corpus ↔ Model`
co-evolution across three constructive modules:

- `CorpusCoevolution.Threshold`: integer-rational non-stationary bandwidth criterion
  `R * (delta + eps) ≥ D * (eps + vW)` (`tracking_cone_preserved`,
  `subcritical_drift_breaches_cone`), static archive stagnation under world drift
  (`static_archive_stagnates_under_drift`), and the super-viability drift wall
  (`passive_mixing_unsolvable_wall`).
- `CorpusCoevolution.RenewalAndCollapse`: pure synthetic support monotonicity and irreversible
  multi-generation `FiberSplit` persistence (`pure_synthetic_support_monotone`,
  `multi_gen_fiber_split_persists`), untagged pool provenance aliasing vs grounded residual
  concept birth (`untagged_pool_provenance_split`, `grounded_residual_births_concept`), the
  unverified surprise amplification trap (`unverified_surprise_amplifies_noise_wall`), and the
  Babel over-coinage ceiling (`babel_overcoinage_breaches_reserve`).
- `CorpusCoevolution.Boundaries`: `OPEN_LOCUS` stratum and provenance isolation invariants
  (`unverified_candidate_stays_isolated`, `norm_offer_never_gains_anchor`,
  `receipt_verified_promotion_preserves_consistency`), finite-horizon prefix non-certification
  (`finite_gen_prefix_undecided`), and evaluative parameter independence
  (`coevolution_dynamics_eval_indep`).
- `CorpusCoevolution.KernelBridge`: direct `0`-axiom proof-term bridges to `Becoming.Kernel.Modal`
  (`coev_tower_split_refutes_kernel_exact`, `coev_untagged_pool_kernel_closure_fold`,
  `coev_kernel_eval_indep_fold`), `WorldModelLanguage.LanguageToLearning`
  (`coev_wml_residual_rescue_fold`), `Becoming.Kernel.DissipativeOpen` (`coevDriftComponent`,
  `coev_drift_sublevel_closed`, `coev_drift_trace_le`), and `Becoming.Kernel.FiniteCounting`
  (`coev_babel_overcoinage_overflows_stock`).

Not proved and outside this package (Rule 2 limitations): continuous measure-space convergence
rates, non-convex neural network multi-generation fine-tuning dynamics, oracle-free semantic
verification of arbitrary text, real multi-decade natural-language drift corpora, certification of
eternal multi-generation survival from finite logs, and derivation of normative commitments from
dynamical laws.
-/
