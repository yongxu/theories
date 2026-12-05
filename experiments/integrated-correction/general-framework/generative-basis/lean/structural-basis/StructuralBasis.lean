import StructuralBasis.MinimalGenerators
import StructuralBasis.ErlangenInvariance
import StructuralBasis.FiberPolysemy
import StructuralBasis.ThreeTierBoundary

/-!
# `StructuralBasis` — Root Import Module (`Init`-only, `0`-axiom `[]`)

Imports the four `0`-axiom `Init`-only P2-1 formalization modules for the Non-Domain Structural Basis:
1. `StructuralBasis.MinimalGenerators` (`11` minimal generators, Padoa independence via `ParamIndep`,
   `stratified_meta_diagonal_wall` via `Becoming.Kernel.Diagonal`, A-grade classical reduction `Iff`s);
2. `StructuralBasis.ErlangenInvariance` (`G0`–`G5` invariance, strict layer separation countermodels,
   3-carrier polymorphic instantiation `∀ {α : Type u}`);
3. `StructuralBasis.FiberPolysemy` (`slotDisjoint_iff_lossless_polysemy` via `exactSummary_iff_fibers`,
   `same_slot_clique_causes_fw2_leak` for `当`, and clean split resolution);
4. `StructuralBasis.ThreeTierBoundary` (`TierA`/`TierB`/`TierC`, `no_upward_leakage_acyclic`,
   `domain_hijack_breaks_polymorphism`, Firewall 1 `NEVER_CERTIFIED_BY_FINITE_LOGS`,
   Firewall 2 `ParamIndep` for `勿 应 宜 欲 敢`).
-/
