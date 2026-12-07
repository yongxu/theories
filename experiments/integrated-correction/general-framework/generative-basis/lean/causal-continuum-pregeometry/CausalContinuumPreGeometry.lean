import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.Viability
import Becoming.Significance
import CausalContinuumPreGeometry.KleitmanRothschildSuppression
import CausalContinuumPreGeometry.DiscreteLorentzianLengthSpace
import CausalContinuumPreGeometry.CoarseGrainingStability

/-!
# Causal-Continuum Pregeometry (`CausalContinuumPreGeometry`, `CFP11a`)

AI-written (`CFP11a` Fast Lane, `Init`-only, `0`-axiom `[]`, zero Mathlib).

Root synthesis module joining three zero-axiom `Init`-only `L1` submodules:
- `CausalContinuumPreGeometry.KleitmanRothschildSuppression` (Stage 1):
  Constructs the 3-layer Kleitman–Rothschild poset `krPoset m` of size `4 * m` (`m` bottom,
  `2 * m` middle, `m` top), proves no 4-element causal chain exists (`krPoset_height_le_three`),
  proves quadratic link density `linkCount (krPoset m) = 4 * m * m` (`krPoset_link_count_quadratic`)
  exceeding every linear cut budget `c * (4 * m)` once `m > c` (`krPoset_violates_area_law_cut_budget`),
  constructs the 2D Minkowski diamond grid `diamondGrid2D m` with `linkCount ≤ 2 * size`
  (`diamondGrid2D_link_count_le`), proves matched-size action separation (`kr_vs_manifold_action_gap`),
  and proves exclusion of `krPoset m` (`m > c`) from `Becoming.Viability.Kernel` under `AreaLawGuard c`
  (`kr_excluded_from_area_law_viability_kernel`).
- `CausalContinuumPreGeometry.DiscreteLorentzianLengthSpace` (Stage 2a):
  Formalizes `DiscreteLorentzianSpace` (`tau x x = 0`, `prec x y → 0 < tau x y`, reverse triangle
  inequality `tau x y + tau y z ≤ tau x z`), constructs `causalPosetToLorentzian C` from any
  `CausalPoset` via longest-chain proper time `longestChainTau`, defines strictly monotone
  `TimeFunc` and Bellman–Ford discrete Sormani–Vega `nullDist` over piecewise-causal zigzag
  paths, and proves the constructive `0`-axiom metric laws `nullDist_self`, `nullDist_symm`,
  `nullDist_triangle`, and `nullDist_causal_eq_time_diff`.
- `CausalContinuumPreGeometry.CoarseGrainingStability` (Stage 2b):
  Defines `CausalRGMorphism` (`forward_sound`, `backward_lift`, `tau_sub`), proves reverse-triangle
  preservation (`causal_rg_preserves_reverse_triangle`, `causal_rg_induced_reverse_triangle`) and
  viability kernel / `Modal.Gfp` preservation (`causal_rg_preserves_gfp_viability`), establishes the
  coarse-graining KR height & area-law obstruction via `Becoming.Kernel.Modal.agree_refutes_closed_cert`
  (`coarse_graining_kr_height_obstruction`), and proves two-sided discrete Alexandrov non-collapsing
  volume sandwiches under local doubling bounds (`alexandrov_doubling_volume_sandwich`,
  `rg_alexandrov_volume_sandwich`).

## Scope & Limitations (Rule 2 Admission Card)

- **Proved inside this package:** Constructive `0`-axiom combinatorial, order-theoretic,
  discrete Lorentzian metric, and modal-closure theorems over finite `Init`-only `CausalPoset`s,
  `DiscreteLorentzianSpace`s, `CausalMesh`es, and `CausalRGMorphism`s, reusing
  `Becoming.Kernel.Modal`, `Becoming.Kernel.FiniteCounting`, `Becoming.FinitePrefixFirewall`,
  `Becoming.Viability`, `Becoming.Significance`, and `CFP9DiscreteGaugeGravity.DynamicCausalSets`.
- **Not proved & failure walls (Rule 2):** Checking these Lean theorems never proves continuum
  4D Lorentzian manifold emergence, Gromov–Hausdorff or Sormani–Vega continuum convergence in `ℝ`,
  or empirical correspondence to physical quantum gravity (Rule 2); finite causal-growth or
  size-only prefixes never certify eternal curvature or manifold viability (`验 ⊭`,
  `FinitePrefixFirewall.agree_refutes_exact_classifier`); and discrete pregeometry dynamics never
  entails normative orientation or continuation significance (`独 ⊭`, `ParamIndep`).
-/

namespace CausalContinuumPreGeometry

open Becoming
open Generative
open Becoming.Kernel.Modal
open CFP9DiscreteGaugeGravity

/-- **Unified Causal-Continuum Pregeometry Law (`CausalContinuumPreGeometryLaw`):**
Structured record joining Stage 1 KR suppression + `diamondGrid2D` action gap + viability
exclusion, Stage 2a longest-chain `DiscreteLorentzianSpace` + Sormani–Vega `nullDist` metric
laws, and Stage 2b `CausalRGMorphism` reverse-triangle preservation + `Gfp` viability
preservation + discrete Alexandrov volume sandwich. -/
structure CausalContinuumPreGeometryLaw : Prop where
  kr_height_three :
    ∀ m a b c d : Nat, ¬ ((krPoset m).prec a b ∧ (krPoset m).prec b c ∧ (krPoset m).prec c d)
  kr_quadratic_and_gap :
    ∀ n : Nat, 2 ≤ n →
      (krPoset (n * n)).size = (diamondGrid2D (2 * n)).size ∧
      linkCount (diamondGrid2D (2 * n)) ≤ 2 * (diamondGrid2D (2 * n)).size ∧
      2 * (krPoset (n * n)).size < linkCount (krPoset (n * n))
  kr_viability_excluded :
    ∀ (P : Process CausalPoset Unit) (c m : Nat), c < m →
      ¬ AreaLawGuard c (krPoset m) ∧
      ¬ Becoming.Viability.Kernel P (AreaLawGuard c) (krPoset m) ∧
      ¬ Gfp (guardBoxOp (procStepRel P) (AreaLawGuard c)) (krPoset m)
  poset_null_metric_laws :
    ∀ (C : CausalPoset) (t : TimeFunc (causalPosetToLorentzian C)) (x y z : PosetEvent C),
      nullDist (causalPosetToLorentzian C) (causalPosetMesh C) t x x = 0 ∧
      nullDist (causalPosetToLorentzian C) (causalPosetMesh C) t x y =
        nullDist (causalPosetToLorentzian C) (causalPosetMesh C) t y x ∧
      nullDist (causalPosetToLorentzian C) (causalPosetMesh C) t x z ≤
        nullDist (causalPosetToLorentzian C) (causalPosetMesh C) t x y +
        nullDist (causalPosetToLorentzian C) (causalPosetMesh C) t y z
  poset_null_causal_time :
    ∀ (C : CausalPoset) (t : TimeFunc (causalPosetToLorentzian C)) (x y : PosetEvent C),
      C.prec x.val y.val →
        nullDist (causalPosetToLorentzian C) (causalPosetMesh C) t x y = t.val y - t.val x
  rg_preserves_rev_tri :
    ∀ {F C : DiscreteLorentzianSpace} (M : CausalRGMorphism F C)
      (x y z : F.X), F.prec x y → F.prec y z →
      C.tau (M.pi x) (M.pi y) + C.tau (M.pi y) (M.pi z) ≤ C.tau (M.pi x) (M.pi z)
  rg_preserves_gfp :
    ∀ {F C : DiscreteLorentzianSpace} {AF AC : Type}
      (M : CausalRGMorphism F C) (PF : Process F.X AF) (PC : Process C.X AC)
      (guardF : F.X → Prop) (guardC : C.X → Prop),
      ForwardSim M PF PC → (∀ x, guardC (M.pi x) → guardF x) →
      ∀ x, Gfp (guardBoxOp (procStepRel PC) guardC) (M.pi x) →
        Becoming.Viability.Kernel PF guardF x
  alexandrov_sandwich :
    ∀ (vol : Nat → Nat) (delta D k : Nat),
      (∀ r, vol r + delta ≤ vol (r + 1)) →
      (∀ r, vol (r + 1) ≤ D * vol r) →
      vol 0 + k * delta ≤ vol k ∧ vol k ≤ D ^ k * vol 0

/-- **Root Constructive Synthesis (`causalContinuumPreGeometryLaw_holds`, `0` axioms):**
Establishes every component of `CausalContinuumPreGeometryLaw` constructively with `0` axioms. -/
theorem causalContinuumPreGeometryLaw_holds : CausalContinuumPreGeometryLaw where
  kr_height_three := krPoset_height_le_three
  kr_quadratic_and_gap := kr_vs_manifold_action_gap
  kr_viability_excluded := fun P c m hm => kr_excluded_from_area_law_viability_kernel P c m hm
  poset_null_metric_laws := fun C t x y z =>
    ⟨nullDist_self (causalPosetToLorentzian C) (causalPosetMesh C) t x,
     nullDist_symm (causalPosetToLorentzian C) (causalPosetMesh C) t x y,
     nullDist_triangle (causalPosetToLorentzian C) (causalPosetMesh C) t x y z⟩
  poset_null_causal_time := fun C t _ _ hPrec =>
    nullDist_causal_eq_time_diff (causalPosetToLorentzian C) (causalPosetMesh C) t hPrec
  rg_preserves_rev_tri := fun M x y z hxy hyz =>
    ((causal_rg_preserves_reverse_triangle M).1 x y z hxy hyz).2
  rg_preserves_gfp := fun M PF PC guardF guardC hFwd hG x hGfp =>
    ((causal_rg_preserves_gfp_viability M PF PC guardF guardC).1 hFwd hG x hGfp).2
  alexandrov_sandwich := fun vol delta D k hNC hDb =>
    alexandrov_doubling_volume_sandwich vol delta D hNC hDb k

/-- **Boundary 1 — Finite Prefix Non-Certification (`cfp11a_finite_prefix_never_certifies_eternal`):**
Across Rideout–Sorkin sequential-growth prefixes `growthPrefix T` and any coarse indistinguishability
relation `Agree` merging a viable pregeometry `u₁` with a collapsing/KR continuation `u₂`,
sound finite-prefix monitors pass collapsing trajectories
(`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`) and no `Agree`-closed
certificate is both complete and sound (`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`). -/
theorem cfp11a_finite_prefix_never_certifies_eternal
    (T : Nat) (refutes : List CausalPoset → Bool)
    (hSound : ∀ tr, EternalCurvatureViable tr → refutes (growthPrefix T tr) = false)
    (cert : GrowthTrajectory → Prop)
    (hClosed : Closed (fun a b => growthPrefix T a = growthPrefix T b) cert)
    {U : Type} {Agree : U → U → Prop} {TailProp : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : TailProp u₁) (hNo : ¬ TailProp u₂)
    (uCert : U → Prop) (huClosed : Closed Agree uCert) :
    refutes (growthPrefix T (spikeTrajectory T)) = false ∧
    ¬ ((∀ tr, EternalCurvatureViable tr → cert tr) ∧
       (∀ tr, cert tr → EternalCurvatureViable tr)) ∧
    ¬ ((∀ u, TailProp u → uCert u) ∧ (∀ u, uCert u → TailProp u)) :=
  let hGrowth := causal_growth_prefix_never_certifies_eternal T refutes hSound cert hClosed
  let hGen := FinitePrefixFirewall.agree_refutes_exact_classifier hAgree hYes hNo uCert huClosed
  ⟨hGrowth.1, hGrowth.2, hGen.2.2⟩

/-- **Boundary 2 — Dynamics-Normative Separation (`cfp11a_dynamics_not_entails_normative`):**
Any pregeometry, area-law, or causal-RG dynamical law `law : D → V → Prop` that is independent of
a normative orientation parameter (`Becoming.Kernel.Modal.ParamIndep law`) cannot entail any
normative target `Target : V → Prop` violated at a rival parameter `v₀`
(`独 ⊭`, `ParamIndep.admits_rival` / `ParamIndep.cannot_entail`). -/
theorem cfp11a_dynamics_not_entails_normative
    {D V : Type} {law : D → V → Prop}
    (hInd : ParamIndep law) {Target : V → Prop}
    {d : D} {v : V} (hHolds : law d v) {v₀ : V} (hFails : ¬ Target v₀) :
    (law d v₀ ∧ ¬ Target v₀) ∧
    ¬ (∀ d' v', law d' v' → Target v') :=
  ⟨hInd.admits_rival hHolds hFails, hInd.cannot_entail hHolds hFails⟩

/-- **Boundary 2 Corollary — Pregeometry Dynamics Leaves Continuation Significance Open (`cfp11a_pregeometry_leaves_significance_open`):**
Any purely dynamical pregeometry law `law` reading only the dynamical state `D`
(`Becoming.Significance.ReadsOnlyDynamics` / `ParamIndep`) admits every bounded rival significance
and never entails `Becoming.Significance.Unrestricted`. -/
theorem cfp11a_pregeometry_leaves_significance_open
    {Pos F D : Type} (p₀ : Pos) (f₀ : F)
    {law : D → (Pos → Nat → F → Prop) → Prop}
    (hInd : ParamIndep law) {d : D} {sig : Pos → Nat → F → Prop}
    (hHolds : law d sig) :
    (law d (boundedInTime 0) ∧ ¬ Unrestricted (boundedInTime (Pos := Pos) (F := F) 0)) ∧
    ¬ (∀ d' sig', law d' sig' → Unrestricted sig') :=
  let hRival : ¬ Unrestricted (boundedInTime (Pos := Pos) (F := F) 0) :=
    (bounded_in_time_rival (Pos := Pos) (F := F) 0).2 p₀ f₀
  cfp11a_dynamics_not_entails_normative hInd hHolds hRival

end CausalContinuumPreGeometry
