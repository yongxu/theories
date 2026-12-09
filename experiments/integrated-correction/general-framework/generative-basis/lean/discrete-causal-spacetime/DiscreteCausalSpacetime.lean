import DiscreteCausalSpacetime.CausalOrderAndProperTime
import DiscreteCausalSpacetime.ContinuumPreGeometry
import DiscreteCausalSpacetime.BusemannSplittingAndRadar
import DiscreteCausalSpacetime.CausalSetSuppressionAndFiberSplit
import DiscreteCausalSpacetime.NonAbelianEdgeAndPhaseCancellation
import Becoming.Significance

/-!
# Unified Discrete Causal Spacetime (`DiscreteCausalSpacetime`, `PGS1a`)

AI-written (`PGS1a` Unified Discrete Causal-Spacetime Core, `0`-axiom `[]`, `Init`-only, zero Mathlib).

Root synthesis module unifying three zero-axiom `Init`-only `L1` submodules absorbing `CFP10A`
(`CausalMetricEquivalence`), `CFP11A` (`CausalContinuumPreGeometry`), and `CFP13A`
(`DiscreteLorentzianSplitting`):
- `DiscreteCausalSpacetime.CausalOrderAndProperTime` (`CFP10A`): finite causal chains, computable
  discrete Lorentzian proper time (`properTime`), reverse triangle inequality
  (`properTime_reverse_triangle`), Malament order-alone blindness vs. order + Alexandrov volume
  separation (`order_alone_misses_conformal_volume`, `order_plus_volume_separates_conformal_fibers`),
  carrier-blindness WEP (`weak_equivalence_principle_from_carrier_blindness`,
  `species_coupled_force_breaks_wep`), single-worldline flatness vs. paired-geodesic tidal
  deviation (`local_flatness_vs_global_tidal_deviation`), spacelike no-signaling
  (`spacelike_no_causal_path`, `spacelike_cannot_influence`), Myrheim–Meyer 1D/2D/3D causal
  dimension separation (`dimension_split_1d_2d_3d`), and `Viability.Kernel` / `OpenFuture`
  persistence (`geodesic_persists_in_viability_kernel`, `seqGrowth_open_future_unbounded`).
- `DiscreteCausalSpacetime.ContinuumPreGeometry` (`CFP11A`): 3-layer Kleitman–Rothschild poset
  `krPoset` height-3 bottleneck and quadratic link breach (`krPoset_height_le_three`,
  `krPoset_link_count_quadratic`, `kr_vs_manifold_action_gap`,
  `kr_excluded_from_area_law_viability_kernel`), `DiscreteLorentzianSpace` lifted directly from
  `CausalPoset` via `properTime`, computable Bellman–Ford Sormani–Vega `nullDist` metric axioms
  (`nullDist_self`, `nullDist_symm`, `nullDist_triangle`, `nullDist_causal_eq_time_diff`),
  `CausalRGMorphism` reverse-triangle & `Gfp` preservation (`causal_rg_preserves_reverse_triangle`,
  `causal_rg_preserves_gfp_viability`), size-only KR obstruction
  (`coarse_graining_kr_height_obstruction`), and discrete Alexandrov volume sandwiches
  (`alexandrov_doubling_volume_sandwich`, `rg_alexandrov_volume_sandwich`).
- `DiscreteCausalSpacetime.BusemannSplittingAndRadar` (`CFP13A`): unified `0`-axiom `Int` kernel,
  `SignedCausalSpace` cleanly bridged from both `CausalPoset` and `DiscreteLorentzianSpace`,
  discrete Busemann monotonicity, sandwich, vanishing gap, `1`-steepness, and zero-gap co-ray
  line gluing (`bPlusApprox_antitone`, `bMinusApprox_monotone`, `bMinusApprox_le_bPlusApprox`,
  `busemann_gap_vanishes_on_line`, `busemann_steep_time_function`, `zero_gap_glues_complete_line`),
  computable causal radar spatial metric (`radarDist_self`, `radarDist_triangle`,
  `radarDist_symm_of_time_reversal`), 2D Minkowski isometric splitting
  (`minkowskiGrid2D_splits_isometrically`), curved-cone countermodel
  (`curved_cone_gap_strictly_positive`), and `Viability.Kernel` / `SeqGrowth` persistence
  (`parallel_lines_persist_in_viability_kernel`, `parallel_lines_seqGrowth_gfp`).

## Scope & Limitations (Rule 2 Admission Card)

- **Proved inside this package:** Constructive `0`-axiom discrete causal-order, proper-time,
  Alexandrov conformal-volume, carrier-blind WEP, tidal curvature, no-signaling, Myrheim–Meyer
  dimension, KR height-3 / area-law suppression, Sormani–Vega `nullDist`, `CausalRGMorphism`,
  discrete Busemann splitting, causal radar metric, 2D Minkowski isometric splitting, curved-cone
  obstruction, and `Viability.Kernel` / `OpenFuture` theorems over finite `Init`-only
  `CausalPoset`s (`CFP9DiscreteGaugeGravity.DynamicCausalSets`), `DiscreteLorentzianSpace`s, and
  `SignedCausalSpace`s, reusing `Becoming.Kernel.Modal`, `Becoming.Kernel.FiniteCounting`,
  `Becoming.FinitePrefixFirewall`, `Becoming.Viability`, and `Becoming.Significance`.
- **Not proved & failure walls (Rule 2):** Checking these Lean theorems never establishes
  empirical correspondence to physical Lorentzian spacetime, smooth 4D manifold or Gromov–Hausdorff
  / Sormani–Vega continuum convergence in `ℝ`, Einstein field equations or timelike Ricci curvature
  bounds, elliptic `p`-d'Alembertian PDE rigidity (`CFP13B`), or physical quantum-gravity
  universality tests; finite causal-poset or line-only prefixes never certify eternal flatness,
  global splitting, or continuum manifold emergence (`验 ⊭`, `FinitePrefixFirewall`); and pure
  discrete causal-spacetime laws never entail `Becoming.Unrestricted`, privileged coordinate
  labelings, or normative choice (`独 ⊭`, `Becoming.Kernel.Modal.ParamIndep`).
-/

namespace DiscreteCausalSpacetime

open Becoming
open Generative
open Becoming.Kernel.Modal
open CFP9DiscreteGaugeGravity

/-- **Unified Discrete Causal-Spacetime Law (`DiscreteCausalSpacetimeLaw`):**
Single constructive record unifying discrete causal-order proper time, conformal volume splitting,
carrier-blind WEP, spacelike no-signaling, Myrheim–Meyer dimension separation, KR suppression and
area-law exclusion, Sormani–Vega `nullDist` metric laws, `CausalRGMorphism` stability, discrete
Alexandrov volume sandwiches, Busemann steepness and co-ray gluing, causal radar metric and 2D
Minkowski isometric splitting, curved-cone obstruction, and `Viability.Kernel` / `OpenFuture`
persistence across `CausalPoset`, `DiscreteLorentzianSpace`, and `SignedCausalSpace`. -/
structure DiscreteCausalSpacetimeLaw : Prop where
  reverse_triangle :
    ∀ (C : CausalPoset) (x y z : Nat),
      C.prec x y → C.prec y z → properTime C x y + properTime C y z ≤ properTime C x z
  iso_proper_time :
    ∀ {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂) (x y : Nat),
      x < C₁.size → y < C₁.size → properTime C₁ x y = properTime C₂ (iso.fwd x) (iso.fwd y)
  conformal_volume_split :
    (∀ cert : CausalPoset → Prop, Closed BoundaryOrderAgree cert → Closed OrderAndVolumeAgree cert) ∧
    (¬ OrderAndVolumeAgree thinDiamondWitness wideDiamondWitness)
  wep_carrier_blindness :
    ∀ (C : CausalPoset) (Species : Type) (x y : Nat) (c : CausalChain C x y) (s₁ s₂ : Species),
      IsFreeGeodesic ⟨c, s₁⟩ ↔ IsFreeGeodesic ⟨c, s₂⟩
  spacelike_no_path :
    ∀ (C : CausalPoset) (x y : Nat),
      Spacelike C x y → (CausalChain C x y → False) ∧ (CausalChain C y x → False)
  dimension_1d_2d_3d :
    comparablePairs cube3DPoset * totalPairs grid2DPoset.size <
      comparablePairs grid2DPoset * totalPairs cube3DPoset.size ∧
    comparablePairs grid2DPoset * totalPairs chain1DPoset.size <
      comparablePairs chain1DPoset * totalPairs grid2DPoset.size
  growth_viability_open_future :
    (∀ x y len, Closed (procStepRel seqGrowthProcess) (GeodesicTimeAnchor x y len)) ∧
    (∀ C : CausalPoset, CausalOpenFuture UnboundedGrowthTarget C)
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
  busemann_monotonicity_and_sandwich :
    ∀ {X : Type} (S : SignedCausalSpace X) (γ : Int → X),
      IsCompleteTimelikeLine S γ →
      ∀ (x : X) (r₁ r₂ : Nat),
        S.le (γ (- Int.ofNat r₁)) x →
        S.le x (γ (Int.ofNat r₂)) →
        bMinusApprox S γ x r₁ ≤ bPlusApprox S γ x r₂
  busemann_vanishes_and_steep :
    ∀ {X : Type} (S : SignedCausalSpace X) (γ : Int → X),
      IsCompleteTimelikeLine S γ →
      (∀ (t : Int) (rMinus rPlus : Nat),
        - Int.ofNat rMinus ≤ t → t ≤ Int.ofNat rPlus →
        busemannGap S γ (γ t) rMinus rPlus = 0) ∧
      (∀ (x y : X) (r : Nat), S.le x y → S.le y (γ (Int.ofNat r)) →
        bPlusApprox S γ x r + S.tau x y ≤ bPlusApprox S γ y r)
  zero_gap_co_ray_gluing :
    ∀ {X : Type} (S : SignedCausalSpace X) (γ : Int → X),
      IsCompleteTimelikeLine S γ →
      ∀ (x : X) (cMinus cPlus : Nat → X),
        ZeroGapCoRayPair S γ x cMinus cPlus →
        gluedLine cMinus cPlus 0 = x ∧
        IsCompleteTimelikeLine S (gluedLine cMinus cPlus)
  radar_metric_and_minkowski :
    (∀ {X Slice : Type} (R : RadarCausalSlice X Slice) (p q r : Slice),
      radarDist R p p = 0 ∧
      radarDist R p r ≤ radarDist R p q + radarDist R q r) ∧
    (IsometricProductSplitting minkowskiSlice id ∧
     ∀ x y : Int, radarDist minkowskiSlice x y = radarDist minkowskiSlice y x)
  curved_cone_gap_split :
    (0 : Int) < busemannGap curvedConeSpace twoLineBase twoLineOff 1 1 ∧
    ¬ LineAndGapAgree flatParallelSpace curvedConeSpace
  viability_and_proper_time_bridge :
    (∀ {X Slice : Type} (S : SignedCausalSpace X) (w : Slice → Int → X),
      Closed (procStepRel (parallelShiftProcess w)) (OnCompleteParallelLine S w)) ∧
    (∀ (C : CausalPoset) (x y z : Nat),
      C.prec x y → C.prec y z →
      (causalPosetToSignedCausalSpace C).tau x y +
        (causalPosetToSignedCausalSpace C).tau y z ≤
      (causalPosetToSignedCausalSpace C).tau x z) ∧
    (∀ (S : DiscreteLorentzianSpace) (x y z : S.X),
      S.prec x y → S.prec y z →
      (discreteLorentzianToSignedCausalSpace S).tau x y +
        (discreteLorentzianToSignedCausalSpace S).tau y z ≤
      (discreteLorentzianToSignedCausalSpace S).tau x z)

/-- **Master Unified Discrete Causal-Spacetime Law (`discreteCausalSpacetimeLaw_holds`, `0` axioms):**
Constructively witnesses every component of `DiscreteCausalSpacetimeLaw` with empty axiom set `[]`. -/
theorem discreteCausalSpacetimeLaw_holds : DiscreteCausalSpacetimeLaw where
  reverse_triangle := fun C _ _ _ hxy hyz => properTime_reverse_triangle C hxy hyz
  iso_proper_time := fun iso _ _ hx hy => causalIso_preserves_properTime iso hx hy
  conformal_volume_split :=
    ⟨order_plus_volume_separates_conformal_fibers.1,
     order_plus_volume_separates_conformal_fibers.2.2.1⟩
  wep_carrier_blindness := fun _ _ _ _ _ _ _ => Iff.rfl
  spacelike_no_path := fun _ _ _ hSp => spacelike_no_causal_path hSp
  dimension_1d_2d_3d := dimension_split_1d_2d_3d.1
  growth_viability_open_future :=
    ⟨fun x y len => (geodesic_persists_in_viability_kernel x y len).1,
     fun C => (seqGrowth_open_future_unbounded C).1⟩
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
  busemann_monotonicity_and_sandwich := fun _ _ hLine _ _ _ hPast hFut =>
    bMinusApprox_le_bPlusApprox hLine hPast hFut
  busemann_vanishes_and_steep := fun _ _ hLine =>
    ⟨fun t _ _ hLo hHi => (busemann_gap_vanishes_on_line hLine t hLo hHi).2.2,
     fun _ _ r hxy hy => (busemann_steep_time_function hxy).1 r hy⟩
  zero_gap_co_ray_gluing := fun _ _ hLine _ _ _ hPair =>
    zero_gap_glues_complete_line hLine hPair
  radar_metric_and_minkowski :=
    ⟨fun R p q r => ⟨radarDist_self R p, radarDist_triangle R p q r⟩,
     ⟨minkowskiGrid2D_splits_isometrically.1, minkowskiGrid2D_splits_isometrically.2.1⟩⟩
  curved_cone_gap_split :=
    ⟨zero_lt_two_int,
     (curved_cone_gap_strictly_positive (fun _ => False) (fun _ h _ _ => h)).2.2.2⟩
  viability_and_proper_time_bridge :=
    ⟨fun S w => (parallel_lines_persist_in_viability_kernel S w).1,
     fun C _ _ _ hxy hyz =>
       (causalPosetToSignedCausalSpace C).reverse_triangle (Or.inr hxy) (Or.inr hyz),
     fun S _ _ _ hxy hyz =>
       (discreteLorentzianToSignedCausalSpace S).reverse_triangle (Or.inr hxy) (Or.inr hyz)⟩

/-- **Boundary 1 — Finite-Prefix & Coarse Indistinguishability Non-Certification (`验 ⊭`, `discrete_causal_spacetime_prefix_never_certifies`):**
Finite Rideout–Sorkin sequential-growth prefixes (`growthPrefix T`), line-only causal/proper-time
equivalence (`LineOnlyAgree`), and any coarse indistinguishability `Agree` never certify eternal
curvature viability, global zero-gap splitting, or continuum manifold emergence
(`Becoming.FinitePrefixFirewall`). -/
theorem discrete_causal_spacetime_prefix_never_certifies
    (T : Nat) (refutes : List CausalPoset → Bool)
    (hSound : ∀ tr, EternalCurvatureViable tr → refutes (growthPrefix T tr) = false)
    (cert : GrowthTrajectory → Prop)
    (hClosed : Closed (fun a b => growthPrefix T a = growthPrefix T b) cert)
    (lineCert : SignedCausalSpace TwoLineCarrier → Prop)
    (hLineClosed : Closed LineOnlyAgree lineCert)
    {U : Type} {Agree : U → U → Prop} {TailProp : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : TailProp u₁) (hNo : ¬ TailProp u₂)
    (uCert : U → Prop) (huClosed : Closed Agree uCert) :
    refutes (growthPrefix T (spikeTrajectory T)) = false ∧
    ¬ ((∀ tr, EternalCurvatureViable tr → cert tr) ∧
       (∀ tr, cert tr → EternalCurvatureViable tr)) ∧
    ¬ ((∀ S, ZeroOffLineBusemannGap S → lineCert S) ∧
       (∀ S, lineCert S → ZeroOffLineBusemannGap S)) ∧
    ¬ ((∀ u, TailProp u → uCert u) ∧ (∀ u, uCert u → TailProp u)) := by
  have hGrowth := causal_growth_prefix_never_certifies_eternal T refutes hSound cert hClosed
  have hCurved := curved_cone_gap_strictly_positive lineCert hLineClosed
  have hGen := FinitePrefixFirewall.agree_refutes_exact_classifier hAgree hYes hNo uCert huClosed
  exact ⟨hGrowth.1, hGrowth.2, hCurved.2.1.2, hGen.2.2⟩

/-- **Boundary 2 — Discrete Causal-Spacetime Dynamics Never Entails Normative Choice (`独 ⊭`, `discrete_causal_spacetime_not_entails_normative`):**
Any discrete causal-spacetime law `law : D → V → Prop` that is parameter-independent
(`Becoming.Kernel.Modal.ParamIndep law`) admits every rival parameter `v₀` violating `Target` and
can never entail `Target` (`独 ⊭`, `ParamIndep.admits_rival` / `ParamIndep.cannot_entail`). -/
theorem discrete_causal_spacetime_not_entails_normative
    {D V : Type} {law : D → V → Prop}
    (hInd : ParamIndep law) {Target : V → Prop}
    {d : D} {v : V} (hHolds : law d v) {v₀ : V} (hFails : ¬ Target v₀) :
    (law d v₀ ∧ ¬ Target v₀) ∧
    ¬ (∀ d' v', law d' v' → Target v') :=
  ⟨hInd.admits_rival hHolds hFails, hInd.cannot_entail hHolds hFails⟩

/-- Concrete witness showing `DiscreteCausalSpacetimeLaw` framed independently of continuation
significance `sig` admits bounded rival `boundedInTime 0` and never entails `Becoming.Unrestricted`
(`独 ⊭`). -/
theorem discrete_causal_spacetime_unrestricted_countermodel
    {Pos F : Type} (p₀ : Pos) (f₀ : F) :
    let law : SignedCausalSpace (Int × Int) → (Pos → Nat → F → Prop) → Prop :=
      fun _ _ => DiscreteCausalSpacetimeLaw
    let sig₀ : Pos → Nat → F → Prop := boundedInTime 0
    (law minkowskiSpace sig₀ ∧ ¬ Becoming.Unrestricted sig₀) ∧
    ¬ (∀ S' sig', law S' sig' → Becoming.Unrestricted sig') :=
  discrete_causal_spacetime_not_entails_normative
    (law := fun _ _ => DiscreteCausalSpacetimeLaw)
    (d := minkowskiSpace) (v := fun _ _ _ => True)
    (v₀ := boundedInTime (Pos := Pos) (F := F) 0)
    (fun _ _ _ h => h) discreteCausalSpacetimeLaw_holds
    ((bounded_in_time_rival (Pos := Pos) (F := F) 0).2 p₀ f₀)

/-- **KR Suppression & `P_2D_6` Synthesis Law (`DiscreteCausalSpacetimeSuppressionLaw`, `0` axioms):**
Bundles the constructive `P_2D_6` link-budget `FiberSplit`, `N₁`-widening resolution,
Loomis–Carlip threshold dominance, and KR-suppression non-entailment of higher-dimensional
causal geometry. -/
structure DiscreteCausalSpacetimeSuppressionLaw : Prop where
  p2d6Split : ∀ k : Nat, 2 ≤ k →
    FiberSplit SizeAndLinkSummary HasThreeChain ∧ FiberSplit SizeAndLinkSummary HasN1Interval
  p2d6Widening : ∀ k : Nat, 2 ≤ k →
    SizeLinkAndN1Summary (linearChainPoset k) ≠ SizeLinkAndN1Summary (sparseBipartitePoset k)
  loomisCarlipThreshold : ∀ m subLinearBits betaMult margin : Nat,
    4 * m * m + subLinearBits + margin ≤ betaMult * (4 * m * m) →
    2 ^ (krEntropyBits m subLinearBits) * 2 ^ margin ≤
      2 ^ (loomisCarlipLinkAction betaMult (krPoset m))
  krInsufficientForHigherDim : ∀ n : Nat, 2 ≤ n →
    FiberSplit subKRProfile IsExtendedCandidate

/-- Constructively witnesses `DiscreteCausalSpacetimeSuppressionLaw` with `0` axioms. -/
theorem discreteCausalSpacetime_suppression_law_holds :
    DiscreteCausalSpacetimeSuppressionLaw where
  p2d6Split := p2d6_link_budget_fiber_split
  p2d6Widening := fun k hk => (p2d6_interval_widening_resolves k hk).2.2
  loomisCarlipThreshold := loomis_carlip_kr_suppression_threshold
  krInsufficientForHigherDim := fun n hn => (kr_suppression_insufficient_for_higher_dim n hn).1

/-- **Non-Abelian Edge-Mode & Lorentzian Phase-Cancellation Synthesis (`DiscreteCausalSpacetimeEdgePhaseLaw`, `0` axioms):**
Unites constructive non-Abelian gauge-center `FiberSplit`, dyadic/Casimir Hilbert-space gap
positivity, and oscillatory KR cancellation vs. surviving manifold sectors. -/
structure DiscreteCausalSpacetimeEdgePhaseLaw : Prop where
  edgeFiberSplit : ∀ w d : Nat, 0 < w → 2 ≤ d →
    FiberSplit edgeProbProfile HasNonAbelianSector
  casimirGapPos : ∀ sectors : List (Nat × Nat), HasNonAbelianSector sectors →
    1 ≤ casimirExcessDimSum sectors ∧ 1 ≤ dyadicEdgeWeightSum sectors ∧ 2 ≤ totalEdgeHilbertDim sectors
  oscKRCancels : ∀ a c : Int, (0 : Int) < c → ∀ m k : Nat,
    intListSum (oscKRBlock a m) = 0 ∧
    (0 : Int) < intListSum (oscKRBlock a m ++ manifoldPhaseList c (k + 1))

/-- Constructively witnesses `DiscreteCausalSpacetimeEdgePhaseLaw` with `0` axioms. -/
theorem discreteCausalSpacetime_edge_phase_law_holds :
    DiscreteCausalSpacetimeEdgePhaseLaw where
  edgeFiberSplit := nonabelian_edge_center_fiber_split
  casimirGapPos := nonabelian_casimir_gap_pos
  oscKRCancels := osc_kr_cancellation_manifold_survives

end DiscreteCausalSpacetime
