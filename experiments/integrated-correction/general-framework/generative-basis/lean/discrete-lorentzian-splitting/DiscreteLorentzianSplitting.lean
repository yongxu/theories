import DiscreteLorentzianSplitting.DiscreteBusemannAndCoRays
import DiscreteLorentzianSplitting.RadarSpatialMetric
import DiscreteLorentzianSplitting.SplittingViabilityBridge
import Becoming.FinitePrefixFirewall
import Becoming.Significance

/-!
# Discrete Lorentzian Splitting (`DiscreteLorentzianSplitting`, `CFP13A`)

AI-written (`CFP13A` Track 1 Fast Lane, `0`-axiom `[]`, `Init`-only, zero Mathlib).

Root synthesis module joining three zero-axiom `Init`-only `L1` submodules:
- `DiscreteLorentzianSplitting.DiscreteBusemannAndCoRays`: `SignedCausalSpace` with complete
  integer timelike line `γ : Int → X`, `bPlusApprox` / `bMinusApprox` monotonicity and sandwich
  (`bPlusApprox_antitone`, `bMinusApprox_monotone`, `bMinusApprox_le_bPlusApprox`), vanishing gap
  along `γ` (`busemann_gap_vanishes_on_line`), `1`-steepness (`busemann_steep_time_function`), and
  zero-gap co-ray gluing into a complete timelike line (`zero_gap_glues_complete_line`).
- `DiscreteLorentzianSplitting.RadarSpatialMetric`: purely causal radar hitting distance
  `radarDist` on spatial slice `Slice`, metric axioms (`radarDist_self`, `radarDist_triangle` from
  causal transitivity, `radarDist_symm_of_time_reversal`), concrete 2D Minkowski lattice isometric
  splitting (`minkowskiGrid2D_splits_isometrically`), and sharp curved-cone countermodel
  (`curved_cone_gap_strictly_positive`, refuting line-only certificates via
  `Becoming.Kernel.Modal.agree_refutes_closed_cert` and separating via `widening_refines_separates`).
- `DiscreteLorentzianSplitting.SplittingViabilityBridge`: `Becoming.Viability.Kernel` / `Modal.Gfp`
  persistence of parallel lines and sequential-growth geodesic pairs
  (`parallel_lines_persist_in_viability_kernel`, `parallel_lines_seqGrowth_gfp`), and bridge to
  `CausalMetricEquivalence.properTime_reverse_triangle` (`causalPosetToSignedCausalSpace`,
  `causalPoset_busemann_steep_from_properTime`).

## Scope & Limitations (Rule 2 Admission Card)

- **Proved inside this package:** Constructive `0`-axiom `Init`-only theorems for discrete
  Busemann monotonicity, steepness, and co-ray gluing over `SignedCausalSpace`, computable
  causal radar metric laws, 2D Minkowski lattice isometric splitting, sharp curved-cone gap
  refutation of line-only certificates, `Becoming.Viability.Kernel` / `Modal.Gfp` parallel-line
  persistence, and `CausalMetricEquivalence.properTime_reverse_triangle` integration.
- **Not proved & failure walls (Rule 2):** Checking these Lean theorems never establishes empirical
  correspondence to physical Lorentzian spacetime, smooth continuum Lorentzian splitting theorems
  over `ℝ` (Galloway / Eschenburg / Braun–McCann), timelike Ricci curvature bounds, or elliptic
  `p`-d'Alembertian PDE rigidity (`CFP13B`); finite causal or line-only prefixes never certify
  global splitting or eternal zero-gap persistence (`验 ⊭`, `Becoming.FinitePrefixFirewall`); and
  pure discrete splitting dynamics never entails `Becoming.Unrestricted` or normative choice
  (`独 ⊭`, `Becoming.Kernel.Modal.ParamIndep`).
-/

namespace DiscreteLorentzianSplitting

open Becoming
open Becoming.Kernel.Modal
open CFP9DiscreteGaugeGravity
open CausalMetricEquivalence

/-- Unified constructive record joining discrete Busemann steepness and co-ray gluing, causal radar
metric laws, 2D Minkowski isometric splitting, sharp curved-cone separation, `Viability.Kernel`
persistence of parallel lines, and `CausalMetricEquivalence.properTime_reverse_triangle`. -/
structure DiscreteLorentzianSplittingLaw : Prop where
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
      (causalPosetToSignedCausalSpace C).tau x z)

/-- **Master Discrete Lorentzian Splitting Law (`discreteLorentzianSplittingLaw_holds`, `0` axioms):**
Constructively witnesses every component of `DiscreteLorentzianSplittingLaw`. -/
theorem discreteLorentzianSplittingLaw_holds : DiscreteLorentzianSplittingLaw where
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
       (causalPosetToSignedCausalSpace C).reverse_triangle (Or.inr hxy) (Or.inr hyz)⟩

/-- **Boundary 1 — Finite Prefix & Line-Only Non-Certification (`discrete_splitting_prefix_never_certifies_global`):**
1. Any sound finite-prefix Boolean refuter (`refutes : Q → Bool`) agrees across shared prefixes
   `prefixOf T tGood = prefixOf T tBad` and therefore passes a non-splitting continuation `tBad`
   (`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`).
2. No `LineOnlyAgree`-closed certificate `cert` can be both complete and sound for
   `ZeroOffLineBusemannGap` (`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` on
   `flatParallelSpace` vs. `curvedConeSpace`) (`验 ⊭`). -/
theorem discrete_splitting_prefix_never_certifies_global
    {Tr Q : Type} (prefixOf : Nat → Tr → Q) (T : Nat)
    {GlobalSplit : Tr → Prop} {tGood tBad : Tr}
    (hPrefix : prefixOf T tGood = prefixOf T tBad)
    (hGood : GlobalSplit tGood)
    (refutes : Q → Bool) (hSound : ∀ t, GlobalSplit t → refutes (prefixOf T t) = false)
    (cert : SignedCausalSpace TwoLineCarrier → Prop)
    (hClosed : Closed LineOnlyAgree cert) :
    refutes (prefixOf T tBad) = false ∧
    ((∀ S, cert S → ZeroOffLineBusemannGap S) → ¬ cert flatParallelSpace) ∧
    ¬ ((∀ S, ZeroOffLineBusemannGap S → cert S) ∧
       (∀ S, cert S → ZeroOffLineBusemannGap S)) := by
  have hMon := FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    prefixOf T hPrefix hGood refutes hSound
  have hAgree : LineOnlyAgree flatParallelSpace curvedConeSpace := by
    refine ⟨fun _ _ => Iff.rfl, fun s t => ?_⟩
    change t - s = (t - s) - 0
    exact (int_sub_zero_eq (t - s)).symm
  have hYes : ZeroOffLineBusemannGap flatParallelSpace := rfl
  have hNo : ¬ ZeroOffLineBusemannGap curvedConeSpace := by
    intro h
    change (2 : Int) = 0 at h
    exact two_ne_zero_int h
  have hRef := FinitePrefixFirewall.agree_refutes_exact_classifier
    hAgree hYes hNo cert hClosed
  exact ⟨hMon, hRef.1, hRef.2.2⟩

/-- **Boundary 2 — Discrete Splitting Dynamics Never Entails Normative Choice (`discrete_splitting_dynamics_not_entails_normative`):**
Any discrete causal-splitting law `law : D → V → Prop` that is parameter-independent
(`Becoming.Kernel.Modal.ParamIndep law`) admits every rival parameter `v₀` violating `Target` and
can never entail `Target` (`独 ⊭`, `ParamIndep.admits_rival` / `ParamIndep.cannot_entail`). -/
theorem discrete_splitting_dynamics_not_entails_normative
    {D V : Type} {law : D → V → Prop}
    (hInd : ParamIndep law) {Target : V → Prop}
    {d : D} {v : V} (hHolds : law d v) {v₀ : V} (hFails : ¬ Target v₀) :
    (law d v₀ ∧ ¬ Target v₀) ∧
    ¬ (∀ d' v', law d' v' → Target v') :=
  ⟨hInd.admits_rival hHolds hFails, hInd.cannot_entail hHolds hFails⟩

/-- Concrete witness showing `DiscreteLorentzianSplittingLaw` framed independently of `sig` never
entails `Becoming.Unrestricted` (`独 ⊭`). -/
theorem discrete_splitting_unrestricted_countermodel :
    let law : SignedCausalSpace (Int × Int) → (Unit → Nat → Unit → Prop) → Prop :=
      fun _ _ => DiscreteLorentzianSplittingLaw
    let sig₀ : Unit → Nat → Unit → Prop := fun _ _ _ => False
    (law minkowskiSpace sig₀ ∧ ¬ Becoming.Unrestricted sig₀) ∧
    ¬ (∀ S' sig', law S' sig' → Becoming.Unrestricted sig') := by
  refine discrete_splitting_dynamics_not_entails_normative
    (law := fun _ _ => DiscreteLorentzianSplittingLaw)
    (d := minkowskiSpace) (v := fun _ _ _ => True) (v₀ := fun _ _ _ => False)
    (fun _ _ _ h => h) discreteLorentzianSplittingLaw_holds ?_
  intro hUnr
  exact hUnr ((), 0, ())

end DiscreteLorentzianSplitting
