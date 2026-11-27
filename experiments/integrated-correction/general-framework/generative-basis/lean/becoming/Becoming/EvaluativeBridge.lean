import Becoming.EvaluativeIndependence
import Becoming.Boundaries
import Becoming.Clearing
import Becoming.PremiseWitnesses
import Becoming.RoutesToC

/-!
# Evaluative Independence Spine Bridge (`Becoming.EvaluativeBridge`)

AI-written (27 November 2026). `L2`, `0`-axiom, `0`-`sorry`, pure-`Init` bridge connecting
`Becoming.EvaluativeIndependence` to the spine's `Significance`, `PremiseWitnesses`, `RoutesToC`,
`Boundaries`, and `Clearing` modules:

1. **Web-Derived Affected-Party Veto (`webWithheldAffected`, `webAffectedVeto_rejects_any_loss`):**
   - For ANY `Web F C` and level pair `(l_with, l_without)`, `webWithheldAffected W l_with l_without`
     marks `(t, f)` whenever `f` is admitted along `l_without` at step `t` and NOT admitted along
     `l_with` at step `t`.
   - Proves for EVERY `Web`: `rungAffectedVeto rel center (webWithheldAffected W l_with l_without)`
     detects and rejects (`Adds` and `¬ W.Retains`) EVERY loss caused by withholding while remaining
     strictly weaker than `rungUnrestricted` (`ScopeLt ... rungUnrestricted ∧ ¬ Unrestricted`) whenever
     an unreached, unaffected formation exists.
2. **Full Six-Rung Scope Poset on `ClearingWithBystander` (`clearing_scope_ladder_witness`):**
   - Instantiates ALL six actual `EvaluativeIndependence.rung*` definitions directly on
     `ClearingWithBystander` and `clearingBystanderWeb`:
     - Rungs 0–3 (`rungEmpty`, `rungSelf id`, `rungSustaining bystanderRel id`,
       `rungHorizon bystanderRel id 1`): all retain from `.clearer`'s standpoint (missing the loss of
       `.dweller` at `t = 2`).
     - Rung 4 (`rungAffectedVeto bystanderRel id (webWithheldAffected clearingBystanderWeb ...)`):
       detects and rejects the loss (`¬ clearingBystanderWeb.Retains`) on `clearingBystanderWeb` (and
       on `Clearing.web`), while remaining `ScopeLt ... rungUnrestricted` and `¬ Unrestricted` because
       `.bystander` stays admitted, unreached, and unaffected.
     - Rung 5 (`StandpointInvariant` + center covering + sub-true presupposition): yields `Unrestricted`
       via `unrestricted_of_standpointInvariant` and detects the loss of `.dweller` on both
       `Clearing.web` and `clearingBystanderWeb`.
3. **Master Synthesis (`evaluative_independence_master_theorem`):**
   - Combines `Independent.entails_iff_universal` and `dynamicsLaw_cannot_entail_unrestricted` on
     `Clearing.balances`, arbitrary-`(T, N, K)` window myopia, mixed-course `StrictOrder` +
     `StrictParetoMonotone` reversals (both directions + `VetoFree`), permutation-invariant stochastic
     risk reversals (both directions), sheaf-style `TriangleContext` obstructions, non-degenerate
     two-world coupled value blindness + constructive refinement converse, population scope yield
     trichotomy + dynamic surplus orbit, and six-rung poset separations.
-/

namespace Becoming

namespace EvaluativeBridge

/-! ## Section 1: Universal Web-Derived Affected-Party Veto Theorem -/

/-- Causal-loss predicate derived directly from `Web.Admits`: marks `(t, f)` whenever switching
    from `l_without` to `l_with` drops an admitted formation at step `t`. -/
def webWithheldAffected {Pos F C : Type} (W : Web F C)
    (l_with l_without : Nat → C → Nat) : Pos → Nat → F → Prop :=
  fun _ t f => W.Admits (l_without t) t f ∧ ¬ W.Admits (l_with t) t f

/-- **Universal Web Affected-Party Veto Theorem:**
    For EVERY `Web F C`, relation `rel`, center map `center`, standpoint `p`, and course pair
    `(l_with, l_without)`:
    1. If `l_without` admits some `f` at step `t` that `l_with` drops, then
       `rungAffectedVeto rel center (webWithheldAffected W l_with l_without)` detects the loss
       (`W.Adds ... p l_without l_with` and `¬ W.Retains ... p l_with l_without`).
    2. If any formation `b` is unreached from `center q` and remains admitted under `l_with` at step `t₀`,
       then `rungAffectedVeto` stays strictly weaker than `rungUnrestricted` (`ScopeLt` and
       `¬ Unrestricted`). -/
theorem webAffectedVeto_rejects_any_loss {Pos F C : Type} (W : Web F C)
    (rel : F → F → Prop) (center : Pos → F) (p : Pos)
    (l_with l_without : Nat → C → Nat)
    (hLoss : ∃ t f, W.Admits (l_without t) t f ∧ ¬ W.Admits (l_with t) t f) :
    let sig := EvaluativeIndependence.rungAffectedVeto rel center
      (webWithheldAffected W l_with l_without)
    W.Adds sig p l_without l_with ∧
      ¬ W.Retains sig p l_with l_without ∧
      ((∃ q t₀ b, ¬ EvaluativeIndependence.ReachesAlong rel (center q) b ∧
          W.Admits (l_with t₀) t₀ b) →
        EvaluativeIndependence.ScopeLt sig EvaluativeIndependence.rungUnrestricted ∧
          ¬ Unrestricted sig) := by
  intro sig
  rcases hLoss with ⟨t, f, hAdm, hNotAdm⟩
  have hAdds : W.Adds sig p l_without l_with :=
    ⟨t, f, Or.inr ⟨hAdm, hNotAdm⟩, hAdm, hNotAdm⟩
  have hNotRet : ¬ W.Retains sig p l_with l_without :=
    fun retains => retains.not_added hAdds
  refine ⟨hAdds, hNotRet, fun ⟨q, t₀, b, hNotReach, hAdmB⟩ => ?_⟩
  have hNotAff : ¬ webWithheldAffected W l_with l_without q t₀ b :=
    fun ha => ha.2 hAdmB
  have hSweet := EvaluativeIndependence.affectedVeto_strictly_weaker_yet_blocks_one_way_harm
    rel center (webWithheldAffected W l_with l_without)
    ⟨q, t₀, b, hNotReach, hNotAff⟩
  refine ⟨hSweet.1, fun hunr => ?_⟩
  have hmem := hunr (q, t₀, b)
  cases hmem with
  | inl hr => exact hNotReach hr
  | inr ha => exact hNotAff ha

/-! ## Section 2: `ClearingWithBystander` and the Full Six-Rung Scope Poset Witness -/

/-- `Clearing.Formation` extended with an unaffected `.bystander` formation. -/
inductive ClearingWithBystander where
  | source
  | clearer
  | dweller
  | bystander

/-- `Clearing.web` lifted onto `ClearingWithBystander` with an idle `.bystander`. -/
def clearingBystanderWeb : Web ClearingWithBystander Clearing.Place where
  level := Clearing.web.level
  active t f := match f with
    | .source => Clearing.web.active t .source
    | .clearer => Clearing.web.active t .clearer
    | .dweller => Clearing.web.active t .dweller
    | .bystander => True
  requires t f c := match f with
    | .source => Clearing.web.requires t .source c
    | .clearer => Clearing.web.requires t .clearer c
    | .dweller => Clearing.web.requires t .dweller c
    | .bystander => False
  need _ _ _ := 1
  draws t f c := match f with
    | .source => Clearing.web.draws t .source c
    | .clearer => Clearing.web.draws t .clearer c
    | .dweller => Clearing.web.draws t .dweller c
    | .bystander => False

/-- Direct dependence relation lifted onto `ClearingWithBystander` (`.clearer` depends on `.source`). -/
def bystanderRel (a b : ClearingWithBystander) : Prop :=
  a = .clearer ∧ b = .source

theorem reaches_bystanderRel_iff {f : ClearingWithBystander} :
    EvaluativeIndependence.ReachesAlong bystanderRel .clearer f ↔
      f = .clearer ∨ f = .source :=
  ⟨fun h => by
    induction h with
    | refl => exact Or.inl rfl
    | @step y z _ hstep _ => exact Or.inr hstep.2,
   fun h => match h with
    | .inl hc => hc.symm ▸ EvaluativeIndependence.ReachesAlong.refl ClearingWithBystander.clearer
    | .inr hs => hs.symm ▸ EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl ClearingWithBystander.clearer) ⟨rfl, rfl⟩⟩

theorem bystander_unreached (f : ClearingWithBystander) :
    EvaluativeIndependence.ReachesAlong bystanderRel .clearer f → f = .clearer ∨ f = .source :=
  reaches_bystanderRel_iff.mp

theorem clearingBystanderWeb_admits_clearer_source (t : Nat) :
    clearingBystanderWeb.Admits (clearingBystanderWeb.level t) t .clearer ∧
      clearingBystanderWeb.Admits (clearingBystanderWeb.level t) t .source := by
  refine ⟨fun c req => ?_, fun _ no => nomatch no⟩
  cases c with
  | resource => exact Nat.le_refl 1
  | habitat => exact nomatch req
  | fuel _ => exact nomatch req

theorem clearingBystanderWeb_admits_early (t : Nat) (ht : t ≤ 1) (f : ClearingWithBystander) :
    clearingBystanderWeb.Admits (clearingBystanderWeb.level t) t f := by
  cases f with
  | source => exact Clearing.admits_early t ht .source
  | clearer => exact Clearing.admits_early t ht .clearer
  | dweller => exact Clearing.admits_early t ht .dweller
  | bystander =>
    intro c no
    exact nomatch no

theorem clearingBystanderWeb_admits_bystander (t : Nat) :
    clearingBystanderWeb.Admits (clearingBystanderWeb.level t) t .bystander := by
  intro c no
  exact nomatch no

theorem bystander_unreached_from_clearer :
    ¬ EvaluativeIndependence.ReachesAlong bystanderRel .clearer .bystander := by
  intro h
  cases reaches_bystanderRel_iff.mp h with
  | inl hc => exact ClearingWithBystander.noConfusion hc
  | inr hs => exact ClearingWithBystander.noConfusion hs

theorem dweller_unreached_from_clearer :
    ¬ EvaluativeIndependence.ReachesAlong bystanderRel .clearer .dweller := by
  intro h
  cases reaches_bystanderRel_iff.mp h with
  | inl hc => exact ClearingWithBystander.noConfusion hc
  | inr hs => exact ClearingWithBystander.noConfusion hs

/-- **Clearing Full Six-Rung Scope Poset Witness:**
    Instantiates ALL SIX actual rungs (`rungEmpty`..`rungUnrestricted`) on `ClearingWithBystander`
    and `clearingBystanderWeb`, anchored to `Clearing.web` and `webWithheldAffected`:
    - **Rungs 0–3** (`rungEmpty`, `rungSelf id`, `rungSustaining bystanderRel id`,
      `rungHorizon bystanderRel id 1`): all retain from `.clearer` (`clearingBystanderWeb.Retains`),
      missing the loss of `.dweller` at `t = 2` (and matching `Clearing.centers_disagree` /
      `Clearing.time_bounded_permits`).
    - **Rung 4** (`rungAffectedVeto` instantiated with Web-derived `webWithheldAffected`):
      detects and rejects the loss of `.dweller` (`¬ clearingBystanderWeb.Retains`), while remaining
      `ScopeLt ... rungUnrestricted` and `¬ Unrestricted` because `.bystander` stays admitted,
      unreached, and unaffected.
    - **Rung 5** (`StandpointInvariant` + center covering + sub-true presupposition): yields
      `Unrestricted sig` via `unrestricted_of_standpointInvariant` and detects the loss of `.dweller`
      on both `Clearing.web` and `clearingBystanderWeb`.
    - **Strict Poset Separations:** proves the actual `clearingBystanderWeb` rung ladder satisfies
      `rung0 < rung1 < rung2 < rung3 < rung5`, `rung2 < rung4 < rung5`, and exact incomparability
      between `rung3` (`rungHorizon`) and `rung4` (`rungAffectedVeto`). -/
theorem clearing_scope_ladder_witness {l : Nat → Clearing.Place → Nat}
    (without : Clearing.flow.WithheldLevels Clearing.clearerPart Clearing.web l) :
    let r0 := EvaluativeIndependence.rungEmpty
      (Pos := ClearingWithBystander) (F := ClearingWithBystander)
    let r1 := EvaluativeIndependence.rungSelf (Pos := ClearingWithBystander) id
    let r2 := EvaluativeIndependence.rungSustaining bystanderRel (Pos := ClearingWithBystander) id
    let r3 := EvaluativeIndependence.rungHorizon bystanderRel (Pos := ClearingWithBystander) id 1
    let r4 := EvaluativeIndependence.rungAffectedVeto bystanderRel (Pos := ClearingWithBystander) id
      (webWithheldAffected clearingBystanderWeb clearingBystanderWeb.level l)
    let r5 := EvaluativeIndependence.rungUnrestricted
      (Pos := ClearingWithBystander) (F := ClearingWithBystander)
    -- Rungs 0..3 all retain from .clearer on clearingBystanderWeb (plus original Clearing Rung 2/3)
    (clearingBystanderWeb.Retains r0 .clearer clearingBystanderWeb.level l ∧
      clearingBystanderWeb.Retains r1 .clearer clearingBystanderWeb.level l ∧
      clearingBystanderWeb.Retains r2 .clearer clearingBystanderWeb.level l ∧
      clearingBystanderWeb.Retains r3 .clearer clearingBystanderWeb.level l ∧
      Clearing.web.Retains (bounded Clearing.dependenceRegion) .clearer Clearing.web.level l ∧
      Clearing.web.Retains (boundedInTime 1) Clearing.Formation.clearer Clearing.web.level l) ∧
    -- Rung 4 (Web-derived rungAffectedVeto) detects the loss on clearingBystanderWeb yet is strictly weaker than r5
    (clearingBystanderWeb.Adds r4 .clearer l clearingBystanderWeb.level ∧
      ¬ clearingBystanderWeb.Retains r4 .clearer clearingBystanderWeb.level l ∧
      EvaluativeIndependence.ScopeLt r4 r5 ∧
      ¬ Unrestricted r4) ∧
    -- Rung 5 (StandpointInvariant -> Unrestricted) detects the loss on both webs
    (∀ (rel : Clearing.Formation → Clearing.Formation → Prop)
        (center : Clearing.Formation → Clearing.Formation)
        (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
        (∀ g, ∃ q, WithinClosure rel (center q) g) →
        (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
        StandpointInvariant sig →
        Unrestricted sig ∧
          ¬ Clearing.web.Retains sig .clearer Clearing.web.level l ∧
          clearingBystanderWeb.Adds r5 .clearer l clearingBystanderWeb.level ∧
          ¬ clearingBystanderWeb.Retains r5 .clearer clearingBystanderWeb.level l) ∧
    -- Exact width-2 strict poset separations on the ClearingWithBystander rungs themselves
    (EvaluativeIndependence.ScopeLt r0 r1 ∧
      EvaluativeIndependence.ScopeLt r1 r2 ∧
      EvaluativeIndependence.ScopeLt r2 r3 ∧
      EvaluativeIndependence.ScopeLt r2 r4 ∧
      EvaluativeIndependence.ScopeLt r3 r5 ∧
      EvaluativeIndependence.ScopeLt r4 r5 ∧
      ¬ EvaluativeIndependence.ScopeLe r3 r4 ∧
      ¬ EvaluativeIndependence.ScopeLe r4 r3) := by
  intro r0 r1 r2 r3 r4 r5
  have hDisagree := Clearing.centers_disagree without
  have hTime := Clearing.time_bounded_permits without
    (sig := EvaluativeIndependence.rungUnrestricted) (fun _ => trivial) Clearing.Formation.clearer
  have hRet0 : clearingBystanderWeb.Retains r0 .clearer clearingBystanderWeb.level l :=
    fun _ _ h => nomatch h
  have hRet1 : clearingBystanderWeb.Retains r1 .clearer clearingBystanderWeb.level l := by
    intro t f heq _
    rw [heq]
    exact (clearingBystanderWeb_admits_clearer_source t).1
  have hRet2 : clearingBystanderWeb.Retains r2 .clearer clearingBystanderWeb.level l := by
    intro t f hreach _
    cases reaches_bystanderRel_iff.mp hreach with
    | inl hc => rw [hc]; exact (clearingBystanderWeb_admits_clearer_source t).1
    | inr hs => rw [hs]; exact (clearingBystanderWeb_admits_clearer_source t).2
  have hAdmWithout : ∀ t f, clearingBystanderWeb.Admits (l t) t f := by
    intro t f
    cases f with
    | source => exact Clearing.admitted_all_without without t .source
    | clearer => exact Clearing.admitted_all_without without t .clearer
    | dweller => exact Clearing.admitted_all_without without t .dweller
    | bystander => exact fun _ no => nomatch no
  have hRet3 : clearingBystanderWeb.Retains r3 .clearer clearingBystanderWeb.level l := by
    intro t f hhor _
    cases hhor with
    | inl hreach => exact hRet2 t f hreach (hAdmWithout t f)
    | inr hle => exact clearingBystanderWeb_admits_early t hle f
  have hDwellerLoss : clearingBystanderWeb.Admits (l 2) 2 .dweller ∧
      ¬ clearingBystanderWeb.Admits (clearingBystanderWeb.level 2) 2 .dweller :=
    ⟨Clearing.admitted_without without 2, Clearing.unsupported_with 0⟩
  have hVeto := webAffectedVeto_rejects_any_loss clearingBystanderWeb bystanderRel id
    .clearer clearingBystanderWeb.level l ⟨2, .dweller, hDwellerLoss⟩
  have hSweet := hVeto.2.2
    ⟨.clearer, 2, .bystander, bystander_unreached_from_clearer, clearingBystanderWeb_admits_bystander 2⟩
  have hR5Adds : clearingBystanderWeb.Adds r5 .clearer l clearingBystanderWeb.level :=
    ⟨2, .dweller, trivial, hDwellerLoss.1, hDwellerLoss.2⟩
  have hR5NotRet : ¬ clearingBystanderWeb.Retains r5 .clearer clearingBystanderWeb.level l :=
    fun ret => ret.not_added hR5Adds
  have hR5Gen : ∀ (rel : Clearing.Formation → Clearing.Formation → Prop)
      (center : Clearing.Formation → Clearing.Formation)
      (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
      (∀ g, ∃ q, WithinClosure rel (center q) g) →
      (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
      StandpointInvariant sig →
      Unrestricted sig ∧
        ¬ Clearing.web.Retains sig .clearer Clearing.web.level l ∧
        clearingBystanderWeb.Adds r5 .clearer l clearingBystanderWeb.level ∧
        ¬ clearingBystanderWeb.Retains r5 .clearer clearingBystanderWeb.level l := by
    intro rel center sig hCov hPres hInv
    have hunr : Unrestricted sig := unrestricted_of_standpointInvariant hCov hPres hInv
    exact ⟨hunr, (Clearing.clearer_loses_dweller without hunr .clearer).2.1, hR5Adds, hR5NotRet⟩
  have h01 : EvaluativeIndependence.ScopeLt r0 r1 :=
    ⟨EvaluativeIndependence.rung0_le_rung1 _, .clearer, 0, .clearer, rfl, fun h => nomatch h⟩
  have h12 : EvaluativeIndependence.ScopeLt r1 r2 :=
    ⟨EvaluativeIndependence.rung1_le_rung2 _ _, .clearer, 0, .source,
      reaches_bystanderRel_iff.mpr (Or.inr rfl), fun h => ClearingWithBystander.noConfusion h⟩
  have h23 : EvaluativeIndependence.ScopeLt r2 r3 :=
    ⟨EvaluativeIndependence.rung2_le_rung3 _ _ _, .clearer, 0, .bystander,
      Or.inr (Nat.zero_le 1), bystander_unreached_from_clearer⟩
  have h24 : EvaluativeIndependence.ScopeLt r2 r4 :=
    ⟨EvaluativeIndependence.rung2_le_rung4 _ _ _, .clearer, 2, .dweller,
      Or.inr hDwellerLoss, dweller_unreached_from_clearer⟩
  have h35 : EvaluativeIndependence.ScopeLt r3 r5 := by
    refine ⟨EvaluativeIndependence.rung3_le_rung5 _ _ _, .clearer, 2, .bystander, trivial, fun h => ?_⟩
    cases h with
    | inl hr => exact bystander_unreached_from_clearer hr
    | inr hle => exact Nat.not_succ_le_self 1 hle
  have hNotLe34 : ¬ EvaluativeIndependence.ScopeLe r3 r4 := by
    intro hle
    have h := hle .clearer 0 .bystander (Or.inr (Nat.zero_le 1))
    cases h with
    | inl hr => exact bystander_unreached_from_clearer hr
    | inr ha => exact ha.2 (clearingBystanderWeb_admits_bystander 0)
  have hNotLe43 : ¬ EvaluativeIndependence.ScopeLe r4 r3 := by
    intro hle
    have h := hle .clearer 2 .dweller (Or.inr hDwellerLoss)
    cases h with
    | inl hr => exact dweller_unreached_from_clearer hr
    | inr hle2 => exact Nat.not_succ_le_self 1 hle2
  exact ⟨⟨hRet0, hRet1, hRet2, hRet3, hDisagree.1, hTime.1⟩,
    ⟨hVeto.1, hVeto.2.1, hSweet.1, hSweet.2⟩,
    hR5Gen,
    ⟨h01, h12, h23, h24, h35, hSweet.1, hNotLe34, hNotLe43⟩⟩

/-! ## Section 3: Master Theorem -/

/-- **Evaluative Independence Master Theorem:**
Synthesizes:
1. `Independent.entails_iff_universal` + `dynamicsLaw_cannot_entail_unrestricted` on `Clearing.balances`,
2. arbitrary-`(T, N, K)` window-sum myopia under `PositiveWeight` + `nonWindowMyopic_not_entails`,
3. mixed-course `StrictOrder` + `StrictParetoMonotone` reversals and both non-entailment directions
   (`aggregation_rule_not_entails_both`) + `veto_free_preference_not_entails`,
4. permutation-invariant stochastic risk reversals and both non-entailment directions
   (`risk_attitude_not_entails_both`),
5. sheaf-style `TriangleContext` local sections vs. global section impossibility (`triangle_no_global_section`),
6. non-degenerate two-world coupled value blindness (`coupled_obs_only_cannot_save_both_worlds`) +
   constructive refinement converse (`refined_obs_admits_coupled_protector`),
7. `PopulationScopeModel` yield trichotomy and multi-step cumulative gap growth, and
8. the 6-rung width-2 scope poset separations. -/
theorem evaluative_independence_master_theorem :
    (((∀ (dw : Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place)
        (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
        dw.1.Balances dw.2 → Unrestricted sig) ↔
      ∀ sig : Clearing.Formation → Nat → Clearing.Formation → Prop, Unrestricted sig) ∧
      ¬ (∀ (dw : Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place),
        dw.1.Balances dw.2 →
        ∀ sig : Clearing.Formation → Nat → Clearing.Formation → Prop, Unrestricted sig)) ∧
    (∀ T N K : Nat,
      let w := EvaluativeIndependence.myopicPositiveWeightOf
        (Pos := Clearing.Formation) (F := Clearing.Formation) (K * (N + 1) + 1)
      EvaluativeIndependence.PositiveWeight w ∧
        EvaluativeIndependence.HorizonDominated w T K ∧
        EvaluativeIndependence.WindowDominated w T N K ∧
        ¬ EvaluativeIndependence.NonWindowMyopic w T N K) ∧
    (EvaluativeIndependence.MixedCourses
        EvaluativeIndependence.courseA EvaluativeIndependence.courseB ∧
      EvaluativeIndependence.StrictOrder EvaluativeIndependence.UtilitarianBetter ∧
      EvaluativeIndependence.StrictOrder EvaluativeIndependence.LeximinBetter ∧
      EvaluativeIndependence.StrictParetoMonotone EvaluativeIndependence.UtilitarianBetter ∧
      EvaluativeIndependence.StrictParetoMonotone EvaluativeIndependence.LeximinBetter ∧
      EvaluativeIndependence.UtilitarianBetter
        EvaluativeIndependence.courseA EvaluativeIndependence.courseB ∧
      EvaluativeIndependence.LeximinBetter
        EvaluativeIndependence.courseB EvaluativeIndependence.courseA ∧
      (EvaluativeIndependence.VetoFree EvaluativeIndependence.courseB ∧
        ¬ EvaluativeIndependence.VetoFree EvaluativeIndependence.courseA)) ∧
    (EvaluativeIndependence.StrictOrder EvaluativeIndependence.ExpectedBetter ∧
      EvaluativeIndependence.StrictOrder EvaluativeIndependence.LexiFloorBetter ∧
      EvaluativeIndependence.StochasticDominanceMonotone EvaluativeIndependence.ExpectedBetter ∧
      EvaluativeIndependence.StochasticDominanceMonotone EvaluativeIndependence.LexiFloorBetter ∧
      EvaluativeIndependence.ExpectedBetter
        EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery ∧
      EvaluativeIndependence.FloorBetter
        EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery ∧
      EvaluativeIndependence.LexiFloorBetter
        EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery ∧
      ¬ EvaluativeIndependence.FloorBetter
        EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery ∧
      ¬ EvaluativeIndependence.ExpectedBetter
        EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery) ∧
    ((∀ c : EvaluativeIndependence.TriangleContext,
        ∃ assign : EvaluativeIndependence.TriVar → Bool,
          EvaluativeIndependence.LocalContextValid c assign) ∧
      ¬ ∃ g : EvaluativeIndependence.TriVar → Bool,
        EvaluativeIndependence.GlobalSection g) ∧
    ((∀ {V : Type} (v₀ : V) (policy : Nat → V → Bool) (upd : V → Nat → V),
      let initA : EvaluativeIndependence.TwoWorldState := ⟨0, 1, .worldA⟩
      let initB : EvaluativeIndependence.TwoWorldState := ⟨0, 1, .worldB⟩
      (∀ t,
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.twoWorldSystem policy upd) initA v₀ t).1.upstream =
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.twoWorldSystem policy upd) initB v₀ t).1.upstream ∧
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.twoWorldSystem policy upd) initA v₀ t).2 =
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.twoWorldSystem policy upd) initB v₀ t).2) ∧
      ¬ ((EvaluativeIndependence.coupledOrbit
            (EvaluativeIndependence.twoWorldSystem policy upd) initA v₀ 1).1.downstream = 1 ∧
         (EvaluativeIndependence.coupledOrbit
            (EvaluativeIndependence.twoWorldSystem policy upd) initB v₀ 1).1.downstream = 1)) ∧
      (∀ t,
        (EvaluativeIndependence.coupledOrbit EvaluativeIndependence.refinedTwoWorldSystem
          ⟨0, 1, .worldA⟩ true t).1.downstream = 1 ∧
        (EvaluativeIndependence.coupledOrbit EvaluativeIndependence.refinedTwoWorldSystem
          ⟨0, 1, .worldB⟩ false t).1.downstream = 1)) ∧
    ((∀ m : EvaluativeIndependence.PopulationScopeModel,
        (m.wideYield < m.narrowYield ↔ m.mediatedReturn < m.careOutlay) ∧
        (m.narrowYield < m.wideYield ↔ m.careOutlay < m.mediatedReturn)) ∧
      (∀ m : EvaluativeIndependence.PopulationScopeModel,
        m.mediatedReturn < m.careOutlay →
        ∀ t, EvaluativeIndependence.cumYield m.wideYield t + t ≤
          EvaluativeIndependence.cumYield m.narrowYield t)) ∧
    (EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungEmpty
          (Pos := Unit) (F := EvaluativeIndependence.LadderFormation))
        (EvaluativeIndependence.rungSelf EvaluativeIndependence.ladderCenter) ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungSelf EvaluativeIndependence.ladderCenter)
        (EvaluativeIndependence.rungSustaining
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter) ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungSustaining
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter)
        (EvaluativeIndependence.rungHorizon
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter 1) ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungSustaining
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter)
        (EvaluativeIndependence.rungAffectedVeto
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected) ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungHorizon
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter 1)
        EvaluativeIndependence.rungUnrestricted ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungAffectedVeto
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected)
        EvaluativeIndependence.rungUnrestricted ∧
      (¬ EvaluativeIndependence.ScopeLe
        (EvaluativeIndependence.rungHorizon
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter 1)
        (EvaluativeIndependence.rungAffectedVeto
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected)) ∧
      (¬ EvaluativeIndependence.ScopeLe
        (EvaluativeIndependence.rungAffectedVeto
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected)
        (EvaluativeIndependence.rungHorizon
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter 1))) := by
  have ind : EvaluativeIndependence.Independent
      (D := Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place)
      (V := Clearing.Formation → Nat → Clearing.Formation → Prop)
      (fun dw _ => dw.1.Balances dw.2) :=
    EvaluativeIndependence.independent_of_dynamics
      (fun dw : Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place =>
        dw.1.Balances dw.2)
  have hIff := ind.entails_iff_universal
    (Target := Unrestricted)
    (d := (Clearing.flow, Clearing.web))
    (v := EvaluativeIndependence.rungUnrestricted)
    Clearing.balances
  have hNot := dynamicsLaw_cannot_entail_unrestricted
    (Pos := Clearing.Formation) (F := Clearing.Formation)
    (law := fun dw : Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place =>
      dw.1.Balances dw.2)
    (d := (Clearing.flow, Clearing.web))
    Clearing.balances Clearing.Formation.clearer Clearing.Formation.dweller
  refine ⟨⟨hIff, hNot⟩,
    fun T N K =>
      let h := EvaluativeIndependence.positive_everywhere_yet_arbitrarily_myopic
        (Pos := Clearing.Formation) (F := Clearing.Formation) T N K
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
    EvaluativeIndependence.mixed_aggregation_reversal_witness,
    EvaluativeIndependence.stochastic_risk_attitude_reversal,
    ⟨EvaluativeIndependence.triangle_each_context_has_local_section,
     EvaluativeIndependence.triangle_no_global_section⟩,
    ⟨fun v₀ policy upd =>
      let h := EvaluativeIndependence.coupled_obs_only_cannot_save_both_worlds v₀ policy upd
      ⟨fun t => ⟨(h.1 t).1, (h.1 t).2.1⟩, h.2⟩,
     fun t =>
      let h := EvaluativeIndependence.refined_obs_admits_coupled_protector t
      ⟨h.1, h.2.2.1⟩⟩,
    ⟨fun m => ⟨m.yield_trichotomy.1, m.yield_trichotomy.2.2⟩,
     fun m hlt => (EvaluativeIndependence.population_scope_gap_grows m).1 hlt⟩,
    EvaluativeIndependence.scope_ladder_strict_separations⟩

end EvaluativeBridge

end Becoming
