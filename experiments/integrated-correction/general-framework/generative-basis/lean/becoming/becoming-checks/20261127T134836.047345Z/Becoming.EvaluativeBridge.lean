import Becoming.EvaluativeIndependence
import Becoming.Boundaries
import Becoming.Clearing
import Becoming.PremiseWitnesses
import Becoming.RoutesToC

/-!
# Evaluative Independence Spine Bridge (`Becoming.EvaluativeBridge`)

AI-written (27 November 2026). `L1`, `0`-axiom, `0`-`sorry`, pure-`Init` bridge connecting
`Becoming.EvaluativeIndependence` to the spine's `Significance`, `PremiseWitnesses`, `RoutesToC`,
`Boundaries`, and `Clearing` modules:

1. **Structural Contested-Condition Veto (`webConditionDependence`, `webConditionDependence_detects_depletion`):**
   - For ANY `Web F C` and condition `c : C`, `webConditionDependence W c` marks `(t, f)` whenever `f`
     structurally requires `c` (`W.requires t f c`) — **without reading the compared course pair
     `(l_with, l_without)`** (non-circular!).
   - Proves for EVERY `Web`: whenever `l_without` admits some `f` requiring `c` that `l_with` fails
     to admit, `rungAffected rel center (webConditionDependence W c)` detects the loss (`W.Adds` and
     `¬ W.Retains`). Whenever an unreached formation `b` does not require `c`, `rungAffected` stays
     strictly weaker than `rungUnrestricted` (`ScopeLt ... rungUnrestricted ∧ ¬ Unrestricted`).
2. **Full Six-Rung Scope Witness on `ClearingWithBystander` (`clearing_scope_ladder_witness`):**
   - Direction in `Clearing`: **withholding** `Clearing.clearerPart` via `l` *preserves* `.dweller`,
     while **including** `Clearing.clearerPart` (`Clearing.web.level`) depletes `.habitat` and
     loses `.dweller` from step `2` on.
   - Instantiates ALL six actual `EvaluativeIndependence.rung*` definitions directly on
     `ClearingWithBystander` and `clearingBystanderWeb`:
     - Rungs 0–3 (`rungEmpty`, `rungSelf id`, `rungSustaining bystanderRel id`,
       `rungHorizon bystanderRel id 1`): all retain from `.clearer`'s standpoint (missing `.dweller`).
     - Rung 4 (`rungAffected bystanderRel id (webConditionDependence clearingBystanderWeb Clearing.Place.habitat)`):
       structurally derived from `.habitat`-dependence alone (no reference to `l`), yet detects and
       rejects the loss of `.dweller`, while remaining `ScopeLt ... rungUnrestricted` and
       `¬ Unrestricted` because `.bystander` does not require `.habitat` and is unreached.
     - Rung 5 (`StandpointInvariant` + center covering + sub-true presupposition): yields `Unrestricted`
       via `unrestricted_of_standpointInvariant` on both `Clearing.Formation` and `ClearingWithBystander`,
       and detects the loss of `.dweller` on both webs.
   - Proves strict inclusions and `rung3` vs `rung4` incomparability directly on `ClearingWithBystander`.
3. **Spine Synthesis (`evaluative_independence_spine_synthesis`):**
   - Exact 1-to-1 conjunction of:
     1) `Independent.entails_iff_universal` + `dynamicsLaw_cannot_entail_unrestricted` on `Clearing.balances`,
     2) arbitrary-`(T, N, K)` window myopia + `nat_positive_weight_not_uniformly_window_dominated`,
     3) mixed-course `StrictOrder` + `StrictParetoMonotone` reversals + `BothSupported` converse/non-entailment,
     4) permutation-invariant + `SwapInvariant` stochastic risk reversals,
     5) Specker `TriangleContext` local-consistency vs. global-assignment obstruction,
     6) non-degenerate two-world blindness (`coupled_obs_only_cannot_save_both_worlds`) + shared-`v₀`
        refinement converse (`refined_obs_admits_coupled_protector`),
     7) full 3-way `ScopeContinuationModel.continuation_trichotomy` (`<`, `=`, `>`) + both directions of
        `scope_continuation_gap_grows`, and
     8) six-rung `LadderFormation` separations.
-/

namespace Becoming

namespace EvaluativeBridge

/-! ## Section 1: Structural Contested-Condition Veto Theorem (Non-Circular) -/

/-- Structural condition-dependence predicate derived solely from `Web.requires`:
    marks `(t, f)` whenever formation `f` requires condition `c` at step `t`, with zero reference
    to any compared course pair `(l_with, l_without)`. -/
def webConditionDependence {Pos F C : Type} (W : Web F C) (c : C) :
    Pos → Nat → F → Prop :=
  fun _ t f => W.requires t f c

/-- **Universal Non-Circular Contested-Condition Veto Theorem:**
    For EVERY `Web F C`, relation `rel`, center map `center`, condition `c`, standpoint `p`, and
    course pair `(l_with, l_without)`:
    1. If `l_without` admits some `f` requiring `c` at step `t` that `l_with` fails to admit, then
       `rungAffected rel center (webConditionDependence W c)` detects the loss (`W.Adds` and
       `¬ W.Retains`).
    2. If any formation `b` is unreached from `center q` and does not require `c` at some `t₀`, then
       `rungAffected` stays strictly weaker than `rungUnrestricted` (`ScopeLt` and `¬ Unrestricted`). -/
theorem webConditionDependence_detects_depletion {Pos F C : Type} (W : Web F C)
    (rel : F → F → Prop) (center : Pos → F) (c : C) (p : Pos)
    (l_with l_without : Nat → C → Nat)
    (hLoss : ∃ t f, W.requires t f c ∧ W.Admits (l_without t) t f ∧ ¬ W.Admits (l_with t) t f) :
    let sig := EvaluativeIndependence.rungAffected rel center (webConditionDependence W c)
    W.Adds sig p l_without l_with ∧
      ¬ W.Retains sig p l_with l_without ∧
      ((∃ q t₀ b, ¬ EvaluativeIndependence.ReachesAlong rel (center q) b ∧
          ¬ W.requires t₀ b c) →
        EvaluativeIndependence.ScopeLt sig EvaluativeIndependence.rungUnrestricted ∧
          ¬ Unrestricted sig) := by
  intro sig
  rcases hLoss with ⟨t, f, hReq, hAdm, hNotAdm⟩
  have hAdds : W.Adds sig p l_without l_with :=
    ⟨t, f, Or.inr hReq, hAdm, hNotAdm⟩
  have hNotRet : ¬ W.Retains sig p l_with l_without :=
    fun retains => retains.not_added hAdds
  refine ⟨hAdds, hNotRet, fun ⟨q, t₀, b, hNotReach, hNotReq⟩ => ?_⟩
  have hSep := EvaluativeIndependence.affected_strictly_weaker_yet_counts_every_dependent
    rel center (webConditionDependence W c) ⟨q, t₀, b, hNotReach, hNotReq⟩
  refine ⟨hSep.1, fun hunr => ?_⟩
  cases hunr (q, t₀, b) with
  | inl hr => exact hNotReach hr
  | inr hreq => exact hNotReq hreq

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

/-- **Clearing Full Six-Rung Scope Witness (Non-Circular Contested-Condition Veto):**
    `l` is `WithheldLevels clearerPart Clearing.web l` (withholding `clearerPart` *preserves*
    `.dweller`, while `Clearing.web.level` including `clearerPart` depletes `.habitat` and loses
    `.dweller` from step `2` on). Instantiates ALL SIX actual rungs (`rungEmpty`..`rungUnrestricted`)
    on `ClearingWithBystander`:
    - **Rungs 0–3:** all retain from `.clearer` on `clearingBystanderWeb` (missing `.dweller` at `t = 2`).
    - **Rung 4:** `rungAffected bystanderRel id (webConditionDependence clearingBystanderWeb .habitat)`
      (derived structurally from `requires`, zero reference to `l`), detects the loss of `.dweller`,
      while staying strictly weaker than `rungUnrestricted` because `.bystander` is unreached and does
      not require `.habitat`.
    - **Rung 5:** universal `StandpointInvariant` → `Unrestricted` detects the loss of `.dweller`
      on BOTH `Clearing.Formation` and `ClearingWithBystander`.
    - **Exact Strict Separations:** `r0 < r1 < r2 < r3 < r5`, `r2 < r4 < r5`, and `r3` vs `r4`
      incomparable on `ClearingWithBystander`. -/
theorem clearing_scope_ladder_witness {l : Nat → Clearing.Place → Nat}
    (without : Clearing.flow.WithheldLevels Clearing.clearerPart Clearing.web l) :
    let r0 := EvaluativeIndependence.rungEmpty
      (Pos := ClearingWithBystander) (F := ClearingWithBystander)
    let r1 := EvaluativeIndependence.rungSelf (Pos := ClearingWithBystander) id
    let r2 := EvaluativeIndependence.rungSustaining bystanderRel (Pos := ClearingWithBystander) id
    let r3 := EvaluativeIndependence.rungHorizon bystanderRel (Pos := ClearingWithBystander) id 1
    let r4 := EvaluativeIndependence.rungAffected bystanderRel (Pos := ClearingWithBystander) id
      (webConditionDependence clearingBystanderWeb Clearing.Place.habitat)
    let r5 := EvaluativeIndependence.rungUnrestricted
      (Pos := ClearingWithBystander) (F := ClearingWithBystander)
    -- Rungs 0..3 all retain from .clearer (including original Clearing Rung 2/3)
    (clearingBystanderWeb.Retains r0 .clearer clearingBystanderWeb.level l ∧
      clearingBystanderWeb.Retains r1 .clearer clearingBystanderWeb.level l ∧
      clearingBystanderWeb.Retains r2 .clearer clearingBystanderWeb.level l ∧
      clearingBystanderWeb.Retains r3 .clearer clearingBystanderWeb.level l ∧
      Clearing.web.Retains (bounded Clearing.dependenceRegion) .clearer Clearing.web.level l ∧
      Clearing.web.Retains (boundedInTime 1) Clearing.Formation.clearer Clearing.web.level l) ∧
    -- Rung 4 (non-circular habitat-dependence veto) detects loss on clearingBystanderWeb yet stays strictly weaker than r5
    (clearingBystanderWeb.Adds r4 .clearer l clearingBystanderWeb.level ∧
      ¬ clearingBystanderWeb.Retains r4 .clearer clearingBystanderWeb.level l ∧
      EvaluativeIndependence.ScopeLt r4 r5 ∧
      ¬ Unrestricted r4) ∧
    -- Rung 5 (StandpointInvariant -> Unrestricted) lifted cleanly onto both Clearing.Formation and ClearingWithBystander
    ((∀ (rel : Clearing.Formation → Clearing.Formation → Prop)
        (center : Clearing.Formation → Clearing.Formation)
        (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
        (∀ g, ∃ q, WithinClosure rel (center q) g) →
        (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
        StandpointInvariant sig →
        Unrestricted sig ∧
          ¬ Clearing.web.Retains sig Clearing.Formation.clearer Clearing.web.level l) ∧
      (∀ (rel : ClearingWithBystander → ClearingWithBystander → Prop)
        (center : ClearingWithBystander → ClearingWithBystander)
        (sig : ClearingWithBystander → Nat → ClearingWithBystander → Prop),
        (∀ g, ∃ q, WithinClosure rel (center q) g) →
        (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
        StandpointInvariant sig →
        Unrestricted sig ∧
          clearingBystanderWeb.Adds sig .clearer l clearingBystanderWeb.level ∧
          ¬ clearingBystanderWeb.Retains sig .clearer clearingBystanderWeb.level l)) ∧
    -- Exact width-2 strict separations on the ClearingWithBystander rungs themselves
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
  have hDwellerReq : clearingBystanderWeb.requires 2 .dweller .habitat := trivial
  have hDwellerLoss : clearingBystanderWeb.Admits (l 2) 2 .dweller ∧
      ¬ clearingBystanderWeb.Admits (clearingBystanderWeb.level 2) 2 .dweller :=
    ⟨Clearing.admitted_without without 2, Clearing.unsupported_with 0⟩
  have hVeto := webConditionDependence_detects_depletion clearingBystanderWeb bystanderRel id
    Clearing.Place.habitat .clearer clearingBystanderWeb.level l
    ⟨2, .dweller, hDwellerReq, hDwellerLoss.1, hDwellerLoss.2⟩
  have hByNotReq : ∀ t, ¬ clearingBystanderWeb.requires t .bystander .habitat :=
    fun _ no => nomatch no
  have hStrictWitness := hVeto.2.2
    ⟨.clearer, 2, .bystander, bystander_unreached_from_clearer, hByNotReq 2⟩
  have hR5Clearing : ∀ (rel : Clearing.Formation → Clearing.Formation → Prop)
      (center : Clearing.Formation → Clearing.Formation)
      (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
      (∀ g, ∃ q, WithinClosure rel (center q) g) →
      (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
      StandpointInvariant sig →
      Unrestricted sig ∧ ¬ Clearing.web.Retains sig Clearing.Formation.clearer Clearing.web.level l := by
    intro rel center sig hCov hPres hInv
    have hunr : Unrestricted sig := unrestricted_of_standpointInvariant hCov hPres hInv
    exact ⟨hunr, (Clearing.clearer_loses_dweller without hunr Clearing.Formation.clearer).2.1⟩
  have hR5Bystander : ∀ (rel : ClearingWithBystander → ClearingWithBystander → Prop)
      (center : ClearingWithBystander → ClearingWithBystander)
      (sig : ClearingWithBystander → Nat → ClearingWithBystander → Prop),
      (∀ g, ∃ q, WithinClosure rel (center q) g) →
      (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
      StandpointInvariant sig →
      Unrestricted sig ∧
        clearingBystanderWeb.Adds sig .clearer l clearingBystanderWeb.level ∧
        ¬ clearingBystanderWeb.Retains sig .clearer clearingBystanderWeb.level l := by
    intro rel center sig hCov hPres hInv
    have hunr : Unrestricted sig := unrestricted_of_standpointInvariant hCov hPres hInv
    have hadds : clearingBystanderWeb.Adds sig .clearer l clearingBystanderWeb.level :=
      ⟨2, .dweller, hunr (.clearer, 2, .dweller), hDwellerLoss.1, hDwellerLoss.2⟩
    exact ⟨hunr, hadds, fun ret => ret.not_added hadds⟩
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
      Or.inr hDwellerReq, dweller_unreached_from_clearer⟩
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
    | inr hreq => exact hByNotReq 0 hreq
  have hNotLe43 : ¬ EvaluativeIndependence.ScopeLe r4 r3 := by
    intro hle
    have h := hle .clearer 2 .dweller (Or.inr hDwellerReq)
    cases h with
    | inl hr => exact dweller_unreached_from_clearer hr
    | inr hle2 => exact Nat.not_succ_le_self 1 hle2
  exact ⟨⟨hRet0, hRet1, hRet2, hRet3, hDisagree.1, hTime.1⟩,
    ⟨hVeto.1, hVeto.2.1, hStrictWitness.1, hStrictWitness.2⟩,
    ⟨hR5Clearing, hR5Bystander⟩,
    ⟨h01, h12, h23, h24, h35, hStrictWitness.1, hNotLe34, hNotLe43⟩⟩

/-! ## Section 3: Spine Synthesis -/

/-- **Evaluative Independence Spine Synthesis (`L1`):**
Exact 1-to-1 synthesis of:
1. `Independent.entails_iff_universal` + `dynamicsLaw_cannot_entail_unrestricted` on `Clearing.balances`,
2. arbitrary-`(T, N, K)` window myopia under `PositiveWeight` + `nat_positive_weight_not_uniformly_window_dominated`,
3. mixed-course `StrictOrder` + `StrictParetoMonotone` reversals + `BothSupported` properties,
4. permutation-invariant + `SwapInvariant` stochastic risk reversals,
5. Specker `TriangleContext` local edge-consistency vs. global-assignment obstruction,
6. non-degenerate two-world coupled blindness (`coupled_obs_only_cannot_save_both_worlds`) +
   shared-`v₀` refinement converse (`refined_obs_admits_coupled_protector`),
7. full 3-way `ScopeContinuationModel.continuation_trichotomy` (`<`, `=`, `>`) + both directions of
   `scope_continuation_gap_grows`, and
8. the six-rung `LadderFormation` separations. -/
theorem evaluative_independence_spine_synthesis :
    (((∀ (dw : Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place)
        (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
        dw.1.Balances dw.2 → Unrestricted sig) ↔
      ∀ sig : Clearing.Formation → Nat → Clearing.Formation → Prop, Unrestricted sig) ∧
      ¬ (∀ (dw : Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place),
        dw.1.Balances dw.2 →
        ∀ sig : Clearing.Formation → Nat → Clearing.Formation → Prop, Unrestricted sig)) ∧
    ((∀ T N K : Nat,
        let w := EvaluativeIndependence.myopicPositiveWeightOf
          (Pos := Clearing.Formation) (F := Clearing.Formation) (K * (N + 1) + 1)
        EvaluativeIndependence.PositiveWeight w ∧
          EvaluativeIndependence.HorizonDominated w T K ∧
          EvaluativeIndependence.WindowDominated w T N K ∧
          ¬ EvaluativeIndependence.NonWindowMyopic w T N K) ∧
      (∀ (p f : Clearing.Formation) (T : Nat)
          (w : Clearing.Formation → Nat → Clearing.Formation → Nat),
        EvaluativeIndependence.PositiveWeight w →
        ¬ EvaluativeIndependence.WindowDominated w T (w p 0 f + 1) 1)) ∧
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
      (EvaluativeIndependence.BothSupported EvaluativeIndependence.courseB ∧
        ¬ EvaluativeIndependence.BothSupported EvaluativeIndependence.courseA)) ∧
    (EvaluativeIndependence.StrictOrder EvaluativeIndependence.ExpectedBetter ∧
      EvaluativeIndependence.StrictOrder EvaluativeIndependence.LexiFloorBetter ∧
      EvaluativeIndependence.SwapInvariant EvaluativeIndependence.ExpectedBetter ∧
      EvaluativeIndependence.SwapInvariant EvaluativeIndependence.LexiFloorBetter ∧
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
      (∀ {V : Type} (v₀ : V) (upd : V → Nat × EvaluativeIndependence.WorldBranch → V) (t : Nat),
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.refinedTwoWorldSystem upd) ⟨0, 1, .worldA⟩ v₀ t).1.downstream = 1 ∧
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.refinedTwoWorldSystem upd) ⟨0, 1, .worldB⟩ v₀ t).1.downstream = 1)) ∧
    ((∀ m : EvaluativeIndependence.ScopeContinuationModel,
        (m.wideContinuation < m.narrowContinuation ↔ m.feedbackSupport < m.downstreamSupport) ∧
        (m.wideContinuation = m.narrowContinuation ↔ m.feedbackSupport = m.downstreamSupport) ∧
        (m.narrowContinuation < m.wideContinuation ↔ m.downstreamSupport < m.feedbackSupport)) ∧
      (∀ m : EvaluativeIndependence.ScopeContinuationModel,
        (m.feedbackSupport < m.downstreamSupport →
          ∀ t, EvaluativeIndependence.cumContinuation m.wideContinuation t + t ≤
            EvaluativeIndependence.cumContinuation m.narrowContinuation t) ∧
        (m.downstreamSupport < m.feedbackSupport →
          ∀ t, EvaluativeIndependence.cumContinuation m.narrowContinuation t + t ≤
            EvaluativeIndependence.cumContinuation m.wideContinuation t))) ∧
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
        (EvaluativeIndependence.rungAffected
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected) ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungHorizon
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter 1)
        EvaluativeIndependence.rungUnrestricted ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungAffected
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected)
        EvaluativeIndependence.rungUnrestricted ∧
      (¬ EvaluativeIndependence.ScopeLe
        (EvaluativeIndependence.rungHorizon
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter 1)
        (EvaluativeIndependence.rungAffected
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected)) ∧
      (¬ EvaluativeIndependence.ScopeLe
        (EvaluativeIndependence.rungAffected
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
    ⟨fun T N K =>
      let h := EvaluativeIndependence.positive_everywhere_yet_arbitrarily_myopic
        (Pos := Clearing.Formation) (F := Clearing.Formation) T N K
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
     fun p f T _ hpos =>
      EvaluativeIndependence.nat_positive_weight_not_uniformly_window_dominated p f T hpos⟩,
    EvaluativeIndependence.mixed_aggregation_reversal_witness,
    EvaluativeIndependence.stochastic_risk_attitude_reversal,
    ⟨EvaluativeIndependence.triangle_each_context_has_local_section,
     EvaluativeIndependence.triangle_no_global_section⟩,
    ⟨fun v₀ policy upd =>
      let h := EvaluativeIndependence.coupled_obs_only_cannot_save_both_worlds v₀ policy upd
      ⟨fun t => ⟨(h.1 t).1, (h.1 t).2.1⟩, h.2⟩,
     fun v₀ upd t =>
      let h := EvaluativeIndependence.refined_obs_admits_coupled_protector v₀ upd t
      ⟨h.1, h.2.2.1⟩⟩,
    ⟨fun m => m.continuation_trichotomy,
     fun m => EvaluativeIndependence.scope_continuation_gap_grows m⟩,
    EvaluativeIndependence.scope_ladder_strict_separations⟩

end EvaluativeBridge

end Becoming
