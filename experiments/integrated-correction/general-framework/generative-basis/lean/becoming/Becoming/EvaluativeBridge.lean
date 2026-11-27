import Becoming.EvaluativeIndependence
import Becoming.Boundaries
import Becoming.Clearing

/-!
# Evaluative Independence Spine Bridge (`Becoming.EvaluativeBridge`)

AI-written (27 November 2026). `L1`, `0`-axiom, `0`-`sorry`, pure-`Init` bridge connecting
`Becoming.EvaluativeIndependence` to `Becoming.Boundaries`, `Becoming.Clearing`, and
`Becoming.Significance` (with `PremiseWitnesses` and `RoutesToC` refactored directly in those
modules below `EvaluativeIndependence`):

1. **Parameter-Free Structural Drawn-Condition Dependence (`webDrawnDependence`, `webDrawnDependence_detects_lost_admission`):**
   - For ANY `Web F C` and center map `center : Pos → F`, `webDrawnDependence W center p t f` marks
     `(p, t, f)` whenever there exists a condition `c : C` both drawn by `center p` at step `t`
     (`W.draws t (center p) c`) and required by `f` at step `t` (`W.requires t f c`) — **without
     reading the compared course pair `(l_with, l_without)` AND without an analyst choosing `c`**.
   - Generic theorem: whenever `l_without` admits some `f` requiring a condition `c` drawn by
     `center p` that `l_with` fails to admit, `rungAffected rel center (webDrawnDependence W center)`
     detects that lost admission (`W.Adds` and `¬ W.Retains`). (This detects lost admission on a
     coupled formation, not why admission failed.) Whenever an unreached formation `b` requires no
     condition drawn by `center q` at `t₀`, `rungAffected` stays strictly weaker than `rungUnrestricted`.
2. **Full Six-Rung Scope Witness on `ClearingWithBystander` (`clearing_scope_ladder_witness`):**
   - Concrete causality in `Clearing`: **withholding** `Clearing.clearerPart` via `l` *preserves*
     `.dweller`, while **including** `Clearing.clearerPart` (`Clearing.web.level`) depletes
     `.habitat` and loses `.dweller` from step `2` on.
   - Instantiates ALL six actual `EvaluativeIndependence.rung*` definitions directly on
     `ClearingWithBystander` and `clearingBystanderWeb`:
     - Rungs 0–3 (`rungEmpty`, `rungSelf id`, `rungSustaining bystanderRel id`,
       `rungHorizon bystanderRel id 1`): all retain from `.clearer`'s standpoint (missing `.dweller`).
     - Rung 4 (`rungAffected bystanderRel id (webDrawnDependence clearingBystanderWeb id)`): derived
       structurally with zero free parameter `c` (`.clearer` draws `.habitat`, `.dweller` requires
       `.habitat`, `.bystander` requires no condition), detects `.dweller` loss, and remains
       `ScopeLt ... rungUnrestricted` and `¬ Unrestricted`.
     - Rung 5 (`unrestricted_of_standpointInvariant` under **all three** hypotheses — center covering,
       boundary sub-true presupposition, and `StandpointInvariant`): yields `Unrestricted` and
       detects `.dweller` loss on both `Clearing.Formation` and `ClearingWithBystander`, plus an
       explicit **non-vacuity witness** showing those three antecedents are jointly satisfiable on both.
   - Proves strict inclusions and `rung3` vs `rung4` incomparability directly on `ClearingWithBystander`.
3. **Selected L1 Spine Synthesis (`evaluative_independence_spine_synthesis`):**
   - Synthesizes selected results pairing non-entailment firewalls and witnesses across regimes:
     1) `Independent.entails_iff_universal` + `dynamicsLaw_cannot_entail_unrestricted` on `Clearing.balances`,
     2) arbitrary-`(T, N, K)` window myopia (`positive_everywhere_yet_arbitrarily_myopic`),
        `nat_positive_weight_not_uniformly_window_dominated`,
        `nat_positive_weight_has_nonempty_nonWindowMyopic` (`1 ≤ K`), `nonWindowMyopic_not_entails`,
        and `nonMyopic_not_entails`,
     3) mixed-course reversals + `aggregation_rule_not_entails_both` +
        `leximinBetter_prefers_bothSupported` + `bothSupported_preference_not_entails`,
     4) `SwapInvariant` stochastic risk reversals + `risk_attitude_not_entails_both`,
     5) Specker `TriangleContext` local sections (`triangle_each_context_has_local_section`),
        pairwise common sections (`triangle_any_two_contexts_have_common_section`), no global assignment
        (`triangle_no_global_section`), `specker_contextual_valuations_not_entails`, and
        `context_indexed_not_entails`,
     6) two-world obs-only blindness (`coupled_obs_only_cannot_save_both_worlds` selecting `upstream`,
        `v_t`, and no common action preserving both worlds) + downstream survival conclusions of `refined_obs_admits_coupled_protector`,
     7) 3-way `ScopeContinuationModel.continuation_trichotomy` (`<`, `=`, `>`) + two-sided
        `scope_continuation_gap_grows`, and
     8) six-rung `LadderFormation` separations (`scope_ladder_strict_separations`).
-/

namespace Becoming

namespace EvaluativeBridge

/-! ## Section 1: Parameter-Free Structural Drawn-Condition Dependence (Non-Circular) -/

/-- Structural condition-dependence predicate derived solely from `Web.draws` and `Web.requires`:
    marks `(p, t, f)` whenever formation `f` at step `t` requires some condition `c` drawn by
    `center p` at step `t` — zero free parameter `c` and zero reference to compared courses. -/
def webDrawnDependence {Pos F C : Type}
    (W : Web F C) (center : Pos → F) : Pos → Nat → F → Prop :=
  fun p t f => ∃ c : C, W.draws t (center p) c ∧ W.requires t f c

/-- **Universal Structural Lost-Admission Detection Theorem:**
    For EVERY `Web F C`, relation `rel`, center map `center`, standpoint `p`, and course pair
    `(l_with, l_without)`:
    1. If `l_without` admits some `f` requiring a condition `c` drawn by `center p` at step `t`
       that `l_with` fails to admit, then `rungAffected rel center (webDrawnDependence W center)`
       detects that lost admission (`W.Adds` and `¬ W.Retains`).
    2. If any formation `b` is unreached from `center q` and requires no condition drawn by
       `center q` at `t₀`, `rungAffected` stays strictly weaker than `rungUnrestricted`. -/
theorem webDrawnDependence_detects_lost_admission {Pos F C : Type}
    (W : Web F C) (rel : F → F → Prop) (center : Pos → F) (p : Pos)
    (l_with l_without : Nat → C → Nat)
    (hLoss : ∃ t f c, W.draws t (center p) c ∧ W.requires t f c ∧
      W.Admits (l_without t) t f ∧ ¬ W.Admits (l_with t) t f) :
    let sig := EvaluativeIndependence.rungAffected rel center (webDrawnDependence W center)
    W.Adds sig p l_without l_with ∧
      ¬ W.Retains sig p l_with l_without ∧
      ((∃ q t₀ b, ¬ EvaluativeIndependence.ReachesAlong rel (center q) b ∧
          ¬ ∃ c, W.draws t₀ (center q) c ∧ W.requires t₀ b c) →
        EvaluativeIndependence.ScopeLt sig EvaluativeIndependence.rungUnrestricted ∧
          ¬ Unrestricted sig) := by
  intro sig
  rcases hLoss with ⟨t, f, c, hDraw, hReq, hAdm, hNotAdm⟩
  have hAdds : W.Adds sig p l_without l_with :=
    ⟨t, f, Or.inr ⟨c, hDraw, hReq⟩, hAdm, hNotAdm⟩
  have hNotRet : ¬ W.Retains sig p l_with l_without :=
    fun retains => retains.not_added hAdds
  refine ⟨hAdds, hNotRet, fun ⟨q, t₀, b, hNotReach, hNotDrawnReq⟩ => ?_⟩
  have hSep := EvaluativeIndependence.affected_strictly_weaker_yet_counts_every_dependent
    rel center (webDrawnDependence W center) ⟨q, t₀, b, hNotReach, hNotDrawnReq⟩
  refine ⟨hSep.1, fun hunr => ?_⟩
  cases hunr (q, t₀, b) with
  | inl hr => exact hNotReach hr
  | inr hdep => exact hNotDrawnReq hdep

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

/-- **Clearing Full Six-Rung Scope Witness (Parameter-Free Structural Veto):**
    `l` is `WithheldLevels clearerPart Clearing.web l` (withholding `clearerPart` *preserves*
    `.dweller`, while `Clearing.web.level` including `clearerPart` depletes `.habitat` and loses
    `.dweller` from step `2` on). Instantiates ALL SIX actual rungs (`rungEmpty`..`rungUnrestricted`)
    on `ClearingWithBystander`:
    - **Rungs 0–3:** all retain from `.clearer` on `clearingBystanderWeb` (missing `.dweller` at `t = 2`).
    - **Rung 4:** `rungAffected bystanderRel id (webDrawnDependence clearingBystanderWeb id)`
      (derived structurally with NO free condition parameter and NO reference to `l`), detects lost
      admission of `.dweller` while staying strictly weaker than `rungUnrestricted` because
      `.bystander` is unreached and requires no condition.
    - **Rung 5:** under **all three** hypotheses (center covering, boundary sub-true presupposition,
      and `StandpointInvariant`), `unrestricted_of_standpointInvariant` yields `Unrestricted` and
      detects the loss of `.dweller` on BOTH `Clearing.Formation` and `ClearingWithBystander`, together
      with an explicit non-vacuity witness showing the three antecedents are jointly satisfiable on both.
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
      (webDrawnDependence clearingBystanderWeb id)
    let r5 := EvaluativeIndependence.rungUnrestricted
      (Pos := ClearingWithBystander) (F := ClearingWithBystander)
    -- Rungs 0..3 all retain from .clearer (including original Clearing Rung 2/3)
    (clearingBystanderWeb.Retains r0 .clearer clearingBystanderWeb.level l ∧
      clearingBystanderWeb.Retains r1 .clearer clearingBystanderWeb.level l ∧
      clearingBystanderWeb.Retains r2 .clearer clearingBystanderWeb.level l ∧
      clearingBystanderWeb.Retains r3 .clearer clearingBystanderWeb.level l ∧
      Clearing.web.Retains (bounded Clearing.dependenceRegion) .clearer Clearing.web.level l ∧
      Clearing.web.Retains (boundedInTime 1) Clearing.Formation.clearer Clearing.web.level l) ∧
    -- Rung 4 (parameter-free webDrawnDependence veto) detects .dweller loss yet stays strictly weaker than r5
    (clearingBystanderWeb.Adds r4 .clearer l clearingBystanderWeb.level ∧
      ¬ clearingBystanderWeb.Retains r4 .clearer clearingBystanderWeb.level l ∧
      EvaluativeIndependence.ScopeLt r4 r5 ∧
      ¬ Unrestricted r4) ∧
    -- Rung 5 (3-premise StandpointInvariant -> Unrestricted) on both Clearing.Formation and ClearingWithBystander + non-vacuity witness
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
          ¬ clearingBystanderWeb.Retains sig .clearer clearingBystanderWeb.level l) ∧
      ((∃ (rel : Clearing.Formation → Clearing.Formation → Prop)
          (center : Clearing.Formation → Clearing.Formation)
          (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
          (∀ g, ∃ q, WithinClosure rel (center q) g) ∧
          (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) ∧
          StandpointInvariant sig) ∧
        (∃ (rel : ClearingWithBystander → ClearingWithBystander → Prop)
          (center : ClearingWithBystander → ClearingWithBystander)
          (sig : ClearingWithBystander → Nat → ClearingWithBystander → Prop),
          (∀ g, ∃ q, WithinClosure rel (center q) g) ∧
          (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) ∧
          StandpointInvariant sig))) ∧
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
  have hClearerDrawHab : clearingBystanderWeb.draws 2 .clearer .habitat := trivial
  have hDwellerReq : clearingBystanderWeb.requires 2 .dweller .habitat := trivial
  have hDwellerLoss : clearingBystanderWeb.Admits (l 2) 2 .dweller ∧
      ¬ clearingBystanderWeb.Admits (clearingBystanderWeb.level 2) 2 .dweller :=
    ⟨Clearing.admitted_without without 2, Clearing.unsupported_with 0⟩
  have hVeto := webDrawnDependence_detects_lost_admission clearingBystanderWeb bystanderRel id
    .clearer clearingBystanderWeb.level l
    ⟨2, .dweller, .habitat, hClearerDrawHab, hDwellerReq, hDwellerLoss.1, hDwellerLoss.2⟩
  have hByNotReq : ∀ t, ¬ ∃ c, clearingBystanderWeb.draws t (id .clearer) c ∧
      clearingBystanderWeb.requires t .bystander c :=
    fun _ ⟨_, _, no⟩ => nomatch no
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
  have hR5SatClearing :
      ∃ (rel : Clearing.Formation → Clearing.Formation → Prop)
        (center : Clearing.Formation → Clearing.Formation)
        (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
        (∀ g, ∃ q, WithinClosure rel (center q) g) ∧
        (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) ∧
        StandpointInvariant sig :=
    ⟨fun _ _ => False, id, EvaluativeIndependence.rungUnrestricted,
      fun g => ⟨g, WithinClosure.refl g⟩,
      fun p => ⟨fun _ => True, Boundary.whole p, fun _ _ _ => trivial⟩,
      fun _ _ _ _ _ => trivial⟩
  have hR5SatBystander :
      ∃ (rel : ClearingWithBystander → ClearingWithBystander → Prop)
        (center : ClearingWithBystander → ClearingWithBystander)
        (sig : ClearingWithBystander → Nat → ClearingWithBystander → Prop),
        (∀ g, ∃ q, WithinClosure rel (center q) g) ∧
        (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) ∧
        StandpointInvariant sig :=
    ⟨fun _ _ => False, id, EvaluativeIndependence.rungUnrestricted,
      fun g => ⟨g, WithinClosure.refl g⟩,
      fun p => ⟨fun _ => True, Boundary.whole p, fun _ _ _ => trivial⟩,
      fun _ _ _ _ _ => trivial⟩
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
      Or.inr ⟨.habitat, hClearerDrawHab, hDwellerReq⟩, dweller_unreached_from_clearer⟩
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
    | inr hdep => exact hByNotReq 0 hdep
  have hNotLe43 : ¬ EvaluativeIndependence.ScopeLe r4 r3 := by
    intro hle
    have h := hle .clearer 2 .dweller (Or.inr ⟨.habitat, hClearerDrawHab, hDwellerReq⟩)
    cases h with
    | inl hr => exact dweller_unreached_from_clearer hr
    | inr hle2 => exact Nat.not_succ_le_self 1 hle2
  exact ⟨⟨hRet0, hRet1, hRet2, hRet3, hDisagree.1, hTime.1⟩,
    ⟨hVeto.1, hVeto.2.1, hStrictWitness.1, hStrictWitness.2⟩,
    ⟨hR5Clearing, hR5Bystander, ⟨hR5SatClearing, hR5SatBystander⟩⟩,
    ⟨h01, h12, h23, h24, h35, hStrictWitness.1, hNotLe34, hNotLe43⟩⟩

/-! ## Section 3: Selected L1 Spine Synthesis -/

/-- **Selected L1 Spine Synthesis (`evaluative_independence_spine_synthesis`):**
Synthesizes selected `L1` results pairing witnesses and non-entailment firewalls across regimes:
1. `Independent.entails_iff_universal` + `dynamicsLaw_cannot_entail_unrestricted` on `Clearing.balances`,
2. arbitrary-`(T, N, K)` window myopia (`positive_everywhere_yet_arbitrarily_myopic`),
   `nat_positive_weight_not_uniformly_window_dominated`,
   `nat_positive_weight_has_nonempty_nonWindowMyopic` for `1 ≤ K`, `nonWindowMyopic_not_entails`, and
   `nonMyopic_not_entails`,
3. mixed-course reversals + `aggregation_rule_not_entails_both` +
   `leximinBetter_prefers_bothSupported` + `bothSupported_preference_not_entails`,
4. `SwapInvariant` stochastic risk reversals + `risk_attitude_not_entails_both`,
5. Specker `TriangleContext` local sections, pairwise common sections, no global assignment,
   `specker_contextual_valuations_not_entails`, and `context_indexed_not_entails`,
6. two-world obs-only blindness (upstream/value orbit agreement and no common action preserving both worlds at step `1`) +
   downstream survival conclusions of `refined_obs_admits_coupled_protector`,
7. 3-way `ScopeContinuationModel.continuation_trichotomy` (`<`, `=`, `>`) + two-sided
   `scope_continuation_gap_grows`, and
8. six-rung `LadderFormation` separations (`scope_ladder_strict_separations`). -/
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
      (∀ (p f : Clearing.Formation) (T K : Nat) (_ : 1 ≤ K)
          (w : Clearing.Formation → Nat → Clearing.Formation → Nat),
        EvaluativeIndependence.PositiveWeight w →
        ¬ EvaluativeIndependence.WindowDominated w T (w p 0 f + 1) K) ∧
      (∀ (_p _f : Clearing.Formation) (T K : Nat) (_ : 1 ≤ K)
          (w : Clearing.Formation → Nat → Clearing.Formation → Nat),
        EvaluativeIndependence.PositiveWeight w →
        ∃ N : Nat, 1 ≤ N ∧ EvaluativeIndependence.NonWindowMyopic w T N K) ∧
      (∀ {D : Type} (law : D → Prop) {d : D} (T N K : Nat), law d →
        (¬ ∀ d' (w : Clearing.Formation → Nat → Clearing.Formation → Nat),
            law d' → EvaluativeIndependence.PositiveWeight w →
            EvaluativeIndependence.NonWindowMyopic w T N K) ∧
        (¬ ∀ d' (w : Clearing.Formation → Nat → Clearing.Formation → Nat),
            law d' → EvaluativeIndependence.PositiveWeight w →
            EvaluativeIndependence.NonMyopic w T K))) ∧
    ((EvaluativeIndependence.MixedCourses
        EvaluativeIndependence.courseA EvaluativeIndependence.courseB ∧
      EvaluativeIndependence.StrictOrder EvaluativeIndependence.UtilitarianBetter ∧
      EvaluativeIndependence.StrictOrder EvaluativeIndependence.LeximinBetter ∧
      EvaluativeIndependence.StrictParetoMonotone EvaluativeIndependence.UtilitarianBetter ∧
      EvaluativeIndependence.StrictParetoMonotone EvaluativeIndependence.LeximinBetter ∧
      EvaluativeIndependence.UtilitarianBetter
        EvaluativeIndependence.courseA EvaluativeIndependence.courseB ∧
      EvaluativeIndependence.LeximinBetter
        EvaluativeIndependence.courseB EvaluativeIndependence.courseA) ∧
      (∀ {D : Type} (law : D → Prop) {d : D}, law d →
        ¬ (∀ d' (ord : EvaluativeIndependence.TwoPartyProfile →
              EvaluativeIndependence.TwoPartyProfile → Prop),
            law d' → EvaluativeIndependence.StrictOrder ord →
            EvaluativeIndependence.StrictParetoMonotone ord →
            ord EvaluativeIndependence.courseA EvaluativeIndependence.courseB) ∧
        ¬ (∀ d' (ord : EvaluativeIndependence.TwoPartyProfile →
              EvaluativeIndependence.TwoPartyProfile → Prop),
            law d' → EvaluativeIndependence.StrictOrder ord →
            EvaluativeIndependence.StrictParetoMonotone ord →
            ord EvaluativeIndependence.courseB EvaluativeIndependence.courseA)) ∧
      ((∀ a b, EvaluativeIndependence.BothSupported b →
          ¬ EvaluativeIndependence.BothSupported a →
          EvaluativeIndependence.LeximinBetter b a) ∧
        ∀ {D : Type} (law : D → Prop) {d : D}, law d →
          ¬ (∀ d' (ord : EvaluativeIndependence.TwoPartyProfile →
                EvaluativeIndependence.TwoPartyProfile → Prop),
              law d' → EvaluativeIndependence.StrictOrder ord →
              EvaluativeIndependence.StrictParetoMonotone ord →
              ∀ a b, EvaluativeIndependence.BothSupported b →
                ¬ EvaluativeIndependence.BothSupported a → ord b a))) ∧
    ((EvaluativeIndependence.StrictOrder EvaluativeIndependence.ExpectedBetter ∧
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
      (∀ {D : Type} (law : D → Prop) {d : D}, law d →
        ¬ (∀ d' (pref : EvaluativeIndependence.TwoOutcomeLottery →
              EvaluativeIndependence.TwoOutcomeLottery → Prop),
            law d' → EvaluativeIndependence.StrictOrder pref →
            EvaluativeIndependence.SwapInvariant pref →
            EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
        ¬ (∀ d' (pref : EvaluativeIndependence.TwoOutcomeLottery →
              EvaluativeIndependence.TwoOutcomeLottery → Prop),
            law d' → EvaluativeIndependence.StrictOrder pref →
            EvaluativeIndependence.SwapInvariant pref →
            EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery))) ∧
    ((∀ c : EvaluativeIndependence.TriangleContext,
        ∃ assign : EvaluativeIndependence.TriVar → Bool,
          EvaluativeIndependence.LocalContextValid c assign) ∧
      (∀ c₁ c₂ : EvaluativeIndependence.TriangleContext,
        ∃ assign : EvaluativeIndependence.TriVar → Bool,
          EvaluativeIndependence.LocalContextValid c₁ assign ∧
            EvaluativeIndependence.LocalContextValid c₂ assign) ∧
      (¬ ∃ g : EvaluativeIndependence.TriVar → Bool,
        EvaluativeIndependence.GlobalSection g) ∧
      (∀ {D : Type} (law : D → Prop) {d : D}, law d →
        (∃ fam, EvaluativeIndependence.LocallyValidFamily fam) ∧
        (∀ fam, EvaluativeIndependence.LocallyValidFamily fam →
          ¬ EvaluativeIndependence.GlobalRealization fam) ∧
        ¬ (∀ d' (fam : EvaluativeIndependence.TriangleContext →
              EvaluativeIndependence.TriVar → Bool),
            law d' → EvaluativeIndependence.LocallyValidFamily fam → fam .c01 .v0 = true) ∧
        ¬ (∀ d' (fam : EvaluativeIndependence.TriangleContext →
              EvaluativeIndependence.TriVar → Bool),
            law d' → EvaluativeIndependence.LocallyValidFamily fam → fam .c01 .v0 = false)) ∧
      (∀ {D : Type} (law : D → Prop) {d : D}, law d →
        ¬ (∀ d' (csig : EvaluativeIndependence.TriangleContext → Nat → Clearing.Formation → Prop),
            law d' → ∀ c t f, csig c t f))) ∧
    ((∀ {V : Type} (v₀ : V) (pol : Nat → V → Bool) (upd : V → Nat → V),
      let initA : EvaluativeIndependence.TwoWorldState := ⟨0, 1, .worldA⟩
      let initB : EvaluativeIndependence.TwoWorldState := ⟨0, 1, .worldB⟩
      (∀ t,
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.twoWorldSystem pol upd) initA v₀ t).1.upstream =
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.twoWorldSystem pol upd) initB v₀ t).1.upstream ∧
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.twoWorldSystem pol upd) initA v₀ t).2 =
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.twoWorldSystem pol upd) initB v₀ t).2) ∧
      ¬ ((EvaluativeIndependence.coupledOrbit
            (EvaluativeIndependence.twoWorldSystem pol upd) initA v₀ 1).1.downstream = 1 ∧
         (EvaluativeIndependence.coupledOrbit
            (EvaluativeIndependence.twoWorldSystem pol upd) initB v₀ 1).1.downstream = 1)) ∧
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
  have hMix := EvaluativeIndependence.mixed_aggregation_reversal_witness
  refine ⟨⟨hIff, hNot⟩,
    ⟨fun T N K =>
      let h := EvaluativeIndependence.positive_everywhere_yet_arbitrarily_myopic
        (Pos := Clearing.Formation) (F := Clearing.Formation) T N K
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
     fun p f T K hK _ hpos =>
      EvaluativeIndependence.nat_positive_weight_not_uniformly_window_dominated p f T K hK hpos,
     fun p f T K hK _ hpos =>
      EvaluativeIndependence.nat_positive_weight_has_nonempty_nonWindowMyopic p f T K hK hpos,
     fun {_} _ {_} T N K holds =>
      ⟨EvaluativeIndependence.nonWindowMyopic_not_entails holds T N K,
       EvaluativeIndependence.nonMyopic_not_entails holds T K⟩⟩,
    ⟨⟨hMix.1, hMix.2.1, hMix.2.2.1, hMix.2.2.2.1, hMix.2.2.2.2.1,
        hMix.2.2.2.2.2.1, hMix.2.2.2.2.2.2.1⟩,
     fun {_} _ {_} holds => EvaluativeIndependence.aggregation_rule_not_entails_both holds,
     ⟨fun a b hb ha => EvaluativeIndependence.leximinBetter_prefers_bothSupported a b hb ha,
      fun {_} _ {_} holds => (EvaluativeIndependence.bothSupported_preference_not_entails holds).2⟩⟩,
    ⟨EvaluativeIndependence.stochastic_risk_attitude_reversal,
     fun {_} _ {_} holds => EvaluativeIndependence.risk_attitude_not_entails_both holds⟩,
    ⟨EvaluativeIndependence.triangle_each_context_has_local_section,
     EvaluativeIndependence.triangle_any_two_contexts_have_common_section,
     EvaluativeIndependence.triangle_no_global_section,
     fun {_} _ {_} holds => EvaluativeIndependence.specker_contextual_valuations_not_entails holds,
     fun {_} _ {_} holds => EvaluativeIndependence.context_indexed_not_entails holds Clearing.Formation.source⟩,
    ⟨fun v₀ pol upd =>
      let h := EvaluativeIndependence.coupled_obs_only_cannot_save_both_worlds v₀ pol upd
      ⟨fun t => ⟨(h.1 t).1, (h.1 t).2.1⟩, h.2⟩,
     fun v₀ upd t =>
      let h := EvaluativeIndependence.refined_obs_admits_coupled_protector v₀ upd t
      ⟨h.1, h.2.2.1⟩⟩,
    ⟨fun m => m.continuation_trichotomy,
     fun m => EvaluativeIndependence.scope_continuation_gap_grows m⟩,
    EvaluativeIndependence.scope_ladder_strict_separations⟩

end EvaluativeBridge

end Becoming
