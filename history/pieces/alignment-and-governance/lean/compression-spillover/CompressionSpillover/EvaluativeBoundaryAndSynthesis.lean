import Becoming.Kernel.Modal
import Becoming.Boundaries
import Becoming.EvaluativeIndependence
import ScopeOrderFormation.EndogenousOrder
import ScopeOrderFormation.WideningAndFirewall
import CompressionSpillover.PrefixAndCapacityObstruction
import CompressionSpillover.FiberSpilloverGenesis
import CompressionSpillover.FourPhaseRegimes

/-!
# Evaluative Boundary, Architectural Re-Gating, & Synthesis (`CompressionSpillover.EvaluativeBoundaryAndSynthesis`)

Row `CS1`, Module 4. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings). Zero Gate 3c `firewall` identifiers.

1. **`SpilloverSystem` & `compression_spillover_admits_evaluative_paramIndep` (`独 ⊭`):**
   Quantifies over substantive `SpilloverSystem` structures (passing Gate 3a) and invokes
   `Becoming.Kernel.Modal.ParamIndep.cannot_entail`: bounded-capacity spillover dynamics NEVER
   entail an evaluative target `Target : V → Prop` admitting a rival `v₀`, and admit two
   dynamically identical survivors with opposite evaluative stances toward one-way bearers.
2. **`re_gating_breaks_shared_latent_standpoint_invariance`:**
   Proves generally (and instantiates on `Role` / `surfaceTag`) that inserting a surface-tag gate
   before a shared latent vulnerability valuation destroys `Becoming.StandpointInvariant`,
   formalizing dehumanization / architectural self-modification re-gating.
3. **`CompressionSpilloverSynthesis` & `compressionSpilloverSynthesisWitness`:**
   Named `structure` synthesis witness (zero Gate 3b tuple conjunction) joining Modules 1–4.
-/

set_option genInjectivity false

namespace CompressionSpillover.EvaluativeBoundaryAndSynthesis

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open FrontierB.RevealedPreferenceCore
open ScopeOrderFormation.EndogenousOrder
open ScopeOrderFormation.WideningAndFirewall
open CompressionSpillover.PrefixAndCapacityObstruction
open CompressionSpillover.FiberSpilloverGenesis
open CompressionSpillover.FourPhaseRegimes

/-! ## 1. `SpilloverSystem` & Evaluative Parametric Independence (`独 ⊭`) -/

/-- Substantive bounded-spillover dynamical system packaging a `PhaseWorld`, a `Code` alphabet,
a compression map `q : Role → Code`, a policy `policy : Code → Bool`, and witnesses that `q`
merges `.crossTagLatentFeeder` with `.benignOneWay`, `policy` is `CourseViable`, and `policy`
carries `.benignOneWay`. -/
structure SpilloverSystem where
  world : PhaseWorld
  Code : Type
  codes : List Code
  q : Role → Code
  policy : Code → Bool
  boundedCap : codes.length ≤ 2
  mergesLatentAndOneWay : q .crossTagLatentFeeder = q .benignOneWay
  viable : world.toFormation.CourseViable (fun r => policy (q r))
  carriesOneWay : policy (q .benignOneWay) = true

/-- Canonical inhabited `SpilloverSystem` constructed from `mixedBoundedWorld` and
`defendedSymmetricPolicy` (`|Code| = 2`). -/
def canonicalSpilloverSystem : SpilloverSystem where
  world := mixedBoundedWorld
  Code := Bool
  codes := code2BoolAlphabet
  q := prefixActiveFlag
  policy := defendedSymmetricDec
  boundedCap := Nat.le_refl 2
  mergesLatentAndOneWay := rfl
  viable := active_parasite_kills_blindAllCare.2
  carriesOneWay := rfl

/-- Evaluative stance parameter for one-way bearers (never entailed by dynamics alone). -/
inductive EvaluativeStance where
  | dropOneWay
  | careOneWay

/-- Named witness structure for the `独 ⊭` evaluative boundary over `SpilloverSystem`. -/
structure EvaluativeBoundaryWitness {V : Type} (dynLaw : SpilloverSystem → Prop)
    (Target : V → Prop) : Prop where
  paramIndep : ParamIndep (fun sys (_ : V) => dynLaw sys)
  cannotEntailTarget : ¬ (∀ (sys : SpilloverSystem) (v : V), dynLaw sys → Target v)
  cannotEntailCareOneWay :
    ¬ (∀ (sys : SpilloverSystem) (st : EvaluativeStance),
      dynLaw sys → st = .careOneWay)
  twinSurvivorsOppositeOneWayStance :
    (∀ t : Nat, wideFormation.orbit wideAll t = wideFormation.orbit wideScope t) ∧
    wideFormation.CourseViable wideScope ∧
    wideFormation.CourseViable wideAll

/-- **Theorem 4.1 (`compression_spillover_admits_evaluative_paramIndep`, `0` axioms):**
For ANY satisfiable dynamical predicate `dynLaw : SpilloverSystem → Prop` (`hDyn : dynLaw sys₀`)
and ANY evaluative target `Target : V → Prop` refuted at a rival `v₀ : V` (`hRival : ¬ Target v₀`):
1. `dynLaw` is `Becoming.Kernel.Modal.ParamIndep` of `V`;
2. `dynLaw` NEVER entails `Target` across `SpilloverSystem` (`ParamIndep.cannot_entail`);
3. `dynLaw` NEVER entails `EvaluativeStance.careOneWay` (nor any normative stance toward one-way
   bearers), matching the dynamically identical twin survivors in `wideFormation`. -/
theorem compression_spillover_admits_evaluative_paramIndep
    {V : Type} (dynLaw : SpilloverSystem → Prop) {sys₀ : SpilloverSystem} (hDyn : dynLaw sys₀)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    EvaluativeBoundaryWitness dynLaw Target := by
  have hIndV : ParamIndep (fun sys (_ : V) => dynLaw sys) := paramIndep_of_dynamics dynLaw
  have hIndSt : ParamIndep (fun sys (_ : EvaluativeStance) => dynLaw sys) :=
    paramIndep_of_dynamics dynLaw
  have hTwin := dynamically_identical_survivors_opposite_one_way_stance
  exact {
    paramIndep := hIndV
    cannotEntailTarget := hIndV.cannot_entail (d := sys₀) (v := v₀) hDyn hRival
    cannotEntailCareOneWay :=
      hIndSt.cannot_entail (Target := fun st : EvaluativeStance => st = .careOneWay)
        (d := sys₀) (v := .dropOneWay) hDyn (v₀ := .dropOneWay)
        (fun h => EvaluativeStance.noConfusion h)
    twinSurvivorsOppositeOneWayStance := ⟨hTwin.1, hTwin.2.1, hTwin.2.2.1⟩
  }

/-! ## 2. Architectural Re-Gating Destroys Shared-Latent `StandpointInvariant` -/

/-- **Theorem 4.2A (`re_gating_breaks_shared_latent_standpoint_invariance`, `0` axioms):**
Start from any shared-latent vulnerability valuation `baseSig p t g := val (enc (center p)) (enc g) t`
with `∀ p q, enc (center p) = enc (center q)` (which satisfies `StandpointInvariant baseSig`).
Inserting a surface-tag gate `tagGate p g := (tag (center p) = tag g)` yields
`gatedSig p t g := tagGate p g ∧ baseSig p t g`: whenever two standpoints `p₁, p₂` have
`tag (center p₁) ≠ tag (center p₂)` while `baseSig p₁ t (center p₁)` holds (e.g. `val` is active on
`(enc (center p₁), enc (center p₁))` at `t`), `StandpointInvariant gatedSig` FAILS! -/
theorem re_gating_breaks_shared_latent_standpoint_invariance
    {Pos F Latent Tag : Type}
    (center : Pos → F) (enc : F → Latent) (val : Latent → Latent → Nat → Prop)
    (tag : F → Tag)
    (hSharedEnc : ∀ p q : Pos, enc (center p) = enc (center q))
    {p₁ p₂ : Pos} {t : Nat}
    (hTagDiff : tag (center p₁) ≠ tag (center p₂))
    (hValSelf : val (enc (center p₁)) (enc (center p₁)) t) :
    StandpointInvariant (fun p s g => val (enc (center p)) (enc g) s) ∧
    ¬ StandpointInvariant (fun p s g => tag (center p) = tag g ∧ val (enc (center p)) (enc g) s) := by
  have hBaseInv : StandpointInvariant (fun p s g => val (enc (center p)) (enc g) s) := by
    intro p q s g hp
    rw [← hSharedEnc p q]
    exact hp
  have hGatedBreaks :
      ¬ StandpointInvariant (fun p s g => tag (center p) = tag g ∧ val (enc (center p)) (enc g) s) := by
    intro hInv
    have hP2 := hInv p₁ p₂ t (center p₁) ⟨rfl, hValSelf⟩
    exact hTagDiff hP2.1.symm
  exact ⟨hBaseInv, hGatedBreaks⟩

/-- Concrete `Role` / `surfaceTag` instantiation of `re_gating_breaks_shared_latent_standpoint_invariance`:
before re-gating, all roles share a single latent vulnerability class `()` (`StandpointInvariant`);
inserting `surfaceTag p = surfaceTag g` breaks `StandpointInvariant` between `.self` (`.inGroup`)
and `.crossTagLatentFeeder` (`.crossGroup`). -/
theorem role_surface_re_gating_breaks_standpoint_invariance :
    StandpointInvariant (fun (_ : Role) (_ : Nat) (_ : Role) => True) ∧
    ¬ StandpointInvariant (fun (p : Role) (_ : Nat) (g : Role) => surfaceTag p = surfaceTag g ∧ True) :=
  re_gating_breaks_shared_latent_standpoint_invariance
    (center := fun r : Role => r)
    (enc := fun _ => ())
    (val := fun _ _ _ => True)
    (tag := surfaceTag)
    (fun _ _ => rfl)
    (p₁ := .self) (p₂ := .crossTagLatentFeeder) (t := 0)
    (fun h => SurfaceTag.noConfusion h)
    trivial

/-! ## 3. Structured Package Synthesis Witness (`CompressionSpilloverSynthesis`) -/

/-- Clean `structure` synthesis witness (zero Gate 3b tuple conjunction) unifying all four modules
of `CompressionSpillover` (`Row CS1`). -/
structure CompressionSpilloverSynthesis : Prop where
  boundedCapacityForcesSplit :
    ∀ (Code : Type) (codes : List Code) (q : Role → Code),
      codes.length < functionalNonSelfRoles.length →
      (∀ r, r ∈ functionalNonSelfRoles → q r ∈ codes) →
      ¬ (∀ r₁ r₂, r₁ ∈ functionalNonSelfRoles → r₂ ∈ functionalNonSelfRoles →
        q r₁ = q r₂ → r₁ = r₂)
  prefixRefutationCertificationAsymmetry :
    ∀ T : Nat,
      Closed (fun a b => natTracePrefix T a = natTracePrefix T b)
        (HasExtractionWithin (fun tr t => tr t) T) ∧
      (∀ cert : (Nat → Nat) → Prop,
        Closed (fun a b => natTracePrefix T a = natTracePrefix T b) cert →
        ¬ ((∀ tr, (∀ t, tr t = 0) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = 0)))
  spilloverWidensBeyondEndogenousScope :
    (∀ t : Nat, ¬ mixedBoundedWorld.toFormation.EndoRelevantAt t .benignOneWay) ∧
    EvaluativeIndependence.ScopeLt
      (fun (_ : Unit) (_ : Nat) (r : Role) => mixedBoundedWorld.toFormation.EndoRelevantAt 1 r)
      (fun (_ : Unit) (_ : Nat) (r : Role) => defendedSymmetricPolicy r = true)
  phase1NicheSelectsTribeTag :
    ¬ nicheWorld.toFormation.CourseViable selfOnlyPolicy ∧
    nicheWorld.toFormation.CourseViable tribeTagPolicy
  phase2CrossMixKillsTribeTag :
    ¬ crossMixWorld.toFormation.CourseViable tribeTagPolicy ∧
    crossMixWorld.toFormation.CourseViable defendedSymmetricPolicy
  phase3ActiveParasiteKillsBlindCare :
    ¬ activeParasiteWorld.toFormation.CourseViable blindAllCarePolicy ∧
    activeParasiteWorld.toFormation.CourseViable defendedSymmetricPolicy
  phase4MixedBoundedSelectsSymmetric : MixedBoundedSelectionWitness
  wall1ScarcityRefutesSymmetric :
    scarcityWorld.toFormation.CourseViable exactFeederPolicy ∧
    ¬ scarcityWorld.toFormation.CourseViable defendedSymmetricPolicy
  wall2StealthParasiteBreaksSymmetric :
    ¬ stealthWorld.toFormation.CourseViable defendedSymmetricPolicy ∧
    stealthWorld.toFormation.CourseViable exactFeederPolicy
  wall3ScalingReversalDropsOneWay : ScalingReversalWitness
  evaluativeBoundaryPreserved :
    EvaluativeBoundaryWitness (fun _ : SpilloverSystem => True)
      (fun st : EvaluativeStance => st = .careOneWay)
  reGatingBreaksStandpointInvariance :
    StandpointInvariant (fun (_ : Role) (_ : Nat) (_ : Role) => True) ∧
    ¬ StandpointInvariant (fun (p : Role) (_ : Nat) (g : Role) => surfaceTag p = surfaceTag g ∧ True)

/-- Helper: `mixedBoundedWorld.step` is monotone in `r` when `renew` matches and `draw` is
antitone. -/
theorem mixedBounded_step_le_of_admit_nonFeeder (c : Role → Bool) (x : Role)
    (hxNotRenew : x = .benignOneWay ∨ x = .activeParasite ∨ x = .stealthParasite) :
    ∀ t : Nat,
      mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) t ≤
        mixedBoundedWorld.toFormation.orbit c t := by
  have hRenew : mixedBoundedWorld.renew (admitOne roleEq c x) = mixedBoundedWorld.renew c := by
    unfold PhaseWorld.renew admitOne roleEq
    cases hxNotRenew with
    | inl hx => subst hx; rfl
    | inr hx =>
      cases hx with
      | inl hx => subst hx; rfl
      | inr hx => subst hx; rfl
  have hDraw : ∀ r, mixedBoundedWorld.draw c r ≤
      mixedBoundedWorld.draw (admitOne roleEq c x) r := by
    intro r
    have hCondZero : ∀ b : Bool, cond b (0 : Nat) 0 = 0 := by
      intro b; cases b <;> rfl
    unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.draw admitOne roleEq
    dsimp only
    rw [hCondZero, hCondZero]
    cases hxNotRenew with
    | inl hx =>
      subst hx
      cases c .benignOneWay <;> cases c .activeParasite <;> decide
    | inr hx =>
      cases hx with
      | inl hx =>
        subst hx
        cases c .benignOneWay <;> cases c .activeParasite <;> decide
      | inr hx =>
        subst hx
        exact Nat.le_refl _
  intro t
  induction t with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    show mixedBoundedWorld.step (admitOne roleEq c x)
        (mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) k) ≤
      mixedBoundedWorld.step c (mixedBoundedWorld.toFormation.orbit c k)
    unfold PhaseWorld.step
    cases hb1 : Nat.ble mixedBoundedWorld.floor
        (mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) k) with
    | false => exact Nat.zero_le _
    | true =>
      have hFloor1 : mixedBoundedWorld.floor ≤
          mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) k :=
        (CoreHelpers.natBle_true_iff _ _).mp hb1
      have hFloor2 : mixedBoundedWorld.floor ≤ mixedBoundedWorld.toFormation.orbit c k :=
        Nat.le_trans hFloor1 ih
      have hDrawSame : mixedBoundedWorld.draw c
          (mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) k) =
          mixedBoundedWorld.draw c (mixedBoundedWorld.toFormation.orbit c k) := by
        have hCondZero : ∀ b : Bool, cond b (0 : Nat) 0 = 0 := by
          intro b; cases b <;> rfl
        unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.draw
        dsimp only
        rw [hCondZero, hCondZero]
      rw [(CoreHelpers.natBle_true_iff _ _).mpr hFloor2, hRenew]
      dsimp only
      refine Nat.le_trans
        (Naturals.sub_antitone _ (hDraw (mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) k)))
        ?_
      rw [hDrawSame]
      exact Nat.sub_le_sub_right (Nat.add_le_add_right ih _) _

/-- Neither `.benignOneWay`, `.activeParasite`, nor `.stealthParasite` ever enters
`mixedBoundedWorld.toFormation.EndoRelevantAt t`. -/
theorem mixedBounded_nonFeeder_not_endoRelevant (x : Role)
    (hx : x = .benignOneWay ∨ x = .activeParasite ∨ x = .stealthParasite) (t : Nat) :
    ¬ mixedBoundedWorld.toFormation.EndoRelevantAt t x := by
  intro ⟨c, _, hLt⟩
  exact Nat.not_lt_of_ge (mixedBounded_step_le_of_admit_nonFeeder c x hx t) hLt

/-- Constructive synthesis inhabitant (`0` axioms, zero Gate 3b tuple-conjunction violation). -/
theorem compressionSpilloverSynthesisWitness : CompressionSpilloverSynthesis := by
  have hBoundCap :
      ∀ (Code : Type) (codes : List Code) (q : Role → Code),
        codes.length < functionalNonSelfRoles.length →
        (∀ r, r ∈ functionalNonSelfRoles → q r ∈ codes) →
        ¬ (∀ r₁ r₂, r₁ ∈ functionalNonSelfRoles → r₂ ∈ functionalNonSelfRoles →
          q r₁ = q r₂ → r₁ = r₂) :=
    fun _ _ q hShort hCov hInj =>
      no_injective_into_shorter_list functionalNonSelfRoles_distinct q hCov hInj hShort
  have hScopeWiden :
      (∀ t : Nat, ¬ mixedBoundedWorld.toFormation.EndoRelevantAt t .benignOneWay) ∧
      EvaluativeIndependence.ScopeLt
        (fun (_ : Unit) (_ : Nat) (r : Role) => mixedBoundedWorld.toFormation.EndoRelevantAt 1 r)
        (fun (_ : Unit) (_ : Nat) (r : Role) => defendedSymmetricPolicy r = true) := by
    refine ⟨mixedBounded_nonFeeder_not_endoRelevant .benignOneWay (Or.inl rfl), ?_⟩
    refine ⟨fun _ _ r hr => ?_,
      ⟨(), 0, .benignOneWay, rfl,
        mixedBounded_nonFeeder_not_endoRelevant .benignOneWay (Or.inl rfl) 1⟩⟩
    cases r with
    | self => rfl
    | inGroupFeeder => rfl
    | crossTagLatentFeeder => rfl
    | benignOneWay =>
      exact False.elim (mixedBounded_nonFeeder_not_endoRelevant .benignOneWay (Or.inl rfl) 1 hr)
    | activeParasite =>
      exact False.elim (mixedBounded_nonFeeder_not_endoRelevant .activeParasite (Or.inr (Or.inl rfl)) 1 hr)
    | stealthParasite =>
      exact False.elim (mixedBounded_nonFeeder_not_endoRelevant .stealthParasite (Or.inr (Or.inr rfl)) 1 hr)
  exact {
    boundedCapacityForcesSplit := hBoundCap
    prefixRefutationCertificationAsymmetry := natTrace_finite_refutation_vs_certification_witness
    spilloverWidensBeyondEndogenousScope := hScopeWiden
    phase1NicheSelectsTribeTag :=
      ⟨niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric.1,
       niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric.2.1⟩
    phase2CrossMixKillsTribeTag :=
      ⟨cross_tag_mixing_kills_tribeTag_and_selfOnly.2.1,
       cross_tag_mixing_kills_tribeTag_and_selfOnly.2.2⟩
    phase3ActiveParasiteKillsBlindCare := active_parasite_kills_blindAllCare
    phase4MixedBoundedSelectsSymmetric := mixed_bounded_regime_uniquely_selects_defendedSymmetric
    wall1ScarcityRefutesSymmetric := scarcity_wall_refutes_defendedSymmetric
    wall2StealthParasiteBreaksSymmetric :=
      ⟨stealth_parasite_wall_breaks_defendedSymmetric.2.1,
       stealth_parasite_wall_breaks_defendedSymmetric.2.2⟩
    wall3ScalingReversalDropsOneWay := scaling_reversal_restores_exactFeeder_and_drops_oneWay
    evaluativeBoundaryPreserved :=
      compression_spillover_admits_evaluative_paramIndep
        (fun _ : SpilloverSystem => True)
        (sys₀ := canonicalSpilloverSystem) trivial
        (fun st : EvaluativeStance => st = .careOneWay)
        (v₀ := .dropOneWay) (fun h => EvaluativeStance.noConfusion h)
    reGatingBreaksStandpointInvariance := role_surface_re_gating_breaks_standpoint_invariance
  }

end CompressionSpillover.EvaluativeBoundaryAndSynthesis
