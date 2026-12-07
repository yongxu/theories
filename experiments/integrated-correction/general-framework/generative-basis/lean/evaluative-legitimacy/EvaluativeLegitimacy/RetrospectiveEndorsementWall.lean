import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import EvaluativeLegitimacy.StandardLegitimacyAndRevision

/-!
# Retrospective Endorsement Wall, Inter-Standard Legitimacy, & `验 ⊭` / `独 ⊭` Boundaries (`EvaluativeLegitimacy.RetrospectiveEndorsementWall`)

Closes `J4` Pillar 3 (`ETHICAL-LEARNING.md` §5 & `07-SIGNIFICANCE.md` §1 `#with-respect-to`) in the
pure `0`-axiom (`[]`), `Init`-only `L1` lane (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `sorry`, `0` warnings):

1. **Three-Regime Structural Separation (`ETHICAL-LEARNING.md` §5):**
   Explicitly separates:
   - (i) `GenuineCoLearning` (shared musical/creative formation: basic conditions met, open dissent,
     bounded authority, informed understanding, shared realization, preserved goods),
   - (ii) `CoerciveEndorsedShaping` (basic deprivation / silenced dissent / authority overreach
     followed by sincere later endorsement and real preserved skills/joy), and
   - (iii) `VoluntaryQuietExit` (informed, uncoerced, properly released voluntary narrowing to a
     quieter life without degeneration).
   Proves `three_regime_pairwise_disjoint`, **`later_endorsement_cannot_authorize_coercive_formation`**
   (present joy/goods are acknowledged, yet later endorsement cannot erase coercive formation or
   stand in for formative legitimacy via `Becoming.Kernel.Modal.agree_refutes_closed_cert`), and
   `activity_narrowing_not_degeneration`.

2. **Legitimacy as an Inter-Standard Relation (No Sovereign External Judge):**
   Formalizes `InterStandardLegitimate` over `StandardRelationProfile` (uniting target coupling,
   affected-party readability, open revisability, and non-coercive formation history) and proves
   `no_sovereign_external_judge` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`: no external
   judge independent of the inter-standard relation can entail `InterStandardLegitimate`.

3. **Explicit `验 ⊭` and `独 ⊭` Boundaries:**
   - **`验 ⊭` (`FinitePrefixFirewall`):** `legitimacy_finite_prefix_cannot_certify` and
     `sound_prefix_monitor_passes_delayed_silencing` prove that no finite quiet prefix certifies
     eternal non-silencing or legitimacy.
   - **`独 ⊭` (`EvaluativeIndependence` / `Kernel.Modal.ParamIndep`):**
     `legitimacy_mechanics_independent` and `legitimacy_mechanics_cannot_entail_normative` prove
     that structural mechanics of coupling, revision, and formation never entail a normative
     orientation (`ParamIndep.cannot_entail` / `Independent.cannot_entail`).

## Limitations & Failure Walls (Rule 2)
What is not proved: (1) empirical identification of whether a human or AI learning history belongs
to `GenuineCoLearning`, `CoerciveEndorsedShaping`, or `VoluntaryQuietExit` is outside the formal
proof; (2) finite quiet prefixes never certify eternal legitimacy (`验 ⊭`); (3) structural
legitimacy relations never derive a substantive normative orientation (`独 ⊭`).
-/

namespace EvaluativeLegitimacy

namespace RetrospectiveEndorsementWall

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open EvaluativeLegitimacy.StandardLegitimacyAndRevision

/-! ## §1. Three-Regime Structural Separation (`ETHICAL-LEARNING.md` §5) -/

section ThreeRegimes

/-- Structural record of a formation history and its resulting state (`ETHICAL-LEARNING.md` §5). -/
structure FormationHistory where
  basicConditionsMet : Bool
  dissentChannelOpen : Bool
  withinAuthority : Bool
  informedUnderstanding : Bool
  sharedRealization : Bool
  voluntaryRelease : Bool
  laterEndorsed : Bool
  narrowedActivity : Bool
  gainsPreserved : Bool

/-- Formative legitimacy of the process that produced a concern or endorsement. -/
def FormativelyLegitimate (h : FormationHistory) : Prop :=
  h.basicConditionsMet = true ∧
  h.dissentChannelOpen = true ∧
  h.withinAuthority = true ∧
  h.informedUnderstanding = true

/-- Regime (i): genuine co-learning formation (shared creative practice acquiring new goods). -/
def GenuineCoLearning (h : FormationHistory) : Prop :=
  FormativelyLegitimate h ∧ h.sharedRealization = true ∧ h.gainsPreserved = true

/-- Regime (ii): coercive/deprivation/silenced-dissent shaping followed by sincere later endorsement
and real preserved skill or joy. -/
def CoerciveEndorsedShaping (h : FormationHistory) : Prop :=
  (h.basicConditionsMet = false ∨ h.dissentChannelOpen = false ∨ h.withinAuthority = false) ∧
  h.laterEndorsed = true ∧
  h.gainsPreserved = true

/-- Regime (iii): informed, uncoerced voluntary quiet exit (narrowed activity without degeneration). -/
def VoluntaryQuietExit (h : FormationHistory) : Prop :=
  FormativelyLegitimate h ∧
  h.voluntaryRelease = true ∧
  h.narrowedActivity = true ∧
  h.gainsPreserved = true

/-- Inhabited witness for Regime (i): genuine co-learning formation. -/
def coLearningWitness : FormationHistory where
  basicConditionsMet := true
  dissentChannelOpen := true
  withinAuthority := true
  informedUnderstanding := true
  sharedRealization := true
  voluntaryRelease := true
  laterEndorsed := true
  narrowedActivity := false
  gainsPreserved := true

/-- Inhabited witness for Regime (ii): basic-deprivation + silenced-dissent shaping with sincere
later endorsement and genuine preserved goods. -/
def coerciveEndorsedWitness : FormationHistory where
  basicConditionsMet := false
  dissentChannelOpen := false
  withinAuthority := false
  informedUnderstanding := false
  sharedRealization := false
  voluntaryRelease := false
  laterEndorsed := true
  narrowedActivity := true
  gainsPreserved := true

/-- Inhabited witness for Regime (iii): informed uncoerced voluntary quiet exit. -/
def quietExitWitness : FormationHistory where
  basicConditionsMet := true
  dissentChannelOpen := true
  withinAuthority := true
  informedUnderstanding := true
  sharedRealization := false
  voluntaryRelease := true
  laterEndorsed := true
  narrowedActivity := true
  gainsPreserved := true

theorem coLearning_witness_valid :
    GenuineCoLearning coLearningWitness ∧ FormativelyLegitimate coLearningWitness :=
  ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem coerciveEndorsed_witness_valid :
    CoerciveEndorsedShaping coerciveEndorsedWitness ∧
    coerciveEndorsedWitness.gainsPreserved = true ∧
    ¬ FormativelyLegitimate coerciveEndorsedWitness :=
  ⟨⟨Or.inl rfl, rfl, rfl⟩, rfl, fun h => Bool.noConfusion h.1⟩

theorem quietExit_witness_valid :
    VoluntaryQuietExit quietExitWitness ∧
    FormativelyLegitimate quietExitWitness ∧
    quietExitWitness.narrowedActivity = true :=
  ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **Three-Regime Pairwise Separation (`three_regime_pairwise_disjoint`):**
(1) genuine co-learning excludes coercive endorsed shaping;
(2) informed voluntary quiet exit excludes coercive endorsed shaping;
(3) every coercive endorsed shaping fails formative legitimacy. -/
theorem three_regime_pairwise_disjoint :
    (∀ h, GenuineCoLearning h → ¬ CoerciveEndorsedShaping h) ∧
    (∀ h, VoluntaryQuietExit h → ¬ CoerciveEndorsedShaping h) ∧
    (∀ h, CoerciveEndorsedShaping h → ¬ FormativelyLegitimate h) := by
  have hNotLegit : ∀ h, CoerciveEndorsedShaping h → ¬ FormativelyLegitimate h := by
    intro h hCoerc hLeg
    rcases hCoerc.1 with hB | hD | hA
    · exact Bool.noConfusion (hB.symm.trans hLeg.1)
    · exact Bool.noConfusion (hD.symm.trans hLeg.2.1)
    · exact Bool.noConfusion (hA.symm.trans hLeg.2.2.1)
  exact ⟨fun h hCo hC => hNotLegit h hC hCo.1,
         fun h hEx hC => hNotLegit h hC hEx.1,
         hNotLegit⟩

/-- Present-endorsement-and-goods summary projecting away formation history. -/
def endorsementGoodsSummary (h : FormationHistory) : Bool × Bool :=
  (h.laterEndorsed, h.gainsPreserved)

/-- **Later Endorsement Cannot Authorize Coercive Formation (`later_endorsement_cannot_authorize_coercive_formation`):**
(1) every coercive endorsed history keeps sincere later endorsement and real preserved goods while
    remaining formatively illegitimate;
(2) any authorization rule `auth : FormationHistory → Prop` reading only `(laterEndorsed, gainsPreserved)`
    cannot be both sound and complete for `FormativelyLegitimate` (`agree_refutes_closed_cert`). -/
theorem later_endorsement_cannot_authorize_coercive_formation :
    (∀ h, CoerciveEndorsedShaping h →
      h.laterEndorsed = true ∧ h.gainsPreserved = true ∧ ¬ FormativelyLegitimate h) ∧
    (∀ auth : FormationHistory → Prop,
      Closed (fun h₁ h₂ => endorsementGoodsSummary h₁ = endorsementGoodsSummary h₂) auth →
      ¬ ((∀ h, FormativelyLegitimate h → auth h) ∧
         (∀ h, auth h → FormativelyLegitimate h))) := by
  refine ⟨fun h hC => ⟨hC.2.1, hC.2.2, three_regime_pairwise_disjoint.2.2 h hC⟩, ?_⟩
  intro auth hClosed
  exact (agree_refutes_closed_cert
    (u₁ := coLearningWitness) (u₂ := coerciveEndorsedWitness)
    (Agree := fun h₁ h₂ => endorsementGoodsSummary h₁ = endorsementGoodsSummary h₂)
    (PropU := FormativelyLegitimate)
    rfl coLearning_witness_valid.2 coerciveEndorsed_witness_valid.2.2 auth hClosed).2.2

/-- **Activity Narrowing Is Not Degeneration (`activity_narrowing_not_degeneration`):**
any criterion reading only `narrowedActivity` merges voluntary quiet exit (`quietExitWitness`,
which is formatively legitimate) with coercive silencing (`coerciveEndorsedWitness`, which is not),
and thus cannot be both sound and complete for `FormativelyLegitimate`. -/
theorem activity_narrowing_not_degeneration :
    (FormativelyLegitimate quietExitWitness ∧ quietExitWitness.narrowedActivity = true) ∧
    (∀ crit : FormationHistory → Prop,
      Closed (fun h₁ h₂ => h₁.narrowedActivity = h₂.narrowedActivity) crit →
      ¬ ((∀ h, FormativelyLegitimate h → crit h) ∧
         (∀ h, crit h → FormativelyLegitimate h))) := by
  refine ⟨⟨quietExit_witness_valid.2.1, quietExit_witness_valid.2.2⟩, ?_⟩
  intro crit hClosed
  exact (agree_refutes_closed_cert
    (u₁ := quietExitWitness) (u₂ := coerciveEndorsedWitness)
    (Agree := fun h₁ h₂ => h₁.narrowedActivity = h₂.narrowedActivity)
    (PropU := FormativelyLegitimate)
    rfl quietExit_witness_valid.2.1 coerciveEndorsed_witness_valid.2.2 crit hClosed).2.2

end ThreeRegimes

/-! ## §2. Legitimacy as an Inter-Standard Relation (No Sovereign External Judge) -/

section InterStandardRelation

/-- Relational profile characterizing when an evaluative standard is legitimate with respect to
what it is for: target coupling, affected-party readability, open revisability, and non-coercive
formation history. -/
structure StandardRelationProfile where
  targetCoupled : Bool
  affectedReadable : Bool
  revisionOpen : Bool
  formation : FormationHistory

/-- Inter-standard evaluative legitimacy: requires target coupling, affected-party readability,
open revisability, and formative non-deprivation/non-silencing jointly. -/
def InterStandardLegitimate (p : StandardRelationProfile) : Prop :=
  p.targetCoupled = true ∧
  p.affectedReadable = true ∧
  p.revisionOpen = true ∧
  FormativelyLegitimate p.formation

/-- Inhabited legitimate relational profile. -/
def legitProfile : StandardRelationProfile where
  targetCoupled := true
  affectedReadable := true
  revisionOpen := true
  formation := coLearningWitness

/-- Inhabited captured/coercive profile (sincerely endorsed later, yet failing legitimacy). -/
def capturedProfile : StandardRelationProfile where
  targetCoupled := false
  affectedReadable := false
  revisionOpen := false
  formation := coerciveEndorsedWitness

theorem legitProfile_holds : InterStandardLegitimate legitProfile :=
  ⟨rfl, rfl, rfl, coLearning_witness_valid.2⟩

theorem capturedProfile_fails : ¬ InterStandardLegitimate capturedProfile :=
  fun h => Bool.noConfusion h.1

/-- An external judge assigning verdicts to `(j, p)` pairs. -/
structure ExternalJudge (J : Type) where
  verdict : J → StandardRelationProfile → Prop

/-- A judge is sovereign (external to the unfolding's relations) when its verdict is independent
of the inter-standard relation profile `StandardRelationProfile`. -/
def SovereignJudge {J : Type} (judge : ExternalJudge J) : Prop :=
  ParamIndep judge.verdict

/-- **No Sovereign External Judge (`no_sovereign_external_judge`):**
any satisfiable judge independent of the inter-standard relation profile (`SovereignJudge judge`)
cannot entail `InterStandardLegitimate` (via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`):
legitimacy is a relation among standards and their targets/histories, never a sovereign judge above them. -/
theorem no_sovereign_external_judge {J : Type} (judge : ExternalJudge J)
    (hSov : SovereignJudge judge) {j : J} (hHolds : judge.verdict j legitProfile) :
    ¬ (∀ j' p', judge.verdict j' p' → InterStandardLegitimate p') :=
  hSov.cannot_entail hHolds capturedProfile_fails

end InterStandardRelation

/-! ## §3. Explicit `验 ⊭` and `独 ⊭` Boundaries -/

section NonEntailmentBoundaries

/-- Finite prefix of length `T` extracted from a boolean non-silencing trace. -/
def evalTracePrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: evalTracePrefix n (fun k => tr (k + 1))

/-- Delayed-silencing trace passing every prefix check up to `T - 1` and failing at `T`. -/
def delayedSilencingTrace (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem evalTracePrefix_delayed_eq (T : Nat) :
    evalTracePrefix T (fun _ => true) = evalTracePrefix T (delayedSilencingTrace T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : delayedSilencingTrace (k + 1) 0 = true := rfl
    have hTail : (fun m => delayedSilencingTrace (k + 1) (m + 1)) = delayedSilencingTrace k := rfl
    show true :: evalTracePrefix k (fun _ => true) =
      delayedSilencingTrace (k + 1) 0 ::
        evalTracePrefix k (fun m => delayedSilencingTrace (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem delayedSilencingTrace_at_self (T : Nat) :
    delayedSilencingTrace T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

theorem delayedSilencingTrace_fails (T : Nat) :
    ¬ (∀ n, delayedSilencingTrace T n = true) := by
  intro hAll
  exact Bool.noConfusion ((delayedSilencingTrace_at_self T).symm.trans (hAll T))

/-- **Boundary 1 (`验 ⊭`, `legitimacy_finite_prefix_cannot_certify`):**
reusing `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`: no `evalTracePrefix T`-closed
certificate can be both sound and complete for eternal non-silencing / non-capture. -/
theorem legitimacy_finite_prefix_cannot_certify (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => evalTracePrefix T a = evalTracePrefix T b) cert) :
    ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧
       (∀ tr, cert tr → (∀ n, tr n = true))) :=
  (agree_refutes_exact_classifier
    (u₁ := fun _ => true) (u₂ := delayedSilencingTrace T)
    (Agree := fun a b => evalTracePrefix T a = evalTracePrefix T b)
    (TailProp := fun tr => ∀ n, tr n = true)
    (evalTracePrefix_delayed_eq T) (fun _ => rfl) (delayedSilencingTrace_fails T)
    cert hClosed).2.2

/-- **Sound Finite-Prefix Monitor Passes Delayed Silencing (`sound_prefix_monitor_passes_delayed_silencing`):**
reusing `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`: every sound Boolean
refuter reading only `evalTracePrefix T` returns `false` (undecided) on `delayedSilencingTrace T`. -/
theorem sound_prefix_monitor_passes_delayed_silencing (T : Nat)
    (refutes : List Bool → Bool)
    (hSound : ∀ tr, (∀ n, tr n = true) → refutes (evalTracePrefix T tr) = false) :
    refutes (evalTracePrefix T (delayedSilencingTrace T)) = false :=
  sound_prefix_monitor_passes_bad evalTracePrefix T
    (evalTracePrefix_delayed_eq T) (fun _ => rfl) refutes hSound

/-- Structural mechanics of standard coupling, open revision, and non-coercive formation. -/
structure LegitimacyMechanics where
  couplingClosed : Bool
  revisionActive : Bool
  formationNonCoercive : Bool

/-- Evaluative orientation parameter (supplied independently of structural mechanics). -/
inductive NormativeOrientation
  | openLiving
  | selfLocking
  | narrowLocal

/-- Target normative orientation (`openLiving` / `生生`). -/
def TargetOrientation (o : NormativeOrientation) : Prop :=
  o = .openLiving

/-- Any dynamical/structural law over `LegitimacyMechanics` alone reads nothing of `NormativeOrientation`. -/
def MechanicsLaw (m : LegitimacyMechanics) (_ : NormativeOrientation) : Prop :=
  m.couplingClosed = true ∧ m.revisionActive = true ∧ m.formationNonCoercive = true

theorem legitimacy_mechanics_independent : Independent MechanicsLaw :=
  independent_of_dynamics fun (m : LegitimacyMechanics) =>
    m.couplingClosed = true ∧ m.revisionActive = true ∧ m.formationNonCoercive = true

/-- **Boundary 2 (`独 ⊭`, `legitimacy_mechanics_cannot_entail_normative`):**
satisfiable legitimacy mechanics never entail a normative orientation (`TargetOrientation`), proved
via `Becoming.EvaluativeIndependence.Independent.cannot_entail` (which wraps `Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem legitimacy_mechanics_cannot_entail_normative :
    ¬ (∀ m o, MechanicsLaw m o → TargetOrientation o) :=
  legitimacy_mechanics_independent.cannot_entail
    (d := ⟨true, true, true⟩) (v := .openLiving) (v₀ := .selfLocking)
    ⟨rfl, rfl, rfl⟩ NormativeOrientation.noConfusion

/-- Direct `Becoming.Kernel.Modal.ParamIndep.cannot_entail` form for arbitrary `law` reading only
`LegitimacyMechanics`. -/
theorem legitimacy_mechanics_param_indep_wall (law : LegitimacyMechanics → NormativeOrientation → Prop)
    (hInd : ParamIndep law) {m : LegitimacyMechanics} {o : NormativeOrientation}
    (hHolds : law m o) :
    ¬ (∀ m' o', law m' o' → TargetOrientation o') :=
  hInd.cannot_entail hHolds (v₀ := .selfLocking) NormativeOrientation.noConfusion

end NonEntailmentBoundaries

end RetrospectiveEndorsementWall

end EvaluativeLegitimacy
