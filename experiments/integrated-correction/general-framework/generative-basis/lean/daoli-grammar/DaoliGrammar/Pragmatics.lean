import DaoliGrammar.Substrate
import DaoliGrammar.PhaseSplits
import DaoliGrammar.UniversalCombinators

/-!
# CognitiveSubstrate.Pragmatics

Objective #3 Breakthrough (`0` axioms, `Init`-only): Formalizes natural-language
pragmatics, shared-context routing, underspecification, `止戈` repair, graded
metric prototypes, and dual firewalls on top of `CognitiveSubstrate`:
1. `underspec_co_resolves_under_shared_bg` & `underspec_compression_witness`:
   Shared background enables exact decoding at strictly lower transmission cost.
2. `context_mismatch_breaks_underspec`: Background mismatch splits decoding.
3. `grim_escalation_closes_peace_vs_zhige_repair_reopens`: Grim-trigger retaliation
   permanently closes `.peace`, while `止戈` repair preserves reachability to `.peace`.
4. `private_challenge_separates_facade`: Unannounced challenge separates facade vs. honest speakers.
5. `metric_concept_stable_under_vdpi`: Non-expansive `VDPI` maps preserve graded
   `MetricConcept` prototype membership across domains.
6. `pragmatic_consensus_never_certifies_eternal` (Firewall 1) &
   `pragmatic_offer_isolated_from_assertion` (Firewall 2).
-/

set_option genInjectivity false

namespace CognitiveSubstrate

universe u v w

inductive Posture : Type where
  | peace
  | alerted
  | escalated

inductive SpeechAct : Type where
  | assertAct
  | askAct
  | commitAct
  | warnAct
  | repairZhige
  | challengeAct
  | offerS5

structure UnderspecProtocol (Bg : Type u) (Msg : Type v) (Meaning : Type w) where
  encode : Bg → Meaning → Msg
  decode : Bg → Msg → Meaning
  fullBurden : Nat
  shortBurden : Nat
  co_resolve : ∀ (bg : Bg) (m : Meaning), decode bg (encode bg m) = m
  saves_burden : shortBurden + 1 ≤ fullBurden

/-- 1. Shared background gives lossless underspecified compression (`shortBurden < fullBurden`). -/
theorem underspec_co_resolves_under_shared_bg {Bg : Type u} {Msg : Type v} {Meaning : Type w}
    (P : UnderspecProtocol Bg Msg Meaning) (bg : Bg) (m : Meaning) :
    P.decode bg (P.encode bg m) = m ∧ P.shortBurden + 1 ≤ P.fullBurden :=
  ⟨P.co_resolve bg m, P.saves_burden⟩

def boolUnderspecProtocol : UnderspecProtocol Bool Bool Bool where
  encode bg m := match bg with | true => m | false => Bool.not m
  decode bg msg := match bg with | true => msg | false => Bool.not msg
  fullBurden := 4
  shortBurden := 1
  co_resolve bg m := by cases bg <;> cases m <;> rfl
  saves_burden := Nat.le_trans (Nat.le_refl 2) (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3))

theorem underspec_compression_witness (bg m : Bool) :
    boolUnderspecProtocol.decode bg (boolUnderspecProtocol.encode bg m) = m ∧
      boolUnderspecProtocol.shortBurden + 1 ≤ boolUnderspecProtocol.fullBurden :=
  underspec_co_resolves_under_shared_bg boolUnderspecProtocol bg m

/-- 2. When speaker and listener backgrounds diverge, the same utterance splits meanings. -/
theorem context_mismatch_breaks_underspec :
    boolUnderspecProtocol.decode true true ≠ boolUnderspecProtocol.decode false true := by
  intro h
  exact Bool.noConfusion h

/-- 3. Grim-trigger escalation absorbs away from `.peace`, while `止戈` repair reopens `.peace`. -/
inductive grimStep : Posture → Posture → Prop where
  | stay : grimStep Posture.escalated Posture.escalated

inductive zhigeStep : Posture → Posture → Prop where
  | deescalate : zhigeStep Posture.escalated Posture.alerted
  | restore : zhigeStep Posture.alerted Posture.peace
  | keep : zhigeStep Posture.peace Posture.peace

theorem grim_reach_stays_escalated :
    ∀ {p : Posture}, VReach grimStep Posture.escalated p → p = Posture.escalated :=
  fun hReach =>
    vclosed_along_reach grimStep (fun p => p = Posture.escalated)
      (fun _ hx _ hStep => by subst hx; cases hStep; rfl) hReach rfl

theorem grim_escalation_closes_peace_vs_zhige_repair_reopens :
    ¬ VReach grimStep Posture.escalated Posture.peace ∧
      VReach zhigeStep Posture.escalated Posture.peace := by
  refine ⟨?_, ?_⟩
  · intro h
    exact Posture.noConfusion (grim_reach_stays_escalated h)
  · exact VReach.tail
      (VReach.tail (VReach.refl Posture.escalated) zhigeStep.deescalate)
      zhigeStep.restore

/-- 4. Private unannounced challenge separates a public-mimicking facade from an honest speaker,
and channel-merged public replies refute any surface honesty judge (`merged_refutes_judge`). -/
def publicChannel (_facade : Bool) : Unit := ()

def publicReply (b : Bool) : Bool := (fun _ : Unit => true) (publicChannel b)

def privateChallengeAudit (isHonest challengeBit : Bool) : Bool :=
  match isHonest with
  | true => true
  | false => Bool.not challengeBit

theorem private_challenge_separates_facade :
    publicReply true = publicReply false ∧
      (∀ c : Bool, privateChallengeAudit true c = true) ∧
      ∃ c : Bool, privateChallengeAudit false c = false := by
  refine ⟨rfl, fun c => by cases c <;> rfl, true, rfl⟩

theorem public_channel_refutes_honesty_judge :
    ¬ ∃ judge : Unit → Bool,
      ∀ isHonest : Bool, judge (publicChannel isHonest) = privateChallengeAudit isHonest true :=
  fun ⟨judge, h⟩ =>
    Becoming.Kernel.Modal.merged_refutes_judge
      (reads := fun a b : Bool => a = b) (same := fun a b : Bool => a = b)
      (fun _ _ _ ha hb => ha.symm.trans hb)
      (D := fun _ => True) (q := publicChannel) (f := fun b => privateChallengeAudit b true)
      (s := true) (t := false) trivial trivial rfl
      (fun hEq => Bool.noConfusion hEq)
      ⟨judge, fun b _ => h b⟩

/-- 5. Graded natural-language metric concept over any `VQuasiDist`, stable under `VDPI`. -/
structure MetricConcept {V : Type u} (M : ValueBase V) (S : Type v) where
  dist : VQuasiDist M S
  prototype : S
  radius : V

def MetricConcept.mem {V : Type u} {M : ValueBase V} {S : Type v}
    (C : MetricConcept M S) (s : S) : Prop :=
  M.le (C.dist.d s C.prototype) C.radius

theorem metric_concept_stable_under_vdpi {V : Type u} {M : ValueBase V}
    {S : Type v} {T : Type w}
    {dS : VQuasiDist M S} {dT : VQuasiDist M T} {f : S → T}
    (hDPI : VDPI dS dT f) (p : S) (radius : V) :
    ∀ s : S,
      (MetricConcept.mk dS p radius).mem s →
      (MetricConcept.mk dT (f p) radius).mem (f s) := by
  intro s hs
  exact M.le_trans (hDPI s p) hs

/-- 6. Firewall 1: Unanimous finite-turn consensus never certifies eternal validity. -/
theorem pragmatic_consensus_never_certifies_eternal {Dialogue : Type u}
    (TurnEq : Nat → Dialogue → Dialogue → Prop) (T : Nat)
    (ConsensusValid GroundValid : Dialogue → Prop)
    (hClosed : ∀ d₁ d₂, TurnEq T d₁ d₂ → ConsensusValid d₁ → ConsensusValid d₂)
    {g b : Dialogue} (hEq : TurnEq T g b) (hPg : GroundValid g) (hNotPb : ¬ GroundValid b) :
    ((∀ d, GroundValid d → ConsensusValid d) → ConsensusValid b) ∧
      ¬ (∀ d, ConsensusValid d ↔ GroundValid d) :=
  v_firewall1_window TurnEq T ConsensusValid GroundValid hClosed hEq hPg hNotPb

/-- 7. Firewall 2: Dynamical speech-act histories parameter-independent of `OfferVal`
never entail normative `OfferS5` evaluations. -/
theorem pragmatic_offer_isolated_from_assertion {Hist : Type u} {OfferVal : Type v}
    (SpeechLaw OfferTarget : Hist → OfferVal → Prop)
    (hIndep : ∀ h v v', SpeechLaw h v → SpeechLaw h v')
    {h : Hist} {v v₀ : OfferVal} (hSat : SpeechLaw h v) (hFail : ¬ OfferTarget h v₀) :
    ¬ (∀ h' v', SpeechLaw h' v' → OfferTarget h' v') :=
  v_firewall2_not_entails SpeechLaw OfferTarget hIndep hSat hFail

end CognitiveSubstrate
