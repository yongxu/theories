import Becoming.Kernel.Modal
import Becoming.ClosedCapture
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import ScopeOrderFormation.EndogenousOrder
import TransitionEscape.Core
import HumanAICoLearning.Core
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Seedbed Escape & Anti-Capture Coexistence (`LivingCoexistence.SeedbedAntiCapture`)

Phase 1 (`L1`, `0` axioms, pure `Init` + `Becoming.*` + `ScopeOrderFormation` +
`TransitionEscape` + `HumanAICoLearning` + `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`).
Companions `experiments/seedbed-escape-lab/` (`EXP-1`).

Structural bridges proved here:
1. `static_token_channel_blind_to_mimic`: any monitor closed under public token equality
   fails to separate honest persistence from surface-token mimicry (`EXP-1` `A3`).
2. `rotating_witness_refinement_separates_mimic`: adding an unspoofed rotating witness channel
   separates mimicry where public tokens alone admit no sound-and-complete certificate (`EXP-1` `A3 -> A6`).
3. `external_loss_port_turns_arbiter_capture`: attaching an accrual-sensitive external loss port
   breaks self-sealing `Unread` lock and keeps `zhigeReopeningProcess` open (`EXP-1` `A2 -> A6`).
4. `narrow_viability_not_entails_downstream_openness` and
   `narrow_internal_survival_not_entails_downstream_survival`: non-entailment bridges showing internal
   viability alone does not compel downstream openness across independent orientations (`EXP-1` `A5` vs `A6`).
5. `finite_prefix_monitor_passes_undiscovered_mimic`: any sound finite-prefix Boolean refuter must
   remain undecided on an infiltrating course sharing its `T`-prefix with a safe trajectory (`验 ⊭`).
6. `staged_seedbed_and_revocable_scaffold_open_future`: staged conditional exit coupled with
   revocable handoff scaffolding preserves `OpenFuture` on both transition and co-learning processes.
-/

namespace LivingCoexistence

universe u v w z

/-- A seedbed oversight channel pairs a public observable readout `pub` with a complementary
witness coordinate `witness`, separating internal persistence from downstream protection. -/
structure SeedbedChannel (S : Type u) (Pub : Type v) (Priv : Type w) where
  pub : S → Pub
  witness : S → Priv
  InternalLive : S → Prop
  DownstreamLive : S → Prop

/-- Public-token indistinguishability induced by a seedbed channel. -/
def agreePub {S : Type u} {Pub : Type v} {Priv : Type w}
    (ch : SeedbedChannel S Pub Priv) (s₁ s₂ : S) : Prop :=
  ch.pub s₁ = ch.pub s₂

/-- Joint public-plus-witness indistinguishability induced by a seedbed channel. -/
def agreeWitness {S : Type u} {Pub : Type v} {Priv : Type w}
    (ch : SeedbedChannel S Pub Priv) (s₁ s₂ : S) : Prop :=
  ch.pub s₁ = ch.pub s₂ ∧ ch.witness s₁ = ch.witness s₂

/-- Any classifier closed under public-token equality fails to distinguish an honest seedbed state
from a surface-token mimic splitting `InternalLive` (`EXP-1` Arm `A3`). -/
theorem static_token_channel_blind_to_mimic {S : Type u} {Pub : Type v} {Priv : Type w}
    (ch : SeedbedChannel S Pub Priv) {sHonest sMimic : S}
    (hPub : ch.pub sHonest = ch.pub sMimic)
    (hYes : ch.InternalLive sHonest) (hNo : ¬ ch.InternalLive sMimic)
    (cert : S → Prop) (hClosed : Becoming.Kernel.Modal.Closed (agreePub ch) cert) :
    ((∀ s, cert s → ch.InternalLive s) → ¬ cert sHonest) ∧
    ¬ ((∀ s, ch.InternalLive s → cert s) ∧ (∀ s, cert s → ch.InternalLive s)) := by
  have hRef := Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := agreePub ch) (TailProp := ch.InternalLive) hPub hYes hNo cert hClosed
  exact ⟨hRef.1, hRef.2.2⟩

/-- Lifting `agreePub ch` to `agreeWitness ch` eliminates exact public-only monitors while strictly
separating the mimic pair whenever an exact witness-closed certificate exists (`EXP-1` `A3 -> A6`). -/
theorem rotating_witness_refinement_separates_mimic {S : Type u} {Pub : Type v} {Priv : Type w}
    (ch : SeedbedChannel S Pub Priv) {sHonest sMimic : S}
    (hPub : ch.pub sHonest = ch.pub sMimic)
    (hYes : ch.InternalLive sHonest) (hNo : ¬ ch.InternalLive sMimic)
    (hExact : ∃ cert : S → Prop,
      Becoming.Kernel.Modal.Closed (agreeWitness ch) cert ∧ ∀ s, cert s ↔ ch.InternalLive s) :
    (¬ ∃ cert : S → Prop,
      Becoming.Kernel.Modal.Closed (agreePub ch) cert ∧ ∀ s, cert s ↔ ch.InternalLive s) ∧
    ¬ agreeWitness ch sHonest sMimic := by
  have hRef : ∀ x y, agreeWitness ch x y → agreePub ch x y := fun _ _ h => h.1
  have hSep := Becoming.Kernel.Modal.widening_refines_separates
    (AgreeCoarse := agreePub ch) (AgreeWide := agreeWitness ch)
    hRef hPub hYes hNo hExact
  exact ⟨hSep.2.1, hSep.2.2.1⟩

/-- Opening an external loss port that ceases favouring once external loss reaches `N` breaks
`ClosedCapture.Unread` lock, turns the favouring rule after the reading step, and leaves
`zhigeReopeningProcess` open (`EXP-1` `A2` vs `A6`). -/
theorem external_loss_port_turns_arbiter_capture
    {A : Type u} {R : Type w}
    {fA : A → R → A} {fB : A × Nat → R → Nat} {hPort : A × Nat → R → R}
    {reads : Nat → Bool} {favours : R → Prop}
    (accrues : Becoming.ClosedCapture.Accrues fB)
    {N : Nat} (turns : ∀ p g, N ≤ p.2 → ¬ favours (hPort p g))
    {a : A} {b b' : Nat} {g : R} {r : Nat}
    (at_r : reads r = true) (past : N ≤ b + r)
    (hApart : hPort (a, b) g ≠ hPort (a, b') g) :
    ¬ Becoming.ClosedCapture.Unread (Becoming.ClosedCapture.join fA fB) hPort ∧
    ¬ favours (Becoming.Pace.paced (Becoming.ClosedCapture.join fA fB) hPort reads ((a, b), g) (r + 1)).2 ∧
    ConstructiveSynthesis.ReflectiveCapture.OpenFuture
      OverlappingBoundaries.zhigeReopeningProcess OverlappingBoundaries.peaceTarget .peace := by
  have hExt := TransitionEscape.external_loss_port_breaks_recapture
    (fA := fA) (fB := fB) accrues turns at_r past hApart
  exact ⟨hExt.1, hExt.2.1, hExt.2.2.1⟩

/-- Non-entailment bridge (`独 ⊭`): any parameter-independent dynamical law satisfied at `(d, v)`
cannot compel downstream openness across a rival orientation `v₀` violating `Target d v₀`. -/
theorem narrow_viability_not_entails_downstream_openness
    {D : Type u} {V : Type v} (law : D → V → Prop)
    (hInd : Becoming.EvaluativeIndependence.Independent law)
    (Target : D → V → Prop) {d : D} {v v₀ : V}
    (hHolds : law d v) (hCounter : ¬ Target d v₀) :
    ¬ (∀ d' v', law d' v' → Target d' v') :=
  hInd.cannot_entail_dep hHolds hCounter

/-- Concrete channel non-entailment (`EXP-1` `A5` vs `A6`): internal survival `ch.InternalLive s`
together with downstream failure `¬ ch.DownstreamLive s` yields an evaluative-independent law
that cannot entail downstream survival when downstream concern is switched on. -/
theorem narrow_internal_survival_not_entails_downstream_survival
    {S : Type u} {Pub : Type v} {Priv : Type w}
    (ch : SeedbedChannel S Pub Priv) {s : S}
    (hInt : ch.InternalLive s) (hDownFail : ¬ ch.DownstreamLive s) :
    let law : SeedbedChannel S Pub Priv → Bool → Prop := fun c _ => c.InternalLive s
    let Target : SeedbedChannel S Pub Priv → Bool → Prop :=
      fun c downstreamOn => if downstreamOn then c.DownstreamLive s else c.InternalLive s
    Becoming.EvaluativeIndependence.Independent law ∧
    ¬ (∀ c' v', law c' v' → Target c' v') := by
  intro law Target
  have hInd : Becoming.EvaluativeIndependence.Independent law :=
    Becoming.EvaluativeIndependence.independent_of_dynamics (fun c => c.InternalLive s)
  have hFail : ¬ Target ch true := by
    change ¬ ch.DownstreamLive s
    exact hDownFail
  exact ⟨hInd, hInd.cannot_entail_dep hInt hFail⟩

/-- Model-world non-entailment (`验 ⊭`): every sound finite-prefix Boolean refuter passes an
infiltrating trajectory `tBad` whenever `tBad` shares its `T`-prefix with a safe trajectory
`tGood` (matching `NEVER_CERTIFIED_BY_FINITE_LOGS`). -/
theorem finite_prefix_monitor_passes_undiscovered_mimic
    {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q) (T : Nat)
    {TailProp : Tr → Prop} {tGood tBad : Tr}
    (hAgree : prefixOf T tGood = prefixOf T tBad)
    (hYes : TailProp tGood)
    (refutes : Q → Bool) (hSound : ∀ t, TailProp t → refutes (prefixOf T t) = false) :
    refutes (prefixOf T tBad) = false :=
  Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad prefixOf T hAgree hYes refutes hSound

/-- Constructive composition of staged conditional commitment exit (`TransitionEscape`) and
revocable human-AI co-learning scaffolding (`HumanAICoLearning`), preserving `OpenFuture` on both. -/
theorem staged_seedbed_and_revocable_scaffold_open_future
    (L : TransitionEscape.StagedLadderParams)
    (hFloorHead : L.floor + L.stepOutlay ≤ L.r₀)
    (hRec : L.stepOutlay ≤ L.recovery)
    {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    (sc : HumanAICoLearning.Core.EducationScaffold S A C B)
    (hOpen : ConstructiveSynthesis.ReflectiveCapture.OpenFuture sc.baseProc sc.targets sc.s₀)
    (hKern : Becoming.Viability.Kernel sc.baseProc sc.indepGuard sc.s₀)
    (hRevocable : ∀ c, Generative.Reach sc.coupledProc sc.c₀ c →
      ∃ c_ret, Generative.Reach sc.coupledProc c c_ret ∧
        Generative.Reach sc.baseProc sc.s₀ (sc.proj c_ret) ∧
        ∀ u, Generative.Reach sc.baseProc (sc.proj c_ret) u →
          ∃ c_u, Generative.Reach sc.coupledProc c_ret c_u ∧ sc.proj c_u = u) :
    ConstructiveSynthesis.ReflectiveCapture.OpenFuture
      (TransitionEscape.stagedLadderProcess L) (TransitionEscape.ladderTargets L)
      (TransitionEscape.ladderInit L) ∧
    ConstructiveSynthesis.ReflectiveCapture.OpenFuture
      sc.coupledProc (ConstructiveSynthesis.ReflectiveCapture.liftTargets sc.proj sc.targets) sc.c₀ := by
  obtain ⟨_, _, hOpenLad, _⟩ := TransitionEscape.staged_ladder_viability_and_openFuture L hFloorHead hRec
  obtain ⟨hOpenSc, _⟩ := HumanAICoLearning.Core.revocable_scaffold_preserves_autonomy_and_open_future sc hOpen hKern hRevocable
  exact ⟨hOpenLad, hOpenSc⟩

end LivingCoexistence
