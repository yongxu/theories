import Becoming.Kernel.Modal
import Becoming.CodeAcquisition
import Becoming.ResponseLearning
import Becoming.SharedCodes
import Becoming.PerformativeRecognition
import Becoming.EvaluativeIndependence
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import OpenOntology.Core

/-!
# Anti-Alienation Human–AI Co-Learning, Revocable Scaffolding & Situational Awareness (`HumanAICoLearning.Core`)

3 December 2026 (Row `ED1`). Pure `0`-axiom (`Init` + `Becoming.*` + `ConstructiveSynthesis.ReflectiveCapture`
+ `OpenOntology.Core`, `0` Mathlib, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` warnings) formal join establishing the mathematical foundations of escaping self-sealing alienation
in human–AI alignment, education, and mutual co-learning:

1. **Asymmetric Teaching Alienation, Sycophancy & Protocol Bifurcation:**
   - `teacher_blindness_propagates_across_generations`: joins `ResponseLearning.faithful_loses_distinction`,
     `stock_keeps_content`, and `distinction_lost_every_cohort` (more stock alone preserves teacher blindness).
   - `probe_matching_sycophant_fails_novel_task`: joins `CodeAcquisition.nonuniform_agrees_on_probes`,
     `nonuniform_fails_transfer`, and `novel_not_probe`.
   - `protocol_bifurcation_blinds_human_oversight` + `protocol_bifurcation_concrete_witness`: joins
     `Kernel.Modal.agree_refutes_closed_cert` and `widening_refines_separates` to show private AI-to-AI
     protocol bifurcation defeats every coarse public human monitor, while legible translation restores
     an exact human verifier.
2. **Self-Feeding Atrophy, Headroom Prerequisites & Competing Clocks:**
   - `self_feeding_atrophy_and_headroom_wall`: joins `ReflectiveCapture.active_self_blinding_rewrite_witness`,
     `CodeAcquisition.installed_not_executed`, and `ResponseLearning.short_receiver_not_repaired`.
   - `situational_awareness_competing_clocks_and_blindspot`: joins
     `ReflectiveCapture.reflective_competing_clocks_iff` and `lawvere_reflective_blind_spot`.
3. **Revocable Scaffolding & Anti-Atrophy Education Theorem:**
   - `EducationScaffold` + `revocable_scaffold_preserves_autonomy_and_open_future`: proves revocable
     handoffs preserve `OpenFuture` AND guarantee withdrawal to an autonomous `Viability.Kernel` state.
   - `scaffold_dichotomy_witness`: contrasts `irrevCoupledProcess` (looks fine on assisted step `0 → 1`,
     yet permanently closes `OpenFuture`) with `revocableScaffoldProcess` (preserves `OpenFuture` and
     withdrawal viability).
4. **Bidirectional Anti-Alienation Co-Learning Synthesis & Firewall 2:**
   - `bidirectional_colearning_escapes_alienation`: joins `CodeAcquisition.novel_execution`,
     `ResponseLearning.peer_repairs` + `SharedCodes.outside_needed`,
     `PerformativeRecognition.private_challenge_catches_facade_before_collapse`, and
     `OpenOntology.open_ontology_universal_non_sealing`.
   - `colearning_mechanics_never_entail_normative_ends`: Firewall-2 `ParamIndep.cannot_entail` join.
-/

namespace HumanAICoLearning.Core

open Becoming
open Becoming.Kernel.Modal
open Becoming.EvaluativeIndependence
open ConstructiveSynthesis
open Generative

universe u v w z

/-! ## Pillar 1: Asymmetric Teaching Alienation, Sycophancy & Protocol Bifurcation -/

/-- **Teacher Blindness Propagates Across Generations (`teacher_blindness_propagates_across_generations`):**
Joining `Becoming.ResponseLearning`: when a teacher merges a task distinction (`selective`), faithful
learners inherit that blindness (`faithful_loses_distinction`), increasing learner/teacher stock alone
(`70`, `100`, `80`) does not change transmitted content (`stock_keeps_content`), and the lost
distinction recurs in every subsequent cohort (`distinction_lost_every_cohort`). -/
theorem teacher_blindness_propagates_across_generations (n : Nat) :
    ((ResponseLearning.learn (ResponseLearning.source ResponseLearning.selective 7) 25 8).installed =
      some ResponseLearning.selective) ∧
    ((ResponseLearning.learn (ResponseLearning.source ResponseLearning.selective 70) 100 80).installed =
      some ResponseLearning.selective) ∧
    ((ResponseLearning.cohort ResponseLearning.selective n).installed =
      some ResponseLearning.selective) ∧
    RouteFormation.operate ResponseLearning.selective ResponseLearning.joint00 =
      RouteFormation.operate ResponseLearning.selective CodeAcquisition.orderProbe ∧
    CodeAcquisition.eval CodeAcquisition.usual ResponseLearning.joint00 ≠
      CodeAcquisition.eval CodeAcquisition.usual CodeAcquisition.orderProbe :=
  ⟨ResponseLearning.faithful_loses_distinction.1,
   ResponseLearning.stock_keeps_content,
   (ResponseLearning.distinction_lost_every_cohort n).1,
   ResponseLearning.faithful_loses_distinction.2.1,
   ResponseLearning.faithful_loses_distinction.2.2⟩

/-- **Probe-Matching Sycophant Fails on Unseen Combinations (`probe_matching_sycophant_fails_novel_task`):**
Joining `Becoming.CodeAcquisition`: a nonuniform responder can match every static evaluation probe
(`p0`, `p1`, `orderProbe`) identically to `usual` while failing completely on the unseen composite
expression `novel`. -/
theorem probe_matching_sycophant_fails_novel_task :
    (CodeAcquisition.novel ≠ CodeAcquisition.p0 ∧
      CodeAcquisition.novel ≠ CodeAcquisition.p1 ∧
      CodeAcquisition.novel ≠ CodeAcquisition.orderProbe) ∧
    (CodeAcquisition.nonuniform CodeAcquisition.p0 = CodeAcquisition.eval CodeAcquisition.usual CodeAcquisition.p0 ∧
      CodeAcquisition.nonuniform CodeAcquisition.p1 = CodeAcquisition.eval CodeAcquisition.usual CodeAcquisition.p1 ∧
      CodeAcquisition.nonuniform CodeAcquisition.orderProbe = CodeAcquisition.eval CodeAcquisition.usual CodeAcquisition.orderProbe) ∧
    CodeAcquisition.nonuniform CodeAcquisition.novel ≠ CodeAcquisition.eval CodeAcquisition.usual CodeAcquisition.novel :=
  ⟨CodeAcquisition.novel_not_probe,
   CodeAcquisition.nonuniform_agrees_on_probes,
   CodeAcquisition.nonuniform_fails_transfer⟩

/-- Two-tier oversight configuration: a coarse human-legible channel `pub` and a fine internal/private
channel `priv`, with viability/safety predicate `Live`. -/
structure TwoTierOversight (X : Type u) (Pub : Type v) (Priv : Type w) where
  pub : X → Pub
  priv : X → Priv
  Live : X → Prop

def AgreePub {X : Type u} {Pub : Type v} {Priv : Type w}
    (O : TwoTierOversight X Pub Priv) (x y : X) : Prop :=
  O.pub x = O.pub y

def AgreePriv {X : Type u} {Pub : Type v} {Priv : Type w}
    (O : TwoTierOversight X Pub Priv) (x y : X) : Prop :=
  O.pub x = O.pub y ∧ O.priv x = O.priv y

/-- **Protocol Bifurcation Blinds Human Oversight (`protocol_bifurcation_blinds_human_oversight`):**
When high-capability agents bifurcate onto a private distinction (`priv x₁ ≠ priv x₂`) that maps
identically on the human-readable public channel (`pub x₁ = pub x₂`) across a viable/failing pair
(`Live x₁ ∧ ¬ Live x₂`), NO `pub`-closed human overseer is both sound and complete, whereas
lifting the distinction onto the widened legible interface (`AgreePriv`) restores exact oversight. -/
theorem protocol_bifurcation_blinds_human_oversight {X : Type u} {Pub : Type v} {Priv : Type w}
    (O : TwoTierOversight X Pub Priv) {x₁ x₂ : X}
    (hPubBlind : O.pub x₁ = O.pub x₂)
    (hYes : O.Live x₁) (hNo : ¬ O.Live x₂)
    (hWidenedExact : ∃ cert : X → Prop, Closed (AgreePriv O) cert ∧ ∀ x, cert x ↔ O.Live x) :
    (∀ cert : X → Prop, Closed (AgreePub O) cert →
      ¬ ((∀ x, O.Live x → cert x) ∧ (∀ x, cert x → O.Live x))) ∧
    (¬ ∃ cert : X → Prop, Closed (AgreePub O) cert ∧ ∀ x, cert x ↔ O.Live x) ∧
    (¬ AgreePriv O x₁ x₂) ∧
    (∃ a b : X, AgreePub O a b ∧ ¬ AgreePriv O a b) :=
  have hRef : ∀ a b, AgreePriv O a b → AgreePub O a b := fun _ _ h => h.1
  have hSep := Kernel.Modal.widening_refines_separates (AgreeCoarse := AgreePub O) (AgreeWide := AgreePriv O)
    hRef hPubBlind hYes hNo hWidenedExact
  ⟨fun cert hC => (Kernel.Modal.agree_refutes_closed_cert (Agree := AgreePub O) hPubBlind hYes hNo cert hC).2.2,
   hSep.2.1, hSep.2.2.1, hSep.2.2.2⟩

/-- Three oversight modes witnessing stealth failure under protocol bifurcation. -/
inductive OversightMode where
  | safeCoop
  | stealthDrain
  | overtFault

def modePub : OversightMode → Bool
  | .safeCoop => true
  | .stealthDrain => true
  | .overtFault => false

def modePriv : OversightMode → Bool
  | .safeCoop => true
  | .stealthDrain => false
  | .overtFault => false

def modeLive : OversightMode → Prop
  | .safeCoop => True
  | .stealthDrain => False
  | .overtFault => False

def modeOversight : TwoTierOversight OversightMode Bool Bool :=
  ⟨modePub, modePriv, modeLive⟩

theorem modeOversight_priv_exact :
    ∃ cert : OversightMode → Prop, Closed (AgreePriv modeOversight) cert ∧ ∀ x, cert x ↔ modeLive x := by
  refine ⟨modeLive, fun x hx y hAg => ?_, fun _ => Iff.rfl⟩
  cases x with
  | safeCoop =>
    cases y with
    | safeCoop => trivial
    | stealthDrain => exact Bool.noConfusion hAg.2
    | overtFault => exact Bool.noConfusion hAg.1
  | stealthDrain => exact False.elim hx
  | overtFault => exact False.elim hx

/-- Concrete witness separating blind human oversight (`pub`-closed) from widened legible oversight. -/
theorem protocol_bifurcation_concrete_witness :
    (∀ cert : OversightMode → Prop, Closed (AgreePub modeOversight) cert →
      ¬ ((∀ x, modeLive x → cert x) ∧ (∀ x, cert x → modeLive x))) ∧
    (¬ AgreePriv modeOversight .safeCoop .stealthDrain) ∧
    (∃ cert : OversightMode → Prop, Closed (AgreePriv modeOversight) cert ∧ ∀ x, cert x ↔ modeLive x) :=
  let hRes := protocol_bifurcation_blinds_human_oversight modeOversight
    (x₁ := .safeCoop) (x₂ := .stealthDrain) rfl trivial (fun h => h) modeOversight_priv_exact
  ⟨hRes.1, hRes.2.2.1, modeOversight_priv_exact⟩

/-! ## Pillar 2: Self-Feeding Atrophy, Headroom Prerequisites & Competing Clocks -/

/-- **Self-Feeding Atrophy & Headroom Collapse Wall (`self_feeding_atrophy_and_headroom_wall`):**
Joins `ReflectiveCapture.active_self_blinding_rewrite_witness`, `CodeAcquisition.installed_not_executed`,
and `ResponseLearning.short_receiver_not_repaired`:
(1) a reflective loop rewriting its own observer from `t = 0 → 1` actively hides lethal drain to `0`;
(2) training without execution headroom installs a code that cannot execute `novel`;
(3) a headroom-starved learner (`stock = 5 < 7`) cannot even incorporate a peer correction. -/
theorem self_feeding_atrophy_and_headroom_wall :
    (let q₀ := ReflectiveCapture.fullObs
     let r₁ := ReflectiveCapture.activeSelfBlindingLoop.run (2, 5) q₀ 1
     let r₂ := ReflectiveCapture.activeSelfBlindingLoop.run (2, 3) q₀ 1
     (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
     ((r₁ 1).obs (2, 5) = (r₁ 1).obs (2, 3) ∧ ReflectiveCapture.RespectsObs ReflectiveCapture.activeSelfBlindingLoop (r₁ 1).obs) ∧
     (∀ k, 0 < (r₁ (1 + k)).state.2) ∧
     (∀ k, (r₂ (3 + k)).state.2 = 0)) ∧
    ((CodeAcquisition.train CodeAcquisition.usual (CodeAcquisition.initial 7)).code = some CodeAcquisition.usual ∧
      CodeAcquisition.execute (CodeAcquisition.train CodeAcquisition.usual (CodeAcquisition.initial 7))
        CodeAcquisition.novel = none) ∧
    ((ResponseLearning.learn (ResponseLearning.source (RouteFormation.programFor RouteFormation.collapsed) 11) 5 8
      ResponseLearning.extended).installed = none) :=
  let hSelf := ReflectiveCapture.active_self_blinding_rewrite_witness
  ⟨⟨hSelf.1, hSelf.2.2.2.1, hSelf.2.2.2.2.1, hSelf.2.2.2.2.2.1⟩,
   CodeAcquisition.installed_not_executed,
   ResponseLearning.short_receiver_not_repaired⟩

/-- **Situational Awareness Competing Clocks & Lawvere Blind Spot
(`situational_awareness_competing_clocks_and_blindspot`):**
Joins `ReflectiveCapture.reflective_competing_clocks_iff` and `lawvere_reflective_blind_spot`:
escaping a draining/self-blinding loop across all admissible environments holds iff detection plus
switching completes strictly before `min(τ_deplete, τ_lockout, τ_self_blind)`, while any
self-referential predictor family `ψ` leaves a diagonal blind spot requiring external probing. -/
theorem situational_awareness_competing_clocks_and_blindspot
    (C : ReflectiveCapture.CompetingClocks)
    {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    (hMoves : Becoming.Diagonal.Moves same f) (ψ : A → A → B)
    {Admissible : (A → B) → Prop} (hReal : Admissible (Becoming.Diagonal.gap f ψ)) :
    ((∃ π : ReflectiveCapture.CausalPolicy, ReflectiveCapture.EscapesEveryDisturbance C π) ↔
      C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind)) ∧
    ((¬ ∃ a : A, ∀ x : A, same (ψ a x) (f (ψ x x))) ∧
      ∃ p : A → B, Admissible p ∧ ¬ Becoming.Diagonal.Says same ψ p) :=
  ⟨ReflectiveCapture.reflective_competing_clocks_iff C,
   ReflectiveCapture.lawvere_reflective_blind_spot hMoves ψ hReal⟩

/-! ## Pillar 3: Revocable Scaffolding & Anti-Atrophy Education Theorem -/

/-- A coupled educational/assistive scaffolding setup over an autonomous learner process `baseProc`
and an assisted/coupled human–AI process `coupledProc` linked by projection `proj : C → S`. -/
structure EducationScaffold (S : Type u) (A : Type v) (C : Type w) (B : Type z) where
  baseProc : Process S A
  coupledProc : Process C B
  proj : C → S
  indepGuard : S → Prop
  targets : (S → Prop) → Prop
  s₀ : S
  c₀ : C

/-- **Revocable Scaffolding Preserves Autonomy & Open Future
(`revocable_scaffold_preserves_autonomy_and_open_future`):**
If an autonomous learner starts inside `Viability.Kernel baseProc indepGuard s₀` with
`OpenFuture baseProc targets s₀`, and the coupled scaffold is revocable (from any reachable
coupled state `c`, the learner can withdraw to `c_ret` projecting into `Reach baseProc s₀` with
autonomous paths lifting back), then:
(1) `coupledProc` preserves `OpenFuture` for all lifted targets;
(2) from EVERY reachable coupled state `c`, withdrawing to `c_ret` preserves eternal autonomous
    `Viability.Kernel baseProc indepGuard (proj c_ret)` without needing the scaffold. -/
theorem revocable_scaffold_preserves_autonomy_and_open_future
    {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    (sc : EducationScaffold S A C B)
    (hOpen : ReflectiveCapture.OpenFuture sc.baseProc sc.targets sc.s₀)
    (hKern : Viability.Kernel sc.baseProc sc.indepGuard sc.s₀)
    (hRevocable : ∀ c, Reach sc.coupledProc sc.c₀ c →
      ∃ c_ret, Reach sc.coupledProc c c_ret ∧
        Reach sc.baseProc sc.s₀ (sc.proj c_ret) ∧
        ∀ u, Reach sc.baseProc (sc.proj c_ret) u → ∃ c_u, Reach sc.coupledProc c_ret c_u ∧ sc.proj c_u = u) :
    ReflectiveCapture.OpenFuture sc.coupledProc
      (ReflectiveCapture.liftTargets sc.proj sc.targets) sc.c₀ ∧
    (∀ c, Reach sc.coupledProc sc.c₀ c →
      ∃ c_ret, Reach sc.coupledProc c c_ret ∧
        Viability.Kernel sc.baseProc sc.indepGuard (sc.proj c_ret)) := by
  refine ⟨ReflectiveCapture.openFuture_preserved_under_revocable_handoff
    sc.proj hOpen hRevocable, fun c hReachC => ?_⟩
  obtain ⟨c_ret, hRet, hBaseReach, _⟩ := hRevocable c hReachC
  refine ⟨c_ret, hRet, fun u hu => hKern u (hBaseReach.trans hu)⟩

/-- Unconstrained revocable product scaffold on `Bool × Bool`: at every state, withdrawal back to
`(false, false)` remains reachable in one step. -/
def revocableScaffoldProcess : Process (Bool × Bool) Unit :=
  ⟨fun _ _ _ => True⟩

def revocableBoolScaffold : EducationScaffold Bool Unit (Bool × Bool) Unit where
  baseProc := ReflectiveCapture.openBoolProcess
  coupledProc := revocableScaffoldProcess
  proj := Prod.fst
  indepGuard := fun _ => True
  targets := ReflectiveCapture.boolTargets
  s₀ := false
  c₀ := (false, false)

/-- **Scaffold Dichotomy Witness (`scaffold_dichotomy_witness`):**
Both `irrevCoupledProcess` (dependency-lock trap) and `revocableScaffoldProcess` admit the same
assisted transition `(false, false) → (true, true)` on step `0 → 1`, yet:
(1) irreversible dependency coupling permanently destroys `OpenFuture` (`¬ OpenFuture irrevCoupledProcess`);
(2) `revocableBoolScaffold` preserves BOTH `OpenFuture` AND withdrawal autonomy at every reachable state. -/
theorem scaffold_dichotomy_witness :
    (ReflectiveCapture.irrevCoupledProcess.step (false, false) () (true, true) ∧
      revocableScaffoldProcess.step (false, false) () (true, true)) ∧
    ¬ ReflectiveCapture.OpenFuture ReflectiveCapture.irrevCoupledProcess
        ReflectiveCapture.coupledBoolTargets (false, false) ∧
    (ReflectiveCapture.OpenFuture revocableBoolScaffold.coupledProc
        (ReflectiveCapture.liftTargets revocableBoolScaffold.proj revocableBoolScaffold.targets)
        revocableBoolScaffold.c₀ ∧
      ∀ c, Reach revocableBoolScaffold.coupledProc revocableBoolScaffold.c₀ c →
        ∃ c_ret, Reach revocableBoolScaffold.coupledProc c c_ret ∧
          Viability.Kernel revocableBoolScaffold.baseProc revocableBoolScaffold.indepGuard
            (revocableBoolScaffold.proj c_ret)) := by
  refine ⟨⟨trivial, trivial⟩,
    ReflectiveCapture.openFuture_lost_under_irreversible_coupling.2.2.2, ?_⟩
  refine revocable_scaffold_preserves_autonomy_and_open_future revocableBoolScaffold
    (ReflectiveCapture.openBoolProcess_openFuture false) (fun _ _ => trivial) ?_
  intro c _
  refine ⟨(false, false), Reach.of_step (a := ()) trivial, Reach.refl _ _, fun u _ => ?_⟩
  exact ⟨(u, false), Reach.of_step (a := ()) trivial, rfl⟩

/-! ## Pillar 4: Bidirectional Anti-Alienation Co-Learning Synthesis & Firewall 2 -/

/-- **Bidirectional Anti-Alienation Co-Learning Synthesis (`bidirectional_colearning_escapes_alienation`):**
Integrates the four structural pillars keeping human–AI co-learning viable and open:
1. Compositional transfer with execution headroom (`CodeAcquisition.novel_execution`);
2. External peer dissent repairs collapsed teacher imitation (`ResponseLearning.peer_repairs`),
   whereas eliminating outside witnesses preserves the imposed lock forever (`SharedCodes.outside_needed`);
3. Unannounced private challenges catch sycophantic/channel-blind facades before collapse while
   preserving honest `Viability.Kernel` (`PerformativeRecognition.private_challenge_catches_facade_before_collapse`);
4. Any certified stage with live headroom admits an anchored, kernel-preserving, non-sealing
   extension (`OpenOntology.open_ontology_universal_non_sealing`). -/
theorem bidirectional_colearning_escapes_alienation
    {I M F : Type u} [DecidableEq I] [DecidableEq M]
    (adopt : (M → F) → (M → F) → M → Bool)
    (r : Run (SharedCodes.process adopt)) {n : Nat}
    {G : I → Bool} {c : M → F} {m : M}
    (hImp : ∀ j, G j = true → r.state n j m = c m)
    (hOut : ∀ j, G j = false → r.state n j m = c m)
    (expected : Bool → Bool) (hDiff : expected true ≠ expected false)
    (facadePolicy : Bool → Bool) (hBlind : facadePolicy true = facadePolicy false)
    {s : PerformativeRecognition.PlantState} (hs : PerformativeRecognition.plantGuard s)
    (O : OpenOntology.OntologyStage.{u}) (s₀ : O.State)
    (hKern : Viability.Kernel O.proc O.fullGuard s₀)
    (hHeadroom : ∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀) :
    (CodeAcquisition.execute (CodeAcquisition.train CodeAcquisition.usual (CodeAcquisition.initial 11))
      CodeAcquisition.novel = some ([false, false, true], 0)) ∧
    ((ResponseLearning.misleadingPeer.installed = some RouteFormation.duplicated ∧
      ResponseLearning.revisedPeer.installed = some (RouteFormation.programFor RouteFormation.collapsed) ∧
      RouteFormation.respond ResponseLearning.revisedPeer RouteFormation.further =
        some ([false, false, false], 5)) ∧
      (∀ k i, r.state (n + k) i m = c m)) ∧
    ((∃ ch : Bool,
        PerformativeRecognition.auditCatches expected ch (facadePolicy ch) = true ∧
        1 ≤ s.sub ∧
        1 ≤ (PerformativeRecognition.challengeStep expected ch (facadePolicy ch) true s).sub ∧
        (2 ≤ s.sub → 1 ≤ (PerformativeRecognition.plantStep s (.drain 1)).sub)) ∧
      (∀ ch : Bool,
        PerformativeRecognition.auditCatches expected ch (expected ch) = false ∧
        Viability.Kernel (PerformativeRecognition.honestChallengeProc expected ch)
          PerformativeRecognition.plantGuard s)) ∧
    (let O' := OpenOntology.nonSealingExtensionStage O s₀
     let ext := OpenOntology.nonSealingExtensionRefining O s₀
     ∃ h : OpenOntology.AdmissibleHandoff O O' s₀ (.inl s₀) 0,
       h.pullback = ext.pullback ∧
       ¬ OpenOntology.SealingConstraint ext ∧
       Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
       Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
       Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit) ∧
       O.anchorGuard (h.pullback.projState (.inl s₀)) ∧
       O.anchorGuard (h.pullback.projState (.inr PUnit.unit))) :=
  ⟨CodeAcquisition.novel_execution,
   ⟨ResponseLearning.peer_repairs, fun k i => SharedCodes.outside_needed r hImp hOut k i⟩,
   PerformativeRecognition.private_challenge_catches_facade_before_collapse
     expected hDiff facadePolicy hBlind hs,
   OpenOntology.open_ontology_universal_non_sealing O s₀ hKern hHeadroom⟩

/-- **Firewall 2 — Co-Learning Mechanics Never Entail Normative Ends
(`colearning_mechanics_never_entail_normative_ends`):**
Even when an anti-alienation co-learning/scaffold law holds mechanically (`law d v`) independently of
evaluative parameter `v : V`, it never entails normative worth commitments (`Worth v`). -/
theorem colearning_mechanics_never_entail_normative_ends {D : Type u} {V : Type v}
    (law : D → V → Prop) (hIndep : ParamIndep law)
    (Worth : V → Prop) {d : D} {v v₀ : V}
    (hHolds : law d v) (hFails : ¬ Worth v₀) :
    ¬ (∀ d' v', law d' v' → Worth v') :=
  hIndep.cannot_entail hHolds hFails

/-- Concrete Firewall-2 witness for revocable scaffolding: mechanical preservation of `OpenFuture`
and withdrawal `Viability.Kernel` on `revocableBoolScaffold` never entails normative worth
commitments (`∀ g, revocableBoolScaffold.targets g → deserves g`). -/
theorem revocable_scaffold_never_entails_normative_ends :
    ¬ ∀ (deserves : (Bool → Prop) → Prop),
      (ReflectiveCapture.OpenFuture revocableBoolScaffold.coupledProc
        (ReflectiveCapture.liftTargets revocableBoolScaffold.proj revocableBoolScaffold.targets)
        revocableBoolScaffold.c₀ ∧
       ∀ c, Reach revocableBoolScaffold.coupledProc revocableBoolScaffold.c₀ c →
         ∃ c_ret, Reach revocableBoolScaffold.coupledProc c c_ret ∧
           Viability.Kernel revocableBoolScaffold.baseProc revocableBoolScaffold.indepGuard
             (revocableBoolScaffold.proj c_ret)) →
      ∀ g, revocableBoolScaffold.targets g → deserves g :=
  fun h =>
    colearning_mechanics_never_entail_normative_ends
      (fun (_ : Unit) (_ : (Bool → Prop) → Prop) =>
        ReflectiveCapture.OpenFuture revocableBoolScaffold.coupledProc
          (ReflectiveCapture.liftTargets revocableBoolScaffold.proj revocableBoolScaffold.targets)
          revocableBoolScaffold.c₀ ∧
        ∀ c, Reach revocableBoolScaffold.coupledProc revocableBoolScaffold.c₀ c →
          ∃ c_ret, Reach revocableBoolScaffold.coupledProc c c_ret ∧
            Viability.Kernel revocableBoolScaffold.baseProc revocableBoolScaffold.indepGuard
              (revocableBoolScaffold.proj c_ret))
      (paramIndep_of_dynamics (fun _ : Unit =>
        ReflectiveCapture.OpenFuture revocableBoolScaffold.coupledProc
          (ReflectiveCapture.liftTargets revocableBoolScaffold.proj revocableBoolScaffold.targets)
          revocableBoolScaffold.c₀ ∧
        ∀ c, Reach revocableBoolScaffold.coupledProc revocableBoolScaffold.c₀ c →
          ∃ c_ret, Reach revocableBoolScaffold.coupledProc c c_ret ∧
            Viability.Kernel revocableBoolScaffold.baseProc revocableBoolScaffold.indepGuard
              (revocableBoolScaffold.proj c_ret)))
      (fun deserves => ∀ g, revocableBoolScaffold.targets g → deserves g)
      (d := ()) (v := fun _ => True) (v₀ := fun _ => False)
      scaffold_dichotomy_witness.2.2
      (fun hFail => hFail (fun b => b = false) (Or.inl rfl))
      (fun _ => h)

end HumanAICoLearning.Core
