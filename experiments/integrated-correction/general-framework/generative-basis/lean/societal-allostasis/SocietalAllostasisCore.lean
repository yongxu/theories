import ProjectionAudit.Core
import ProjectionAudit.SeamAndTurn
import ProjectionAudit.TwoProjections
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.Handoff
import Becoming.EvaluativeIndependence
import Becoming.PremiseRecognition
import Becoming.Boundaries
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
SA1: situational steering and four dimensions of societal allostasis.
These are explicit discrete models and conditional certificates, not empirical
classifications of societies. The normative voice parameter is supplied separately.
Orbit machinery is reused from Viability.iterMap and reach_detProcess_iterMap.
-/
namespace SocietalAllostasis

open Becoming Generative
open ConstructiveSynthesis.ReflectiveCapture

/-- A reusable join: local safety and reachable target witnesses imply both
eternal safety and AG EF. Targets need not equal the safety predicate. -/
theorem region_kernel_open {S A : Type} (P : Process S A) (safe : S → Prop)
    (targets : (S → Prop) → Prop) (inv : Invariant P safe)
    (offer : ∀ s, safe s → ∀ g, targets g → ∃ u, Reach P s u ∧ g u)
    {s : S} (hs : safe s) :
    Viability.Kernel P safe s ∧ OpenFuture P targets s := by
  have kept := (Viability.Certificate.mk (fun _ h => h) inv).kernel hs
  exact ⟨kept, fun t ht g hg => offer t (kept t ht) g hg⟩

set_option genInjectivity false in
structure SocState where
  red : Nat
  coup : Nat
  hor : Nat
  mFloor : Nat
  voice : Nat
  res : Nat

def InDance (s : SocState) : Prop :=
  s.red = 2 ∧ s.coup = 2 ∧ 1 ≤ s.hor ∧ s.hor ≤ 2 ∧
    s.mFloor = 1 ∧ s.voice = 1 ∧ s.mFloor ≤ s.res
def RigidQuad (s : SocState) : Prop := s.red = 0 ∧ s.coup = 4
def FragQuad (s : SocState) : Prop := s.red = 4 ∧ s.coup = 0

inductive SituationQuad where
  | rigid | balanced | fragmented
  deriving DecidableEq

def dance (h : Nat) : SocState := ⟨2, 2, h, 1, 1, 3⟩
def rigid : SocState := ⟨0, 4, 1, 1, 0, 3⟩
def fragmented : SocState := ⟨4, 0, 1, 1, 1, 3⟩
def fatal : SocState := ⟨0, 0, 0, 1, 0, 0⟩
def situationState (q : SituationQuad) : SocState :=
  match q with
  | .rigid => rigid
  | .balanced => dance 1
  | .fragmented => fragmented

/-- Within the dance either horizon remains revisitable; outside it the
unreformed state is absorbing. -/
def civicProcess : Process SocState Unit :=
  ⟨fun s _ t => (InDance s ∧ InDance t) ∨ t = s⟩
def civicTargets (g : SocState → Prop) : Prop :=
  ∃ h, (h = 1 ∨ h = 2) ∧ ∀ s, g s ↔ InDance s ∧ s.hor = h
def CivicSuccess (s : SocState) : Prop :=
  Viability.Kernel civicProcess InDance s ∧ OpenFuture civicProcess civicTargets s

def dance_mem (h : Nat) (hh : h = 1 ∨ h = 2) : InDance (dance h) := by
  rcases hh with rfl | rfl <;> exact ⟨rfl, rfl, by decide, by decide, rfl, rfl, by decide⟩

theorem five_axis_dance_each_coordinate_matters :
    InDance (dance 1) ∧
    ¬ InDance { dance 1 with red := 0 } ∧
    ¬ InDance { dance 1 with coup := 4 } ∧
    ¬ InDance { dance 1 with hor := 0 } ∧
    ¬ InDance { dance 1 with mFloor := 0 } ∧
    ¬ InDance { dance 1 with voice := 0 } :=
  ⟨dance_mem 1 (.inl rfl), fun h => Nat.noConfusion h.1,
    fun h => (by decide : (4 : Nat) ≠ 2) h.2.1, fun h => Nat.not_succ_le_zero 0 h.2.2.1,
    fun h => Nat.noConfusion h.2.2.2.2.1, fun h => Nat.noConfusion h.2.2.2.2.2.1⟩

def dance_success {s : SocState} (hs : InDance s) : CivicSuccess s :=
  region_kernel_open civicProcess InDance civicTargets
    (fun _ _ _ step held => match step with
      | .inl h => h.2
      | .inr h => h ▸ held)
    (fun _ held _ ⟨h, hh, hg⟩ =>
      ⟨dance h, Reach.of_step (a := ()) (.inl ⟨held, dance_mem h hh⟩),
        (hg (dance h)).mpr ⟨dance_mem h hh, rfl⟩⟩) hs

def trapped_not_open {s : SocState} (hs : ¬ InDance s) :
    ¬ OpenFuture civicProcess civicTargets s := by
  intro ho
  obtain ⟨u, hu, hgu⟩ := ho s (Reach.refl _ _) (fun t => InDance t ∧ t.hor = 1)
    ⟨1, .inl rfl, fun _ => Iff.rfl⟩
  have inv : Invariant civicProcess (fun t => t = s) := by
    intro x _ y step hx
    cases step with
    | inl h => exact False.elim (hs (hx ▸ h.1))
    | inr h => exact h.trans hx
  exact hs ((inv.reach hu rfl) ▸ hgu.1)

def fatal_failure : ¬ Viability.Kernel civicProcess InDance fatal ∧
    ¬ OpenFuture civicProcess civicTargets fatal := by
  have bad : ¬ InDance fatal := fun h => Nat.noConfusion h.1
  exact ⟨fun h => bad (h _ (Reach.refl _ _)), trapped_not_open bad⟩

def centralizeCoordinate (s : SocState) : SocState :=
  if s.coup = 0 then dance 1 else fatal
def deregulatePluralize (s : SocState) : SocState :=
  if s.coup = 4 then dance 1 else fatal
def steer (s : SocState) : SocState :=
  if s.coup = 0 then centralizeCoordinate s
  else if s.coup = 4 then deregulatePluralize s else s
def verbal (_ : SituationQuad) : Unit := ()
def centralWorks (q : SituationQuad) : Prop :=
  CivicSuccess (centralizeCoordinate (situationState q))
def pluralWorks (q : SituationQuad) : Prop :=
  CivicSuccess (deregulatePluralize (situationState q))

theorem slogan_fiber_split_across_quadrants :
    ProjectionAudit.Situational verbal centralWorks ∧
    ¬ ProjectionAudit.VerbalInvariant verbal centralWorks ∧
    ProjectionAudit.StructuralTurn verbal (fun q => q = .fragmented) centralWorks ∧
    ProjectionAudit.Situational verbal pluralWorks ∧
    ¬ ProjectionAudit.VerbalInvariant verbal pluralWorks ∧
    ProjectionAudit.StructuralTurn verbal (fun q => q = .rigid) pluralWorks ∧
    centralWorks .fragmented ∧ pluralWorks .rigid ∧
    (¬ Viability.Kernel civicProcess InDance (centralizeCoordinate rigid) ∧
      ¬ OpenFuture civicProcess civicTargets (centralizeCoordinate rigid)) ∧
    (¬ Viability.Kernel civicProcess InDance (deregulatePluralize fragmented) ∧
      ¬ OpenFuture civicProcess civicTargets (deregulatePluralize fragmented)) := by
  have good : CivicSuccess (dance 1) := dance_success (dance_mem 1 (.inl rfl))
  have c : centralWorks .fragmented := good
  have p : pluralWorks .rigid := good
  have nc : ¬ centralWorks .rigid := fun h => fatal_failure.1 h.1
  have np : ¬ pluralWorks .fragmented := fun h => fatal_failure.1 h.1
  have ci : ¬ ProjectionAudit.VerbalInvariant verbal centralWorks := by
    intro ⟨cert, hc⟩
    exact (ProjectionAudit.situational_refutes_verbal_cert (verbal := verbal) (x₁ := .fragmented) (x₂ := .rigid) rfl c nc cert).2.2
      ⟨fun x h => (hc x).mpr h, fun x h => (hc x).mp h⟩
  have pi : ¬ ProjectionAudit.VerbalInvariant verbal pluralWorks := by
    intro ⟨cert, hc⟩
    exact (ProjectionAudit.situational_refutes_verbal_cert (verbal := verbal) (x₁ := .rigid) (x₂ := .fragmented) rfl p np cert).2.2
      ⟨fun x h => (hc x).mpr h, fun x h => (hc x).mp h⟩
  exact ⟨⟨.fragmented, .rigid, rfl, c, nc⟩, ci, ⟨.fragmented, .rigid, rfl, rfl, by decide, c, nc⟩,
    ⟨.rigid, .fragmented, rfl, p, np⟩, pi, ⟨.rigid, .fragmented, rfl, rfl, by decide, p, np⟩,
    c, p, fatal_failure, fatal_failure⟩

theorem slogan_split_localizes_situation_axis :
    ∃ i : Fin 1, (fun (_ : Fin 1) (q : SituationQuad) => q) i .fragmented ≠
      (fun (_ : Fin 1) (q : SituationQuad) => q) i .rigid :=
  ProjectionAudit.situational_localizes_dropped_coord verbal (fun _ q => q)
    (fun a b => inferInstanceAs (Decidable (a = b)))
    (fun _ _ _ h => h ⟨0, by decide⟩) rfl
    (show centralWorks .fragmented from dance_success (dance_mem 1 (.inl rfl)))
    (show ¬ centralWorks .rigid from fun h => fatal_failure.1 h.1)

theorem situational_steering_certifies_both_quadrants :
    ProjectionAudit.VerbalInvariant (fun q => (verbal q, q)) centralWorks ∧
    (∀ s, RigidQuad s ∨ FragQuad s → CivicSuccess (steer s)) := by
  have wide := ProjectionAudit.widening_by_dropped_restores_exactness
    (ProjectionAudit.VerbalProjection.mk verbal (fun q => q))
    (fun _ _ _ h => h) (x₁ := .fragmented) (x₂ := .rigid) rfl
    (show centralWorks .fragmented from dance_success (dance_mem 1 (.inl rfl)))
    (show ¬ centralWorks .rigid from fun h => fatal_failure.1 h.1)
  refine ⟨wide.1, ?_⟩
  intro s h
  have good := dance_success (dance_mem 1 (.inl rfl))
  rcases h with h | h
  · unfold steer centralizeCoordinate deregulatePluralize
    rw [h.2]
    exact good
  · unfold steer centralizeCoordinate deregulatePluralize
    rw [h.2]
    exact good

/-- The explicit normative choice is read by the action, not manufactured by
the descriptive certificate. A zero voice parameter silences the minority. -/
def ShengSheng (v : Nat) : Prop := v = 1
def directedSteer (s : SocState) (v : Nat) : SocState :=
  { steer s with voice := v }
def Situation (s : SocState) : Prop := RigidQuad s ∨ FragQuad s
def Prescription (p : SocState × Nat) : Prop := Situation p.1 ∧ ShengSheng p.2
def diagnosed : ProjectionAudit.ReasoningStep (SocState × Nat) :=
  ⟨Prescription, fun p => InDance (steer p.1) ∧ ShengSheng p.2,
    fun p h => ⟨(situational_steering_certifies_both_quadrants.2 p.1 h.1).1
      _ (Reach.refl _ _), h.2⟩⟩
def protectedStep : ProjectionAudit.ReasoningStep (SocState × Nat) :=
  ⟨diagnosed.post, fun p => CivicSuccess (directedSteer p.1 p.2),
    fun _ h => dance_success
      ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1,
        h.2, h.1.2.2.2.2.2.2⟩⟩
def audited : ProjectionAudit.ReasoningStep (SocState × Nat) :=
  ⟨protectedStep.post, fun p => InDance (directedSteer p.1 p.2) ∧
    OpenFuture civicProcess civicTargets (directedSteer p.1 p.2),
    fun _ h => ⟨h.1 _ (Reach.refl _ _), h.2⟩⟩
def action : ProjectionAudit.ReasoningStep (SocState × Nat) :=
  ⟨audited.post, fun p => CivicSuccess (directedSteer p.1 p.2) ∧
    (directedSteer p.1 p.2).voice = 1,
    fun _ h => ⟨⟨(dance_success h.1).1, h.2⟩, h.1.2.2.2.2.2.1⟩⟩

theorem prescriptive_chain_sound_and_firewall2_honest :
    ProjectionAudit.ChainAligned diagnosed [protectedStep, audited, action] ∧
    (∀ p, Prescription p → CivicSuccess (directedSteer p.1 p.2) ∧
      (directedSteer p.1 p.2).voice = 1) ∧
    ¬ (∀ s v, (Situation s ∧ CivicSuccess (steer s)) →
      (directedSteer s v).voice = 1) := by
  have seams : ProjectionAudit.ChainAligned diagnosed [protectedStep, audited, action] :=
    ⟨fun _ h => h, fun _ h => h, fun _ h => h, trivial⟩
  refine ⟨seams, ProjectionAudit.chain_sound diagnosed [protectedStep, audited, action] seams, ?_⟩
  exact (ProjectionAudit.evaluative_turn_smuggling_refuted
    (law := fun s (_ : Nat) => Situation s ∧ CivicSuccess (steer s))
    (Target := fun s v => (directedSteer s v).voice = 1)
    (fun _ _ _ h => h)
    (d := rigid) (v := 1) ⟨.inl ⟨rfl, rfl⟩,
      situational_steering_certifies_both_quadrants.2 rigid (.inl ⟨rfl, rfl⟩)⟩
    (v₀ := 0) (by decide)).2

def sub_below_positive_floor {r cost floor : Nat} (positive : 0 < floor)
    (below : r < floor + cost) : r - cost < floor := by
  cases Nat.le_total cost r with
  | inl h =>
    exact CoreHelpers.sub_lt_of_lt_add (Nat.le_refl cost) h
      ((Nat.add_comm floor cost) ▸ below)
  | inr h => exact (Becoming.sub_eq_zero_of_le h).symm ▸ positive

/-! Drifting environment. Each step replenishes a reserve to floor + redundancy
before the same exogenous shock is charged. The shock bound is an assumption;
an observation prefix cannot establish it forever. -/
set_option genInjectivity false in
structure Environment where
  base : Nat
  drift : Nat
  bandRadius : Nat
  floor : Nat
  shock : Nat → Nat

def envCenter (e : Environment) (t : Nat) : Nat := e.base + e.drift * t
def natDist (a b : Nat) : Nat := (a - b) + (b - a)

set_option genInjectivity false in
structure TrackingState where
  clock : Nat
  position : Nat
  reserve : Nat

def movingBand (e : Environment) (s : TrackingState) : Prop :=
  natDist s.position (envCenter e s.clock) ≤ e.bandRadius ∧ e.floor ≤ s.reserve
def trackingStep (e : Environment) (track : Bool) (red : Nat)
    (s : TrackingState) : TrackingState :=
  ⟨s.clock + 1, if track then envCenter e (s.clock + 1) else s.position,
    e.floor + red - e.shock s.clock⟩
def trackingStart (e : Environment) : TrackingState := ⟨0, envCenter e 0, e.floor⟩
def futureTimes {S : Type} (safe : S → Prop) (clock : S → Nat)
    (g : S → Prop) : Prop := ∃ n, ∀ s, g s ↔ safe s ∧ n ≤ clock s

/-- The old deterministic orbit yields arbitrarily late safe targets. -/
theorem clock_progress_open {S : Type} (f : S → S) (clock : S → Nat)
    (safe : S → Prop) (tick : ∀ s, clock (f s) = clock s + 1)
    {s : S} (hk : Viability.Kernel (detProcess f) safe s) :
    OpenFuture (detProcess f) (futureTimes safe clock) s := by
  have advance : ∀ n x, clock (Viability.iterMap f n x) = clock x + n := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Viability.iterMap_succ_apply, tick, ih, Nat.add_assoc]
  intro t ht g ⟨n, hg⟩
  have path := Viability.reach_detProcess_iterMap f n t
  refine ⟨_, path, (hg _).mpr ⟨hk _ (ht.trans path), ?_⟩⟩
  rw [advance]
  exact Nat.le_add_left _ _

theorem static_homeostasis_breaks_under_environment_drift
    (e : Environment) (red x t : Nat)
    (beyond : x + e.bandRadius < envCenter e t) :
    ¬ Viability.Kernel (detProcess (trackingStep e false red)) (movingBand e)
      ⟨0, x, e.floor⟩ := by
  have orbit : ∀ n, (Viability.iterMap (trackingStep e false red) n
      ⟨0, x, e.floor⟩).clock = n ∧
      (Viability.iterMap (trackingStep e false red) n ⟨0, x, e.floor⟩).position = x := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [Viability.iterMap_succ_apply]
      exact ⟨congrArg (fun k => k + 1) ih.1, ih.2⟩
  intro hk
  have h := (hk _ (Viability.reach_detProcess_iterMap _ t _)).1
  unfold movingBand at hk
  change natDist _ (envCenter e _) ≤ e.bandRadius at h
  rw [(orbit t).1, (orbit t).2] at h
  have centerBound := PremiseRecognition.le_add_distNat_right x (envCenter e t)
  exact Nat.not_le_of_lt beyond
    (Nat.le_trans centerBound (Nat.add_le_add_left h x))

theorem monoculture_efficiency_collapses_on_first_offmodel_shock
    (e : Environment) (positiveFloor : 0 < e.floor) (shock : 0 < e.shock 0) :
    (trackingStep e true 0 (trackingStart e)).reserve < e.floor ∧
    ¬ Viability.Kernel (detProcess (trackingStep e true 0)) (movingBand e) (trackingStart e) := by
  have loss : (trackingStep e true 0 (trackingStart e)).reserve < e.floor := by
    change e.floor + 0 - e.shock 0 < e.floor
    exact sub_below_positive_floor positiveFloor (Nat.add_lt_add_left shock e.floor)
  exact ⟨loss, fun hk => Nat.not_le_of_lt loss
    (hk _ (Reach.of_step (a := ()) rfl)).2⟩

theorem allostatic_dance_tracks_drifting_viable_band
    (e : Environment) (red : Nat) (capacity : ∀ t, e.shock t ≤ red) :
    (∀ t, movingBand e (Viability.iterMap (trackingStep e true red) t (trackingStart e))) ∧
    Viability.Kernel (detProcess (trackingStep e true red)) (movingBand e) (trackingStart e) ∧
    OpenFuture (detProcess (trackingStep e true red))
      (futureTimes (movingBand e) TrackingState.clock) (trackingStart e) := by
  have safeStep : ∀ s, movingBand e (trackingStep e true red s) := by
    intro s
    constructor
    · change natDist (envCenter e (s.clock + 1)) (envCenter e (s.clock + 1)) ≤ _
      unfold natDist
      rw [Nat.sub_self, Nat.zero_add]
      exact Nat.zero_le _
    · change e.floor ≤ e.floor + red - e.shock s.clock
      exact Naturals.le_sub_of_add_le
        ((Nat.add_comm e.floor (e.shock s.clock)) ▸ Nat.add_le_add_left (capacity s.clock) e.floor)
  have initial : movingBand e (trackingStart e) := by
    constructor
    · change natDist (envCenter e 0) (envCenter e 0) ≤ _
      unfold natDist
      rw [Nat.sub_self, Nat.zero_add]
      exact Nat.zero_le _
    · exact Nat.le_refl _
  have cert : Viability.Certificate (detProcess (trackingStep e true red))
      (movingBand e) (movingBand e) :=
    ⟨fun _ h => h, fun _ _ _ step _ => step ▸ safeStep _⟩
  have hk := cert.kernel initial
  exact ⟨(Viability.kernel_detProcess_iff_iterMap _ _ _).mp hk, hk,
    clock_progress_open _ TrackingState.clock _ (fun _ => rfl) hk⟩

/-- Same environment, same initial reserve, unbounded positive drift. The
capacity and first-shock conditions are shared by all three comparisons. -/
theorem static_vs_monoculture_vs_allostatic_dance_trichotomy
    (e : Environment) (red : Nat) (drifting : 0 < e.drift)
    (positiveFloor : 0 < e.floor) (shock : 0 < e.shock 0)
    (capacity : ∀ t, e.shock t ≤ red) :
    ¬ Viability.Kernel (detProcess (trackingStep e false red)) (movingBand e) (trackingStart e) ∧
    ¬ Viability.Kernel (detProcess (trackingStep e true 0)) (movingBand e) (trackingStart e) ∧
    Viability.Kernel (detProcess (trackingStep e true red)) (movingBand e) (trackingStart e) ∧
    OpenFuture (detProcess (trackingStep e true red))
      (futureTimes (movingBand e) TrackingState.clock) (trackingStart e) := by
  have growth : e.bandRadius + 1 ≤ e.drift * (e.bandRadius + 1) :=
    Nat.le_mul_of_pos_left _ drifting
  have beyond : envCenter e 0 + e.bandRadius < envCenter e (e.bandRadius + 1) := by
    unfold envCenter
    rw [Nat.mul_zero, Nat.add_zero]
    exact Nat.add_lt_add_left growth e.base
  exact ⟨static_homeostasis_breaks_under_environment_drift e red _ _ beyond,
    (monoculture_efficiency_collapses_on_first_offmodel_shock e positiveFloor shock).2,
    (allostatic_dance_tracks_drifting_viable_band e red capacity).2⟩

/-! Three scales. Regime 0 is the scalar race; regimes 1 and 2 are distinct
cooperative institutional arrangements. Micro trust and meso incentives jointly
control the substrate debit. A decree without grounded feedback is exploitable. -/
set_option genInjectivity false in
structure NestedSociety where
  microGrounded : Bool
  mesoRegime : Nat
  macroSub : Nat

def NestedSafe (floor : Nat) (s : NestedSociety) : Prop := floor ≤ s.macroSub
def NestedAligned (floor : Nat) (s : NestedSociety) : Prop :=
  s.microGrounded = true ∧ (s.mesoRegime = 1 ∨ s.mesoRegime = 2) ∧ NestedSafe floor s
/-- The zero-sum race amplifies gross extraction to twice the stock plus one;
ungrounded agents under a formal cooperative rule can extract the whole stock. -/
def nestedDebit (s : NestedSociety) : Nat :=
  if s.mesoRegime = 0 then 2 * s.macroSub + 1
  else if s.microGrounded = false then s.macroSub else 0
def nestedCrash (s : NestedSociety) : NestedSociety :=
  ⟨false, s.mesoRegime, s.macroSub - nestedDebit s⟩
def nestedProcess (floor : Nat) : Process NestedSociety Unit :=
  ⟨fun s _ t =>
    (NestedAligned floor s ∧ NestedAligned floor t ∧ t.macroSub = s.macroSub) ∨
    ((s.mesoRegime = 0 ∨ s.microGrounded = false) ∧ t = nestedCrash s)⟩
def nestedTargets (floor : Nat) (g : NestedSociety → Prop) : Prop :=
  ∃ r, (r = 1 ∨ r = 2) ∧ ∀ s, g s ↔ NestedAligned floor s ∧ s.mesoRegime = r

theorem top_down_moral_preaching_alienated_by_meso_amplifier
    (floor stock : Nat) (positive : 0 < floor) :
    (nestedCrash ⟨true, 0, stock⟩).microGrounded = false ∧
    (nestedCrash ⟨true, 0, stock⟩).macroSub = 0 ∧
    ¬ Viability.Kernel (nestedProcess floor) (NestedSafe floor) ⟨true, 0, stock⟩ := by
  have drained : (nestedCrash ⟨true, 0, stock⟩).macroSub = 0 := by
    change stock - (2 * stock + 1) = 0
    exact Becoming.sub_eq_zero_of_le (Nat.le_trans
      (Nat.le_mul_of_pos_left stock (by decide : 0 < 2)) (Nat.le_succ _))
  refine ⟨rfl, drained, ?_⟩
  intro hk
  have h := hk _ (Reach.of_step (a := ()) (.inr ⟨.inl rfl, rfl⟩))
  change floor ≤ (nestedCrash ⟨true, 0, stock⟩).macroSub at h
  rw [drained] at h
  exact Nat.not_le_of_lt positive h

theorem institutional_rules_arbitraged_without_micro_deblinding
    (floor stock : Nat) (positive : 0 < floor) :
    ¬ Viability.Kernel (nestedProcess floor) (NestedSafe floor) ⟨false, 1, stock⟩ := by
  intro hk
  have h := hk _ (Reach.of_step (a := ()) (.inr ⟨.inr rfl, rfl⟩))
  change floor ≤ stock - stock at h
  rw [Nat.sub_self] at h
  exact Nat.not_le_of_lt positive h

theorem three_scale_aligned_coupling_preserves_kernel_and_open_future
    (floor : Nat) {s : NestedSociety} (aligned : NestedAligned floor s) :
    Viability.Kernel (nestedProcess floor) (NestedSafe floor) s ∧
    OpenFuture (nestedProcess floor) (nestedTargets floor) s := by
  have inv : Invariant (nestedProcess floor) (NestedAligned floor) := by
    intro x _ y step hx
    rcases step with h | h
    · exact h.2.1
    · rcases h.1 with bad | bad
      · rcases hx.2.1 with hr | hr
        · exact False.elim (Nat.noConfusion (bad.symm.trans hr))
        · exact False.elim (Nat.noConfusion (bad.symm.trans hr))
      · rw [hx.1] at bad
        cases bad
  have result := region_kernel_open (nestedProcess floor) (NestedAligned floor)
    (nestedTargets floor) inv (fun x hx _ ⟨r, hr, hg⟩ =>
      ⟨⟨true, r, x.macroSub⟩,
        Reach.of_step (a := ()) (.inl ⟨hx, ⟨rfl, hr, hx.2.2⟩, rfl⟩),
        (hg _).mpr ⟨⟨rfl, hr, hx.2.2⟩, rfl⟩⟩) aligned
  exact ⟨fun t ht => (result.1 t ht).2.2, result.2⟩

theorem nested_three_scale_necessity_separation (floor stock : Nat)
    (positive : 0 < floor) (headroom : floor ≤ stock) :
    ¬ Viability.Kernel (nestedProcess floor) (NestedSafe floor) ⟨true, 0, stock⟩ ∧
    ¬ Viability.Kernel (nestedProcess floor) (NestedSafe floor) ⟨false, 1, stock⟩ ∧
    Viability.Kernel (nestedProcess floor) (NestedSafe floor) ⟨true, 1, stock⟩ ∧
    OpenFuture (nestedProcess floor) (nestedTargets floor) ⟨true, 1, stock⟩ :=
  ⟨(top_down_moral_preaching_alienated_by_meso_amplifier floor stock positive).2.2,
    institutional_rules_arbitraged_without_micro_deblinding floor stock positive,
    three_scale_aligned_coupling_preserves_kernel_and_open_future floor
      ⟨rfl, .inl rfl, headroom⟩⟩

/-! Transition costs. Stage shocks are transient: between stages the reserve
is replenished to r0. This explicit recovery premise is what makes staging
different from charging the total big-bang cost at once. -/
def stagedReserve (r0 stageShock n : Nat) : Nat := if n = 0 then r0 else r0 - stageShock
def remaining (stages n : Nat) : Nat := stages - n
def delayedReserve (r0 delay preDrift : Nat) : Nat := r0 - delay * preDrift
def targetAfterShock (stageShock r : Nat) : Nat := r - stageShock
/-- The target regime pays its entry shock once and is stationary thereafter.
The Boolean records whether the transition has already completed. -/
def reformStep (stageShock : Nat) (s : Bool × Nat) : Bool × Nat :=
  (true, if s.1 then s.2 else targetAfterShock stageShock s.2)

theorem late_turn_exceeds_headroom_and_crashes
    (r0 delay preDrift floor stageShock : Nat) (positive : 0 < floor)
    (late : r0 - delay * preDrift < floor + stageShock) :
    targetAfterShock stageShock (delayedReserve r0 delay preDrift) < floor ∧
    ¬ Viability.Kernel (detProcess (reformStep stageShock)) (fun s => floor ≤ s.2)
      (false, delayedReserve r0 delay preDrift) := by
  have crash : targetAfterShock stageShock (delayedReserve r0 delay preDrift) < floor := by
    unfold targetAfterShock delayedReserve
    exact sub_below_positive_floor positive late
  exact ⟨crash, fun hk => Nat.not_le_of_lt crash (hk _ (Reach.of_step (a := ()) rfl))⟩

theorem shock_therapy_crashes_where_staged_revocable_turn_succeeds
    (r0 floor stageShock bigBangCost stages : Nat) (positive : 0 < floor)
    (headroom : floor + stageShock ≤ r0) (big : r0 < floor + bigBangCost) :
    r0 - bigBangCost < floor ∧
    (∀ n, floor ≤ stagedReserve r0 stageShock n) ∧
    (∀ n, remaining stages n ≠ 0 → remaining stages (n + 1) < remaining stages n) ∧
    (∃ n, n ≤ stages ∧ remaining stages n = 0) := by
  have progress := Handoff.handed_off_progress (fun n => remaining stages n)
    (fun _ r => r) (fun n => remaining stages n = 0)
    (fun n hn => show Nat.pred (stages - n) < stages - n from Nat.pred_lt hn)
    (fun _ _ => Nat.le_refl _)
  have finish := RenewalBound.renewal_within_rank_bound
    (remaining stages) (fun n => remaining stages n = 0)
    (fun _ => inferInstance) progress stages 0 (Nat.le_refl stages)
  refine ⟨sub_below_positive_floor positive big, ?_, progress, ?_⟩
  · intro n
    unfold stagedReserve
    split
    · exact Nat.le_trans (Nat.le_add_right floor stageShock) headroom
    · exact Naturals.le_sub_of_add_le ((Nat.add_comm floor stageShock) ▸ headroom)
  · obtain ⟨n, _, hn, done⟩ := finish
    exact ⟨n, Nat.zero_add stages ▸ hn, done⟩

/-- Staging alone does not generate headroom: without the stated between-stage
replenishment, cumulative shocks can defeat the very same one-stage margin. -/
theorem staging_without_recovery_can_exhaust_headroom
    (r0 floor cost stages : Nat) (positive : 0 < floor)
    (oneStage : floor + cost ≤ r0) (cumulative : r0 < floor + stages * cost) :
    floor ≤ r0 - cost ∧ r0 - stages * cost < floor :=
  ⟨Naturals.le_sub_of_add_le ((Nat.add_comm floor cost) ▸ oneStage), sub_below_positive_floor positive cumulative⟩

def handoffProcess : Process SocState Unit :=
  ⟨fun s _ t => civicProcess.step s () t ∨ (s = rigid ∧ InDance t)⟩
def handoffRegion (s : SocState) : Prop := InDance s ∨ s = rigid
def handoffInvariant : Invariant handoffProcess handoffRegion := by
  intro s _ t step hs
  rcases step with (h | h) | h
  · exact .inl h.2
  · exact h ▸ hs
  · exact .inl h.2
def handoffReturn {s : SocState} (hs : handoffRegion s) :
    Reach handoffProcess s (dance 1) := by
  rcases hs with hs | hs
  · exact Reach.of_step (a := ()) (.inl (.inl ⟨hs, dance_mem 1 (.inl rfl)⟩))
  · exact Reach.of_step (a := ()) (.inr ⟨hs, dance_mem 1 (.inl rfl)⟩)

theorem irrevocable_emergency_guardian_locks_vs_revocable_handoff :
    Viability.Kernel civicProcess RigidQuad rigid ∧
    ¬ OpenFuture civicProcess civicTargets rigid ∧
    Reach handoffProcess rigid (dance 1) ∧
    Viability.Kernel handoffProcess (fun s => s.mFloor ≤ s.res) rigid ∧
    OpenFuture handoffProcess civicTargets rigid := by
  have rigidBad : ¬ InDance rigid := fun h => Nat.noConfusion h.1
  have rigidInv : Invariant civicProcess (fun s => s = rigid) := by
    intro s _ t step hs
    rcases step with h | h
    · exact False.elim (rigidBad (hs ▸ h.1))
    · exact h.trans hs
  have openLift := openFuture_preserved_under_revocable_handoff
    (P := civicProcess) (Q := handoffProcess) (fun s => s)
    (c₀ := rigid) (dance_success (dance_mem 1 (.inl rfl))).2
    (fun c hc => ⟨dance 1, handoffReturn (handoffInvariant.reach hc (.inr rfl)),
      Reach.refl _ _, fun u hu => ⟨u,
        Reach.map (P := civicProcess) (Q := handoffProcess) (f := fun s => s)
          (fun _ _ _ step => Or.inl step) hu, rfl⟩⟩)
  refine ⟨(Viability.Certificate.mk (fun s hs => hs ▸ ⟨rfl, rfl⟩) rigidInv).kernel rfl,
    trapped_not_open rigidBad, handoffReturn (.inr rfl), ?_, ?_⟩
  · intro t ht
    rcases handoffInvariant.reach ht (.inr rfl) with h | h
    · exact h.2.2.2.2.2.2
    · exact h ▸ (show rigid.mFloor ≤ rigid.res by decide)
  · intro t ht g hg
    exact openLift t ht g ⟨g, hg, fun _ => Iff.rfl⟩

/-! Public ledger: two separately readable bits, all four combinations
possible. Each reader misses a different fatal state; together they determine
safety. Independence here is informational, not probabilistic. -/
def qA (s : Bool × Bool) : Bool := s.1
def qB (s : Bool × Bool) : Bool := s.2
def publicSafe (s : Bool × Bool) : Prop := s.1 = true ∧ s.2 = true
def jointAgree (s t : Bool × Bool) : Prop := qA s = qA t ∧ qB s = qB t
def jointClosed : Becoming.Kernel.Modal.Closed jointAgree publicSafe :=
  fun _ hs _ h => ⟨h.1.symm.trans hs.1, h.2.symm.trans hs.2⟩

theorem single_guardian_blind_spot_refutes_central_cert (cert : Bool → Prop) :
    ¬ ((∀ s, publicSafe s → cert (qA s)) ∧ (∀ s, cert (qA s) → publicSafe s)) :=
  (Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun s t => qA s = qA t) (PropU := publicSafe)
    (u₁ := (true, true)) (u₂ := (true, false)) rfl ⟨rfl, rfl⟩
    (fun h => Bool.noConfusion h.2) (fun s => cert (qA s))
    (fun _ h _ he => Eq.subst (motive := cert) he h)).2.2

theorem complementary_public_witnesses_eliminate_guardian_blindness :
    (∀ a b, ∃ s, qA s = a ∧ qB s = b) ∧
    (¬ ProjectionAudit.VerbalInvariant qA publicSafe) ∧
    (¬ ProjectionAudit.VerbalInvariant qB publicSafe) ∧
    (∃ s t, qA s = qA t ∧ ¬ jointAgree s t) ∧
    (∃ s t, qB s = qB t ∧ ¬ jointAgree s t) ∧
    (∀ s, publicSafe s ↔ qA s = true ∧ qB s = true) ∧
    Becoming.Kernel.Modal.Closed jointAgree publicSafe := by
  have a := Becoming.Kernel.Modal.widening_refines_separates
    (AgreeCoarse := fun s t => qA s = qA t) (AgreeWide := jointAgree)
    (PropU := publicSafe) (fun _ _ h => h.1)
    (u₁ := (true, true)) (u₂ := (true, false)) rfl ⟨rfl, rfl⟩
    (fun h => Bool.noConfusion h.2) ⟨publicSafe, jointClosed, fun _ => Iff.rfl⟩
  have b := Becoming.Kernel.Modal.widening_refines_separates
    (AgreeCoarse := fun s t => qB s = qB t) (AgreeWide := jointAgree)
    (PropU := publicSafe) (fun _ _ h => h.2)
    (u₁ := (true, true)) (u₂ := (false, true)) rfl ⟨rfl, rfl⟩
    (fun h => Bool.noConfusion h.1) ⟨publicSafe, jointClosed, fun _ => Iff.rfl⟩
  refine ⟨fun a b => ⟨(a, b), rfl, rfl⟩, ?_, ?_, a.2.2.2, b.2.2.2,
    fun _ => Iff.rfl, jointClosed⟩
  · intro ⟨cert, hc⟩
    exact a.2.1 ⟨fun s => cert (qA s), fun _ h _ he => Eq.subst (motive := cert) he h, hc⟩
  · intro ⟨cert, hc⟩
    exact b.2.1 ⟨fun s => cert (qB s), fun _ h _ he => Eq.subst (motive := cert) he h, hc⟩

open PremiseRecognition

def PublicFiniteCalm (drainMax T : Nat) : Prop :=
  ∃ trGood trBad : Nat → ConePlantState,
    (∀ t, t ≤ T → trGood t = trBad t) ∧
    conePlantPremise drainMax trGood ∧
    (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
      (trBad (T + 1 + k)).downBreach = false ∧
      (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
    (∀ m : PremiseMonitor Nat, MonitorSound (conePlantPremise drainMax) conePlantUpObs m →
      ∀ t, t ≤ T → m.refutes (tracePrefix (upStreamOf conePlantUpObs trBad) t) = false ∧
        monitorVerdict m (tracePrefix (upStreamOf conePlantUpObs trBad) t) = .u) ∧
    (∀ m : PremiseMonitor (Nat × Bool), MonitorSound (conePlantPremise drainMax) conePlantPortObs m →
      ∀ t, t ≤ T → m.refutes (tracePrefix (upStreamOf conePlantPortObs trBad) t) = false ∧
        monitorVerdict m (tracePrefix (upStreamOf conePlantPortObs trBad) t) = .u)

theorem public_infrastructure_firewall1_finite_calm_never_certifies (drainMax T : Nat) :
    PublicFiniteCalm drainMax T :=
  (passing_finite_monitors_never_entails_eternal_premise (fun t => t) drainMax T).1

def majorityBoundary (region : Bool → Prop) : Prop := region true
def inclusiveBoundary (region : Bool → Prop) : Prop := region true ∧ region false
def minorityCounted (region : Bool → Prop) : Prop := region false
def PublicBoundarySeat : Prop :=
  (¬ ∀ s (region : Bool → Prop), CivicSuccess (steer s) → minorityCounted region) ∧
  (¬ BoundaryInvariant majorityBoundary minorityCounted) ∧
  SuperTrue inclusiveBoundary minorityCounted

theorem public_infrastructure_firewall2_and_shengsheng_boundary_seat : PublicBoundarySeat := by
  have good : CivicSuccess (steer rigid) :=
    situational_steering_certifies_both_quadrants.2 rigid (.inl ⟨rfl, rfl⟩)
  refine ⟨?_, ?_, fun _ h => h.2⟩
  · intro entails
    exact EvaluativeIndependence.Independent.not_entails
      (law := fun s (_ : Bool → Prop) => CivicSuccess (steer s))
      (fun _ _ _ h => h) entails
      (v := fun _ => True) (v₀ := fun b => b = true) (fun h => Bool.noConfusion h) good
  · intro inv
    have super := (superTrue_iff
      (admissible := majorityBoundary) (claim := minorityCounted)
      ⟨fun _ => True, trivial⟩).mpr ⟨⟨fun _ => True, trivial, trivial⟩, inv⟩
    exact Bool.noConfusion (super (fun b => b = true) rfl)

/-- The synthesis retains the conditional policy outcomes and the two limits
on inference. It neither chooses the normative parameter nor recognizes a
real society as satisfying these model premises. -/
theorem societal_allostasis_core_master_theorem
    (e : Environment) (red r0 stageShock bigBangCost stages : Nat)
    (drifting : 0 < e.drift) (positive : 0 < e.floor)
    (firstShock : 0 < e.shock 0) (capacity : ∀ t, e.shock t ≤ red)
    (headroom : e.floor + stageShock ≤ r0) (big : r0 < e.floor + bigBangCost) :
    (ProjectionAudit.Situational verbal centralWorks ∧
      ¬ ProjectionAudit.VerbalInvariant verbal centralWorks) ∧
    (ProjectionAudit.Situational verbal pluralWorks ∧
      ¬ ProjectionAudit.VerbalInvariant verbal pluralWorks) ∧
    (∀ s, Situation s → CivicSuccess (steer s)) ∧
    (∀ p, Prescription p → CivicSuccess (directedSteer p.1 p.2) ∧
      (directedSteer p.1 p.2).voice = 1) ∧
    (¬ Viability.Kernel (detProcess (trackingStep e false red)) (movingBand e) (trackingStart e) ∧
      ¬ Viability.Kernel (detProcess (trackingStep e true 0)) (movingBand e) (trackingStart e) ∧
      Viability.Kernel (detProcess (trackingStep e true red)) (movingBand e) (trackingStart e) ∧
      OpenFuture (detProcess (trackingStep e true red))
        (futureTimes (movingBand e) TrackingState.clock) (trackingStart e)) ∧
    (¬ Viability.Kernel (nestedProcess e.floor) (NestedSafe e.floor) ⟨true, 0, r0⟩ ∧
      ¬ Viability.Kernel (nestedProcess e.floor) (NestedSafe e.floor) ⟨false, 1, r0⟩ ∧
      Viability.Kernel (nestedProcess e.floor) (NestedSafe e.floor) ⟨true, 1, r0⟩ ∧
      OpenFuture (nestedProcess e.floor) (nestedTargets e.floor) ⟨true, 1, r0⟩) ∧
    (r0 - bigBangCost < e.floor ∧
      (∀ n, e.floor ≤ stagedReserve r0 stageShock n) ∧
      ∃ n, n ≤ stages ∧ remaining stages n = 0) ∧
    (¬ OpenFuture civicProcess civicTargets rigid ∧
      Viability.Kernel handoffProcess (fun s => s.mFloor ≤ s.res) rigid ∧
      OpenFuture handoffProcess civicTargets rigid) ∧
    ((¬ ProjectionAudit.VerbalInvariant qA publicSafe) ∧
      (¬ ProjectionAudit.VerbalInvariant qB publicSafe) ∧
      Becoming.Kernel.Modal.Closed jointAgree publicSafe) ∧
    (∀ drainMax T, PublicFiniteCalm drainMax T) ∧ PublicBoundarySeat := by
  have slogans := slogan_fiber_split_across_quadrants
  have staging := shock_therapy_crashes_where_staged_revocable_turn_succeeds
    r0 e.floor stageShock bigBangCost stages positive headroom big
  have guardian := irrevocable_emergency_guardian_locks_vs_revocable_handoff
  have witnesses := complementary_public_witnesses_eliminate_guardian_blindness
  exact ⟨⟨slogans.1, slogans.2.1⟩, ⟨slogans.2.2.2.1, slogans.2.2.2.2.1⟩,
    situational_steering_certifies_both_quadrants.2,
    prescriptive_chain_sound_and_firewall2_honest.2.1,
    static_vs_monoculture_vs_allostatic_dance_trichotomy e red drifting positive firstShock capacity,
    nested_three_scale_necessity_separation e.floor r0 positive
      (Nat.le_trans (Nat.le_add_right e.floor stageShock) headroom),
    ⟨staging.1, staging.2.1, staging.2.2.2⟩,
    ⟨guardian.2.1, guardian.2.2.2⟩,
    ⟨witnesses.2.1, witnesses.2.2.1, witnesses.2.2.2.2.2.2⟩,
    public_infrastructure_firewall1_finite_calm_never_certifies,
    public_infrastructure_firewall2_and_shengsheng_boundary_seat⟩

end SocietalAllostasis
