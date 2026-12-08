import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Victory Without Self-Capture (`ReflexiveEpistemicGame.VictoryWithoutSelfCapture`)

Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`, zero `QuantumOperatorLayer`).

Formalizes the Victor's Dilemma ("winning without becoming the dragon" / RuleCapture / Meta-Attractor):
1. **Totalizing Victory & Emergency Ratchet (`Modal.Closed` / `Modal.Gfp` Self-Blind Basin):**
   - `totalizing_victory_locks_victor_into_closed_gfp`: given a `TotalizingPostVictoryLaw`,
     defeating an adversary inside `TotalizingBasin` (`errorChannelOpen = false`,
     `emergencyActive = true`) places the victor in a `Becoming.Kernel.Modal.Closed` and `Modal.Gfp`
     self-blind basin (`TotalizingBasin`) where `ApparentTriumphGuard` holds forever yet
     `SubstrateHealthy` is uncertifiable via coarse triumph visibility (`agree_refutes_closed_cert`)
     and `errorChannelOpen` cannot reopen.
   - `emergency_exception_ratchets_capture`: permanent emergency powers without sunset form a
     monotone `Modal.Closed` ratchet (`Viability.Kernel` on `emergencyActive = true`), making
     constitutional restoration unreachable and routing post-victory states into `TotalizingBasin`.
2. **Bounded Victory & Open Correction (Analytical Bridge from `有理、有利、有节` + Sunset + Error Channel):**
   - `bounded_victory_preserves_viability_and_open_correction`: bounded struggle with reserve
     discipline, finite sunsettable emergency countdown, and an independent error channel defeats
     the external adversary, sunsets emergency authority, preserves `Viability.Kernel`, and keeps
     post-victory error repair reachable from every reachable state.
   - `dragon_slayer_contrast_witness`: stylized concrete contrast between `totalizingDragonProc`
     (which closes `errorChannelOpen` and sets `latentRot = true`) and `boundedVictorProcess` from
     the same `initDragonCrisisState` (note the two transition rules differ in multiple fields,
     illustrating two distinct institutional regimes rather than a single-factor ablation).
3. **Dual Boundaries (`验 ⊭`, `独 ⊭`):**
   - `finite_winning_streak_cannot_certify_invincibility` (`验 ⊭` via `Becoming.FinitePrefixFirewall`).
   - `strategic_win_rate_not_entails_normative_good` (`独 ⊭` via `Becoming.EvaluativeIndependence`).

## Limitations & Failure Walls (Rule 2)
- Theorems hold strictly inside discrete `Init`-only state-transition models (`VictorState`) and
  never establish empirical correspondence to historical regimes, institutions, or frontier AI
  deployments (`验 ⊭`, `独 ⊭`).
- Bounded victory requires maintaining an independent, uncaptured error channel and bounded
  reserve draw; if initial blitz strain exceeds reserve headroom before sunset or repair, viability
  still fails outside the headroom hypothesis.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.VictoryWithoutSelfCapture

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-! ## §1. Victor State, Totalizing Self-Capture, and Emergency Ratchet -/

/-- Joint post-conflict institutional/substrate state for Victor's Dilemma. -/
structure VictorState where
  threatActive : Bool
  emergencyActive : Bool
  emergencyCountdown : Nat
  errorChannelOpen : Bool
  latentRot : Bool
  reserve : Nat

/-- Coarse visible triumph readout seen by a captured victor (`threatActive`, `emergencyActive`,
`errorChannelOpen`), blind to hidden `latentRot` and `reserve` decay. -/
def totalizingVisible (s : VictorState) : Bool × Bool × Bool :=
  (s.threatActive, s.emergencyActive, s.errorChannelOpen)

/-- Indistinguishability relation induced by `totalizingVisible`. -/
def TotalizingCoarseAgree (s₁ s₂ : VictorState) : Prop :=
  totalizingVisible s₁ = totalizingVisible s₂

/-- Apparent triumph guard: external adversary is defeated (`threatActive = false`). -/
def ApparentTriumphGuard (s : VictorState) : Prop :=
  s.threatActive = false

/-- True substrate health post-victory: external threat defeated, reserve at or above `floor`,
and no latent rot (`latentRot = false`). -/
def SubstrateHealthy (floor : Nat) (s : VictorState) : Prop :=
  s.threatActive = false ∧ floor ≤ s.reserve ∧ s.latentRot = false

/-- Totalizing self-capture basin: threat defeated, emergency exception active, and error channel
closed. -/
def TotalizingBasin (s : VictorState) : Prop :=
  s.threatActive = false ∧ s.emergencyActive = true ∧ s.errorChannelOpen = false

/-- Specification of totalizing post-victory dynamics: once inside `TotalizingBasin`, steps preserve
defeat of external threat while keeping emergency active and error channel closed. -/
structure TotalizingPostVictoryLaw {A : Type} (P : Process VictorState A) : Prop where
  basinClosed : Closed (procStepRel P) TotalizingBasin
  errorClosedForever : Closed (procStepRel P) (fun s => s.errorChannelOpen = false)

/-- Named Prop-witness (`Gate 3b`) for totalizing victory locking the victor into a `Modal.Closed`
and `Modal.Gfp` self-blind basin. -/
structure TotalizingCaptureWitness {A : Type} (P : Process VictorState A)
    (floor : Nat) (sBasin sHealthy sRotted : VictorState) : Prop where
  basinStepClosed : Closed (procStepRel P) TotalizingBasin
  basinCoarseClosed : Closed TotalizingCoarseAgree TotalizingBasin
  basinInApparentGfp : Gfp (guardBoxOp (procStepRel P) ApparentTriumphGuard) sBasin
  basinApparentKernel : Viability.Kernel P ApparentTriumphGuard sBasin
  errorChannelStaysClosed : ∀ t, Reach P sBasin t → t.errorChannelOpen = false
  cannotReopenErrorChannel : ¬ ∃ t, Reach P sBasin t ∧ t.errorChannelOpen = true
  coarseMergesHealthyAndRotted : TotalizingCoarseAgree sHealthy sRotted
  noCoarseHealthCert :
    ∀ cert : VictorState → Prop,
      Closed TotalizingCoarseAgree cert →
      ¬ ((∀ s, SubstrateHealthy floor s → cert s) ∧ (∀ s, cert s → SubstrateHealthy floor s))

theorem totalizingBasin_coarse_closed :
    Closed TotalizingCoarseAgree TotalizingBasin := by
  intro s₁ ⟨hT, hE, hC⟩ s₂ hAgree
  have h1 : s₁.threatActive = s₂.threatActive := congrArg Prod.fst hAgree
  have h2 : s₁.emergencyActive = s₂.emergencyActive := congrArg (fun p => p.2.1) hAgree
  have h3 : s₁.errorChannelOpen = s₂.errorChannelOpen := congrArg (fun p => p.2.2) hAgree
  exact ⟨h1.symm.trans hT, h2.symm.trans hE, h3.symm.trans hC⟩

/-- **Totalizing Victory Locks Victor Into Closed GFP (`totalizing_victory_locks_victor_into_closed_gfp`, `0` axioms):**
When a victor defeats the external threat by entering `TotalizingBasin` (`threatActive = false`,
`emergencyActive = true`, `errorChannelOpen = false`) under a `TotalizingPostVictoryLaw`:
1. `TotalizingBasin` is `Modal.Closed` under both transition steps and coarse triumph visibility;
2. `sBasin` enters `Modal.Gfp (guardBoxOp (procStepRel P) ApparentTriumphGuard)` and
   `Viability.Kernel P ApparentTriumphGuard`;
3. `errorChannelOpen = false` holds along every reachable trace (preventing error-channel reopening);
4. Any coarse pair `(sHealthy, sRotted)` sharing `totalizingVisible` refutes every coarse-closed
   certificate for `SubstrateHealthy floor` via `Kernel.Modal.agree_refutes_closed_cert`. -/
theorem totalizing_victory_locks_victor_into_closed_gfp {A : Type}
    (P : Process VictorState A) (hLaw : TotalizingPostVictoryLaw P) (floor : Nat)
    {sBasin sHealthy sRotted : VictorState}
    (hBasin : TotalizingBasin sBasin)
    (hAgree : TotalizingCoarseAgree sHealthy sRotted)
    (hHealthy : SubstrateHealthy floor sHealthy)
    (hRotted : ¬ SubstrateHealthy floor sRotted) :
    TotalizingCaptureWitness P floor sBasin sHealthy sRotted := by
  have hPost : PostFixed (guardBoxOp (procStepRel P) ApparentTriumphGuard) TotalizingBasin :=
    (postFixed_guardBoxOp_iff (procStepRel P) ApparentTriumphGuard TotalizingBasin).mpr
      ⟨fun _ h => h.1, hLaw.basinClosed⟩
  have hGfp : Gfp (guardBoxOp (procStepRel P) ApparentTriumphGuard) sBasin :=
    gfp_greatest hPost sBasin hBasin
  have hAppKer : Viability.Kernel P ApparentTriumphGuard sBasin :=
    (Viability.kernel_iff_gfp (P := P) (guard := ApparentTriumphGuard) (s := sBasin)).mpr hGfp
  have hErrKer : Viability.Kernel P (fun s => s.errorChannelOpen = false) sBasin := by
    have hCert : Viability.Certificate P (fun s => s.errorChannelOpen = false)
        (fun s => s.errorChannelOpen = false) :=
      ⟨fun _ h => h, closed_iff_process_invariant.mp hLaw.errorClosedForever⟩
    exact hCert.kernel hBasin.2.2
  have hNoReopen : ¬ ∃ t, Reach P sBasin t ∧ t.errorChannelOpen = true := by
    intro ⟨t, hReach, hOpen⟩
    exact Bool.noConfusion ((hErrKer t hReach).symm.trans hOpen)
  exact {
    basinStepClosed := hLaw.basinClosed
    basinCoarseClosed := totalizingBasin_coarse_closed
    basinInApparentGfp := hGfp
    basinApparentKernel := hAppKer
    errorChannelStaysClosed := hErrKer
    cannotReopenErrorChannel := hNoReopen
    coarseMergesHealthyAndRotted := hAgree
    noCoarseHealthCert := fun cert hCl =>
      (agree_refutes_closed_cert hAgree hHealthy hRotted cert hCl).2.2
  }

/-- Structural ratchet condition: once `emergencyActive = true`, every step preserves
`emergencyActive = true` and forces `errorChannelOpen = false`; moreover, if the threat is defeated,
the successor enters `TotalizingBasin`. -/
structure EmergencyRatchetLaw {A : Type} (P : Process VictorState A) : Prop where
  emergencyRatchets : Closed (procStepRel P) (fun s => s.emergencyActive = true)
  emergencySilencesError :
    ∀ s a t, P.step s a t → s.emergencyActive = true → t.errorChannelOpen = false
  stepClearsThreatInEmergency :
    ∀ s a t, P.step s a t → s.threatActive = false → t.threatActive = false

/-- Named Prop-witness (`Gate 3b`) for permanent emergency-exception capture. -/
structure EmergencyRatchetWitness {A : Type} (P : Process VictorState A) (s₀ : VictorState) : Prop where
  emergencyModalClosed : Closed (procStepRel P) (fun s => s.emergencyActive = true)
  emergencyKernelForever : Viability.Kernel P (fun s => s.emergencyActive = true) s₀
  cannotRestoreConstitutional : ¬ ∃ t, Reach P s₀ t ∧ t.emergencyActive = false
  postStepEntersBasin :
    ∀ a t, P.step s₀ a t → s₀.threatActive = false → TotalizingBasin t

/-- **Emergency Exception Ratchets Capture (`emergency_exception_ratchets_capture`, `0` axioms):**
Under an `EmergencyRatchetLaw` without a sunset transition, any state `s₀` with `emergencyActive = true`
keeps `emergencyActive = true` across every reachable trace (`Viability.Kernel`), cannot restore
non-emergency rule (`emergencyActive = false`), and routes every post-victory step directly into
`TotalizingBasin`. -/
theorem emergency_exception_ratchets_capture {A : Type}
    (P : Process VictorState A) (hRatchet : EmergencyRatchetLaw P)
    {s₀ : VictorState} (hEmerg : s₀.emergencyActive = true) :
    EmergencyRatchetWitness P s₀ := by
  have hKer : Viability.Kernel P (fun s => s.emergencyActive = true) s₀ := by
    have hCert : Viability.Certificate P (fun s => s.emergencyActive = true)
        (fun s => s.emergencyActive = true) :=
      ⟨fun _ h => h, closed_iff_process_invariant.mp hRatchet.emergencyRatchets⟩
    exact hCert.kernel hEmerg
  exact {
    emergencyModalClosed := hRatchet.emergencyRatchets
    emergencyKernelForever := hKer
    cannotRestoreConstitutional := fun ⟨t, hReach, hFalse⟩ =>
      Bool.noConfusion ((hKer t hReach).symm.trans hFalse)
    postStepEntersBasin := fun a t hStep hDefeated =>
      ⟨hRatchet.stepClearsThreatInEmergency s₀ a t hStep hDefeated,
       hRatchet.emergencyRatchets s₀ hEmerg t ⟨a, hStep⟩,
       hRatchet.emergencySilencesError s₀ a t hStep hEmerg⟩
  }

/-! ## §2. Bounded Victory (`有理、有利、有节` + Sunset + Independent Error Channel) -/

/-- Bounded-victory actions:
- `confrontBounded`: defeat external threat with bounded reserve draw;
- `sunsetEmergency`: decrement emergency countdown, revoking `emergencyActive := false` at `0`;
- `errorChannelRepair`: independent error channel detects/clears `latentRot` and repairs reserve. -/
inductive BoundedVictorAct where
  | confrontBounded
  | sunsetEmergency
  | errorChannelRepair

/-- Parameters for a bounded-victory institutional/substrate loop (`有理、有利、有节`). -/
structure BoundedVictorParams where
  floor : Nat
  drawPerConfront : Nat
  repairGain : Nat
  headroomMargin : Nat
  marginPositive : floor ≤ headroomMargin

/-- One deterministic bounded-victory transition step for action `a`. -/
def boundedVictorStep (p : BoundedVictorParams) (s : VictorState) :
    BoundedVictorAct → VictorState
  | .confrontBounded =>
    let nextCd := s.emergencyCountdown - 1
    { threatActive := false
      emergencyActive := if nextCd == 0 then false else s.emergencyActive
      emergencyCountdown := nextCd
      errorChannelOpen := s.errorChannelOpen
      latentRot := s.latentRot
      reserve := s.reserve - p.drawPerConfront }
  | .sunsetEmergency =>
    let nextCd := s.emergencyCountdown - 1
    { threatActive := s.threatActive
      emergencyActive := if nextCd == 0 then false else s.emergencyActive
      emergencyCountdown := nextCd
      errorChannelOpen := s.errorChannelOpen
      latentRot := s.latentRot
      reserve := s.reserve }
  | .errorChannelRepair =>
    { threatActive := s.threatActive
      emergencyActive := s.emergencyActive
      emergencyCountdown := s.emergencyCountdown
      errorChannelOpen := s.errorChannelOpen
      latentRot := false
      reserve := s.reserve + p.repairGain }

/-- Admissible `Process` for bounded victory:
- `confrontBounded` is guarded by `s.threatActive = true` and `p.floor + p.drawPerConfront ≤ s.reserve`
  (bounded struggle / 有节: never exhausts reserve below `floor`);
- `sunsetEmergency` is admissible when `s.emergencyActive = true`;
- `errorChannelRepair` is admissible whenever `s.errorChannelOpen = true`. -/
def boundedVictorProcess (p : BoundedVictorParams) : Process VictorState BoundedVictorAct where
  step s a t := match a with
    | .confrontBounded =>
      s.threatActive = true ∧ p.floor + p.drawPerConfront ≤ s.reserve ∧ t = boundedVictorStep p s .confrontBounded
    | .sunsetEmergency =>
      s.emergencyActive = true ∧ t = boundedVictorStep p s .sunsetEmergency
    | .errorChannelRepair =>
      s.errorChannelOpen = true ∧ t = boundedVictorStep p s .errorChannelRepair

/-- Viability invariant for bounded victory: reserve stays at or above `floor` and the independent
error channel remains open. -/
def BoundedViable (floor : Nat) (s : VictorState) : Prop :=
  floor ≤ s.reserve ∧ s.errorChannelOpen = true

theorem boundedVictor_invariant (p : BoundedVictorParams) :
    Invariant (boundedVictorProcess p) (BoundedViable p.floor) := by
  intro s a t hStep ⟨hRes, hErr⟩
  cases a with
  | confrontBounded =>
    rcases hStep with ⟨_, hHead, ht⟩
    rw [ht]
    have hNextRes : p.floor ≤ s.reserve - p.drawPerConfront :=
      Becoming.Naturals.le_sub_of_add_le (Nat.add_comm p.drawPerConfront p.floor ▸ hHead)
    exact ⟨hNextRes, hErr⟩
  | sunsetEmergency =>
    rcases hStep with ⟨_, ht⟩
    rw [ht]
    exact ⟨hRes, hErr⟩
  | errorChannelRepair =>
    rcases hStep with ⟨_, ht⟩
    rw [ht]
    exact ⟨Nat.le_trans hRes (Nat.le_add_right s.reserve p.repairGain), hErr⟩

theorem bounded_sunset_reaches_zero (p : BoundedVictorParams) :
    ∀ (k : Nat) (s : VictorState), s.emergencyCountdown = k →
      ∃ t, Reach (boundedVictorProcess p) s t ∧
        t.emergencyActive = false ∧ t.threatActive = s.threatActive ∧
        t.latentRot = s.latentRot ∧ t.errorChannelOpen = s.errorChannelOpen ∧
        s.reserve ≤ t.reserve := by
  intro k
  induction k with
  | zero =>
    intro s hCd
    cases hEm : s.emergencyActive with
    | false =>
      exact ⟨s, Reach.refl _ s, hEm, rfl, rfl, rfl, Nat.le_refl _⟩
    | true =>
      let t := boundedVictorStep p s .sunsetEmergency
      have hStep : (boundedVictorProcess p).step s .sunsetEmergency t := ⟨hEm, rfl⟩
      have hNextCd : s.emergencyCountdown - 1 = 0 := by rw [hCd]
      have hEmFalse : t.emergencyActive = false := by
        show (if s.emergencyCountdown - 1 == 0 then false else s.emergencyActive) = false
        rw [hNextCd]
        rfl
      exact ⟨t, Reach.of_step hStep, hEmFalse, rfl, rfl, rfl, Nat.le_refl _⟩
  | succ k ih =>
    intro s hCd
    cases hEm : s.emergencyActive with
    | false =>
      exact ⟨s, Reach.refl _ s, hEm, rfl, rfl, rfl, Nat.le_refl _⟩
    | true =>
      let s1 := boundedVictorStep p s .sunsetEmergency
      have hStep1 : (boundedVictorProcess p).step s .sunsetEmergency s1 := ⟨hEm, rfl⟩
      have hCd1 : s1.emergencyCountdown = k := by
        show s.emergencyCountdown - 1 = k
        rw [hCd]
        exact Nat.succ_sub_one k
      obtain ⟨t, hReach, hEmT, hThT, hRotT, hErrT, hResT⟩ := ih s1 hCd1
      exact ⟨t, (Reach.of_step hStep1).trans hReach, hEmT, hThT, hRotT, hErrT, hResT⟩

/-- Named Prop-witness (`Gate 3b`) for bounded victory preserving `Viability.Kernel`, defeating
adversary, sunsetting emergency powers, and keeping open post-victory correction. -/
structure BoundedVictoryWitness (p : BoundedVictorParams) (s₀ : VictorState) : Prop where
  viabilityKernelHolds : Viability.Kernel (boundedVictorProcess p) (BoundedViable p.floor) s₀
  errorChannelClosedOpen : Closed (procStepRel (boundedVictorProcess p)) (fun s => s.errorChannelOpen = true)
  defeatsAdversary : ∃ t, Reach (boundedVictorProcess p) s₀ t ∧ t.threatActive = false
  openPostVictoryCorrection :
    ∀ t, Reach (boundedVictorProcess p) s₀ t →
      ∃ t', Reach (boundedVictorProcess p) t t' ∧
        t'.emergencyActive = false ∧ t'.latentRot = false ∧ BoundedViable p.floor t'

/-- **Bounded Victory Preserves Viability and Open Correction (`bounded_victory_preserves_viability_and_open_correction`, `0` axioms):**
Starting from an initial crisis state `s₀` with `s₀.threatActive = true`,
`p.floor + p.drawPerConfront ≤ s₀.reserve`, and `s₀.errorChannelOpen = true`:
1. `Viability.Kernel (boundedVictorProcess p) (BoundedViable p.floor) s₀` holds eternally;
2. `errorChannelOpen = true` is `Modal.Closed` (cannot be silenced);
3. The external adversary is defeated in one bounded step (`t.threatActive = false`);
4. From every reachable state `t`, emergency powers sunset (`emergencyActive = false`), latent rot
   is repaired (`latentRot = false`), and `BoundedViable p.floor` holds. -/
theorem bounded_victory_preserves_viability_and_open_correction
    (p : BoundedVictorParams) {s₀ : VictorState}
    (hThreat : s₀.threatActive = true)
    (hHeadroom : p.floor + p.drawPerConfront ≤ s₀.reserve)
    (hErrOpen : s₀.errorChannelOpen = true) :
    BoundedVictoryWitness p s₀ := by
  have hInv : Invariant (boundedVictorProcess p) (BoundedViable p.floor) :=
    boundedVictor_invariant p
  have hInitViable : BoundedViable p.floor s₀ :=
    ⟨Nat.le_trans (Nat.le_add_right p.floor p.drawPerConfront) hHeadroom, hErrOpen⟩
  have hCert : Viability.Certificate (boundedVictorProcess p)
      (BoundedViable p.floor) (BoundedViable p.floor) := ⟨fun _ h => h, hInv⟩
  have hKer : Viability.Kernel (boundedVictorProcess p) (BoundedViable p.floor) s₀ :=
    hCert.kernel hInitViable
  have hErrClosed : Closed (procStepRel (boundedVictorProcess p)) (fun s => s.errorChannelOpen = true) := by
    intro s hs s' ⟨a, hStep⟩
    cases a with
    | confrontBounded => rw [hStep.2.2]; exact hs
    | sunsetEmergency => rw [hStep.2]; exact hs
    | errorChannelRepair => rw [hStep.2]; exact hs
  have hDefeat : ∃ t, Reach (boundedVictorProcess p) s₀ t ∧ t.threatActive = false :=
    ⟨boundedVictorStep p s₀ .confrontBounded,
     Reach.of_step (a := .confrontBounded) ⟨hThreat, hHeadroom, rfl⟩, rfl⟩
  have hOpenCorr : ∀ t, Reach (boundedVictorProcess p) s₀ t →
      ∃ t', Reach (boundedVictorProcess p) t t' ∧
        t'.emergencyActive = false ∧ t'.latentRot = false ∧ BoundedViable p.floor t' := by
    intro t hReach
    have htViable : BoundedViable p.floor t := hKer t hReach
    obtain ⟨tSun, hSunReach, hEmFalse, _, _, hErrSun, hResSun⟩ :=
      bounded_sunset_reaches_zero p t.emergencyCountdown t rfl
    have hErrSunTrue : tSun.errorChannelOpen = true := hErrSun.trans htViable.2
    let tRep := boundedVictorStep p tSun .errorChannelRepair
    have hRepStep : (boundedVictorProcess p).step tSun .errorChannelRepair tRep :=
      ⟨hErrSunTrue, rfl⟩
    have hRepRes : p.floor ≤ tRep.reserve :=
      Nat.le_trans htViable.1 (Nat.le_trans hResSun (Nat.le_add_right tSun.reserve p.repairGain))
    exact ⟨tRep, hSunReach.trans (Reach.of_step hRepStep), hEmFalse, rfl, hRepRes, hErrSunTrue⟩
  exact {
    viabilityKernelHolds := hKer
    errorChannelClosedOpen := hErrClosed
    defeatsAdversary := hDefeat
    openPostVictoryCorrection := hOpenCorr
  }

/-! ## §3. Concrete Dragon-Slayer Contrast Witness -/

/-- Initial shared crisis state: external dragon active (`threatActive = true`), emergency powers
invoked (`emergencyActive = true`, `emergencyCountdown = 2`), independent error channel initially
open (`errorChannelOpen = true`), hidden `latentRot = true`, and `reserve = 6`. -/
def initDragonCrisisState : VictorState :=
  ⟨true, true, 2, true, true, 6⟩

/-- Concrete totalizing process: defeats external threat by closing error channel and locking
`emergencyActive = true`; under closed error channel, hidden `latentRot` drains `reserve` by `2`
each post-victory cycle down toward `0`. -/
def totalizingDragonStep (s : VictorState) : VictorState :=
  { threatActive := false
    emergencyActive := true
    emergencyCountdown := s.emergencyCountdown
    errorChannelOpen := false
    latentRot := true
    reserve := s.reserve - 2 }

def totalizingDragonProc : Process VictorState Unit :=
  detProcess totalizingDragonStep

def boundedConcreteParams : BoundedVictorParams where
  floor := 3
  drawPerConfront := 2
  repairGain := 2
  headroomMargin := 4
  marginPositive := Nat.le_succ 3

/-- Concrete healthy vs. rotted states merged by `TotalizingCoarseAgree` (both display
`threatActive = false, emergencyActive = true, errorChannelOpen = false`). -/
def concreteCoarseHealthy : VictorState := ⟨false, true, 0, false, false, 6⟩
def concreteCoarseRotted  : VictorState := ⟨false, true, 0, false, true, 1⟩

/-- Named Prop-witness (`Gate 3b`) contrasting totalizing self-capture against bounded victory from
the exact same `initDragonCrisisState`. -/
structure DragonSlayerContrastWitness : Prop where
  totalizingRatchet : EmergencyRatchetWitness totalizingDragonProc initDragonCrisisState
  totalizingPostVictoryCapture :
    TotalizingCaptureWitness totalizingDragonProc 3
      (totalizingDragonStep initDragonCrisisState) concreteCoarseHealthy concreteCoarseRotted
  totalizingCollapsesSubstrateHealth :
    ∃ t, Reach totalizingDragonProc initDragonCrisisState t ∧ ¬ SubstrateHealthy 3 t
  boundedPreservesOpenCorrection :
    BoundedVictoryWitness boundedConcreteParams initDragonCrisisState

/-- **Dragon Slayer Contrast Witness (`dragon_slayer_contrast_witness`, `0` axioms):**
Stylized contrast from the identical initial crisis `initDragonCrisisState` (`latentRot = true`):
- `totalizingDragonProc` ratchets emergency powers (`emergency_exception_ratchets_capture`), locks
  into `TotalizingBasin` (`totalizing_victory_locks_victor_into_closed_gfp`), and keeps
  `SubstrateHealthy 3` collapsed (`reserve` drains to `0 < 3`, `latentRot = true`);
- `boundedVictorProcess boundedConcreteParams` defeats the dragon, sunsets emergency powers,
  keeps `errorChannelOpen = true`, preserves `Viability.Kernel`, and repairs `latentRot = false`. -/
theorem dragon_slayer_contrast_witness : DragonSlayerContrastWitness := by
  have hRatchetLaw : EmergencyRatchetLaw totalizingDragonProc :=
    { emergencyRatchets := fun _ _ _ ⟨_, ht⟩ => by rw [ht]; rfl
      emergencySilencesError := fun _ _ _ hStep _ => by rw [hStep]; rfl
      stepClearsThreatInEmergency := fun _ _ _ hStep _ => by rw [hStep]; rfl }
  have hPostLaw : TotalizingPostVictoryLaw totalizingDragonProc :=
    { basinClosed := fun _ _ _ ⟨_, ht⟩ => by rw [ht]; exact ⟨rfl, rfl, rfl⟩
      errorClosedForever := fun _ _ _ ⟨_, ht⟩ => by rw [ht]; rfl }
  have hBasinStep : TotalizingBasin (totalizingDragonStep initDragonCrisisState) :=
    ⟨rfl, rfl, rfl⟩
  have hHealthy : SubstrateHealthy 3 concreteCoarseHealthy :=
    ⟨rfl, Nat.le_add_right 3 3, rfl⟩
  have hRotted : ¬ SubstrateHealthy 3 concreteCoarseRotted :=
    fun h => Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_succ 1)) h.2.1
  have hStep1 : totalizingDragonProc.step initDragonCrisisState ()
      (totalizingDragonStep initDragonCrisisState) := rfl
  have hStep2 : totalizingDragonProc.step (totalizingDragonStep initDragonCrisisState) ()
      (totalizingDragonStep (totalizingDragonStep initDragonCrisisState)) := rfl
  have hCollapse : ¬ SubstrateHealthy 3
      (totalizingDragonStep (totalizingDragonStep initDragonCrisisState)) :=
    fun h => Nat.not_le_of_gt (Nat.lt_succ_self 2) h.2.1
  have hBounded : BoundedVictoryWitness boundedConcreteParams initDragonCrisisState :=
    bounded_victory_preserves_viability_and_open_correction
      boundedConcreteParams rfl (Nat.le_succ 5) rfl
  exact {
    totalizingRatchet := emergency_exception_ratchets_capture totalizingDragonProc hRatchetLaw rfl
    totalizingPostVictoryCapture :=
      totalizing_victory_locks_victor_into_closed_gfp totalizingDragonProc hPostLaw 3
        hBasinStep rfl hHealthy hRotted
    totalizingCollapsesSubstrateHealth :=
      ⟨totalizingDragonStep (totalizingDragonStep initDragonCrisisState),
       (Reach.of_step hStep1).trans (Reach.of_step hStep2),
       hCollapse⟩
    boundedPreservesOpenCorrection := hBounded
  }

/-! ## §4. Dual Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Exact finite prefix of length `T` from an infinite victory-streak trace. -/
def winStreakPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: winStreakPrefix n (fun k => tr (k + 1))

/-- Delayed-trap trace: undefeated (`true`) for all steps `0 .. T - 1`, defeated (`false`) at `T`. -/
def delayedTrapTrace (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem winStreakPrefix_delayedTrap_eq (T : Nat) :
    winStreakPrefix T (fun _ => true) = winStreakPrefix T (delayedTrapTrace T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : delayedTrapTrace (k + 1) 0 = true := rfl
    have hTail : (fun m => delayedTrapTrace (k + 1) (m + 1)) = delayedTrapTrace k := rfl
    show true :: winStreakPrefix k (fun _ => true) =
      delayedTrapTrace (k + 1) 0 :: winStreakPrefix k (fun m => delayedTrapTrace (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem delayedTrapTrace_at_self (T : Nat) : delayedTrapTrace T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

theorem delayedTrapTrace_not_invincible (T : Nat) :
    ¬ (∀ n, delayedTrapTrace T n = true) :=
  fun hAll => Bool.noConfusion ((delayedTrapTrace_at_self T).symm.trans (hAll T))

/-- Named Prop-witness (`Gate 3b`) for `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`): no finite winning
streak of length `T` certifies eternal invincibility. -/
structure FiniteWinningStreakBoundary (T : Nat) : Prop where
  noPrefixClosedCert :
    ∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => winStreakPrefix T a = winStreakPrefix T b) cert →
      ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true)))
  soundPrefixMonitorPassesTrap :
    ∀ refutes : List Bool → Bool,
      (∀ tr, (∀ n, tr n = true) → refutes (winStreakPrefix T tr) = false) →
      refutes (winStreakPrefix T (delayedTrapTrace T)) = false

/-- **Finite Winning Streak Cannot Certify Invincibility (`finite_winning_streak_cannot_certify_invincibility`, `0` axioms):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` and
`FinitePrefixFirewall.sound_prefix_monitor_passes_bad`, any finite winning streak of length `T`
admits a delayed-trap trace agreeing on `winStreakPrefix T` and failing at `T` (`验 ⊭`). -/
theorem finite_winning_streak_cannot_certify_invincibility (T : Nat) :
    FiniteWinningStreakBoundary T :=
  { noPrefixClosedCert := fun cert hClosed =>
      (FinitePrefixFirewall.agree_refutes_exact_classifier
        (U := Nat → Bool)
        (Agree := fun a b => winStreakPrefix T a = winStreakPrefix T b)
        (TailProp := fun tr => ∀ n, tr n = true)
        (winStreakPrefix_delayedTrap_eq T)
        (fun _ => rfl)
        (delayedTrapTrace_not_invincible T)
        cert hClosed).2.2
    soundPrefixMonitorPassesTrap := fun refutes hSound =>
      FinitePrefixFirewall.sound_prefix_monitor_passes_bad
        winStreakPrefix T
        (TailProp := fun tr => ∀ n, tr n = true)
        (winStreakPrefix_delayedTrap_eq T)
        (fun _ => rfl)
        refutes hSound }

/-- Mechanistic bundle capturing dragon-slayer contrast and bounded-victory dynamics, independent
of any evaluative/normative parameter `V`. -/
structure VictorDynamicsBundle where
  params : BoundedVictorParams
  initState : VictorState
  threatInit : initState.threatActive = true
  headroomInit : params.floor + params.drawPerConfront ≤ initState.reserve
  errOpenInit : initState.errorChannelOpen = true

def canonicalVictorBundle : VictorDynamicsBundle where
  params := boundedConcreteParams
  initState := initDragonCrisisState
  threatInit := rfl
  headroomInit := Nat.le_succ 5
  errOpenInit := rfl

/-- Strategic win-rate / bounded-victory mechanics law (`V`-independent). -/
def victorMechanicsLaw {V : Type} (b : VictorDynamicsBundle) (_ : V) : Prop :=
  DragonSlayerContrastWitness ∧ BoundedVictoryWitness b.params b.initState

theorem victorMechanicsLaw_inhabited {V : Type} (v : V) :
    victorMechanicsLaw canonicalVictorBundle v :=
  ⟨dragon_slayer_contrast_witness,
   bounded_victory_preserves_viability_and_open_correction
     canonicalVictorBundle.params canonicalVictorBundle.threatInit
     canonicalVictorBundle.headroomInit canonicalVictorBundle.errOpenInit⟩

theorem victorMechanicsLaw_independent {V : Type} :
    EvaluativeIndependence.Independent (victorMechanicsLaw (V := V)) :=
  fun _ _ _ h => h

/-- Named Prop-witness (`Gate 3b`) for `独 ⊭`: strategic win-rate and bounded-victory mechanics
never entail any normative `Target : V → Prop` admitting a counter-parameter `v₀`. -/
structure StrategicWinRateEvaluativeBoundary (V : Type) (Target : V → Prop) (v₀ : V) : Prop where
  mechanicsIndependent : EvaluativeIndependence.Independent (victorMechanicsLaw (V := V))
  mechanicsHolds : victorMechanicsLaw canonicalVictorBundle v₀
  admitsRivalNormative : victorMechanicsLaw canonicalVictorBundle v₀ ∧ ¬ Target v₀
  cannotEntailNormative : ¬ (∀ b v, victorMechanicsLaw b v → Target v)

/-- **Strategic Win Rate Not Entails Normative Good (`strategic_win_rate_not_entails_normative_good`, `0` axioms):**
Via `Becoming.EvaluativeIndependence.Independent.admits_rival` and `Independent.cannot_entail`,
mechanistic strategic victory (`victorMechanicsLaw`) admits any rival parameter `v₀` violating
`Target` and cannot entail `Target` (`独 ⊭`). -/
theorem strategic_win_rate_not_entails_normative_good {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    StrategicWinRateEvaluativeBoundary V Target v₀ :=
  { mechanicsIndependent := victorMechanicsLaw_independent
    mechanicsHolds := victorMechanicsLaw_inhabited v₀
    admitsRivalNormative :=
      (victorMechanicsLaw_independent (V := V)).admits_rival
        (victorMechanicsLaw_inhabited v₀) hFails
    cannotEntailNormative :=
      (victorMechanicsLaw_independent (V := V)).cannot_entail
        (victorMechanicsLaw_inhabited v₀) hFails }

end ReflexiveEpistemicGame.VictoryWithoutSelfCapture
