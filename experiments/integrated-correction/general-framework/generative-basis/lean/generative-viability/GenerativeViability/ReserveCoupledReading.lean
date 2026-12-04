import Becoming.ReadingSchedule
import Becoming.ChoiceCountCapture
import Becoming.Diagonal
import Becoming.OpenedCorrection
import Becoming.EvaluativeIndependence
import Becoming.PacedStock
import Becoming.Prelude
import GenerativeViability.Core
import Becoming.LegacyPrelude

/-!
# Reading Draws on the Reserve, Both Ways (`GenerativeViability.ReserveCoupledReading`)

27 November 2026 on branch `feat/cognitive-flow-20261127`; split on 30 November 2026 (row NPF)
into this module and `HoldBeforeSteering`, `RefinedReadingPartitions`, `CoRegulationAndNetworks`
and `PlanTransferAndOptions`, statements and proofs unchanged.
Zero Mathlib imports (`Init` + frozen `Becoming.*` + `GenerativeViability.Core` only),
strictly zero axioms (`#print axioms` empty on every declaration), zero `sorry`/`admit`,
and zero `MARKET_WORDS` in declaration names.

Proves L1 laws in which reading and attention draw on the reserve that acting draws on, and the
reserve's margin in turn sets how often reading must come (read, not proved, as metabolic
support, concurrent thought and interoceptive salience):

1. **Thought streams on one reserve (§1):**
   - `concurrent_thoughts_metabolic_overload_breaches` & `concurrent_thought_overload_witness`:
     thought streams that are each metabolically sustainable alone breach the shared substrate
     floor when run concurrently above renewal (`sharedPool_uncond_breaches` specialization).
   - `attentional_pinwheel_blocks_abundant_substrate`: even when material reserve is abundant
     forever (`Viability.Kernel`) and average attentional load leaves idle room (`7 ≤ M`),
     single-focus attention cannot service windows `(2, 3, M)` (`ReadingSchedule.no_two_three`).
   - `constructive_inner_ecology_viable`: under joint metabolic balance, dyadic attentional
     density `≤ 1/2` (`ReadingSchedule.half_suffices`), and drift–window margins, both substrate
     `Viability.Kernel` and `ReadingSchedule.Keeps` hold constructively across all balanced flows.
   - `sensitized_habit_hijacks_attention_and_starves_rival` &
     `desensitized_habit_releases_attention_to_rival`: count-sensitized habit (`ChoiceCountCapture`)
     monopolizes attention at every step, leaving rival streams `Unread` across every horizon while
     unread loss accrues unboundedly—even when external standing worth favors the rival (`κc < κo`).
2. **Bidirectional coupling (§1, `CoupledEcologyState`):** `bidirectional_material_attentional_coupling`
   couples material reserve `res` and the attentional schedule `s : Nat → Option X` both ways:
   reading within its windows keeps the reserve in `Viability.Kernel`, and an unread stream's
   drift drains the reserve below its floor.
3. **Interoceptive salience (§5):** `interoceptive_salience_preempts_silent_breach` derives
   attentional window compression from the dwindling material margin `level - floor`, while
   `unbounded_salience_panic_vs_graded_triage` separates the ungraded 3-way pinwheel lock
   `(2, 3, M)` from viable graded triage `(4, 8, 8)`.
4. **Over any ordered scale (§8a, `OrderedEcologySpec`):** the thought-stream laws generalized over
   `Becoming.Viability.OrderedScale V` (`scale_ecology_viable_kernel`, `scale_ecology_drain_accumulates`,
   `scale_ecology_overload_breaches_within`), with the `Nat` case recovered
   (`nat_ecology_via_ordered_spec`).
-/

namespace GenerativeViability

open Becoming
open Becoming.EndogenousHeadroomDP

theorem extLe_of_lt : ∀ {x y : ExtNat}, ExtLt x y → ExtLe x y
  | .fin _, .fin _, h => (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_of_lt (CoreHelpers.natBlt_true_iff.mp h))
  | .fin _, .inf, _ => rfl
  | .inf, _, h => Bool.noConfusion h

theorem add_le_of_pos_le_sub {floor d res : Nat} (hPos : 0 < floor) (hLe : floor ≤ res - d) :
    floor + d ≤ res :=
  Becoming.PacedStock.threePhase_add_le_of_pos_le_sub hPos hLe

/-! ## 1. Material Structure & Inner Ecology of Thoughts -/

structure ThoughtStream where
  metabolicDraw : Nat
  driftPerStep : Nat
  errorMargin : Nat
  attnWindow : Nat

def totalMetabolicDraw (streams : List ThoughtStream) : Nat :=
  total streams ThoughtStream.metabolicDraw

def innerMetabolicStep (renewal draw res : Nat) : Nat :=
  (res + renewal) - draw

def innerMetabolicOrbit (res₀ renewal draw : Nat) : Nat → Nat
  | 0 => res₀
  | t + 1 => innerMetabolicStep renewal draw (innerMetabolicOrbit res₀ renewal draw t)

theorem innerMetabolicOrbit_eq_sharedOrbitUncond (floor res₀ renewal draw : Nat) :
    ∀ t : Nat,
      innerMetabolicOrbit res₀ renewal draw t =
        sharedOrbitUncond ⟨floor, res₀, renewal, draw, 0, 0⟩ t
  | 0 => rfl
  | t + 1 => by
    unfold innerMetabolicOrbit innerMetabolicStep sharedOrbitUncond
    rw [innerMetabolicOrbit_eq_sharedOrbitUncond floor res₀ renewal draw t]
    rfl

theorem innerMetabolic_viable_of_within_renewal (floor res₀ renewal draw : Nat)
    (hInit : floor ≤ res₀) (hBal : draw ≤ renewal) :
    Viability.Kernel (SharedPoolProcess (innerMetabolicStep renewal draw))
      (fun r => res₀ ≤ r ∧ floor ≤ r) res₀ ∧
    (∀ t : Nat, res₀ ≤ innerMetabolicOrbit res₀ renewal draw t ∧
      floor ≤ innerMetabolicOrbit res₀ renewal draw t) := by
  have hMono : ∀ r : Nat, res₀ ≤ r → res₀ ≤ innerMetabolicStep renewal draw r := fun r hr =>
    Naturals.le_sub_of_add_le (Nat.add_comm res₀ draw ▸ Nat.add_le_add hr hBal)
  have hCert : Viability.Certificate
      (SharedPoolProcess (innerMetabolicStep renewal draw))
      (fun r => res₀ ≤ r ∧ floor ≤ r) (fun r => res₀ ≤ r ∧ floor ≤ r) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun r _ _ ⟨hr, _⟩ =>
        let hNext := hMono r hr
        ⟨hNext, Nat.le_trans hInit hNext⟩⟩
  have hOrb : ∀ t : Nat,
      res₀ ≤ innerMetabolicOrbit res₀ renewal draw t ∧
      floor ≤ innerMetabolicOrbit res₀ renewal draw t := by
    intro t
    induction t with
    | zero => exact ⟨Nat.le_refl _, hInit⟩
    | succ t ih =>
      have hNext := hMono (innerMetabolicOrbit res₀ renewal draw t) ih.1
      exact ⟨hNext, Nat.le_trans hInit hNext⟩
  exact ⟨hCert.kernel ⟨Nat.le_refl _, hInit⟩, hOrb⟩

theorem concurrent_thoughts_metabolic_overload_breaches
    (streams : List ThoughtStream) (floor res₀ renewal : Nat)
    (hFloor : 0 < floor) (hInit : floor ≤ res₀)
    (hEachSolo : ∀ s, s ∈ streams → s.metabolicDraw ≤ renewal)
    (hJointOverload : renewal < totalMetabolicDraw streams) :
    (∀ s, s ∈ streams → ∀ t : Nat, floor ≤ innerMetabolicOrbit res₀ renewal s.metabolicDraw t) ∧
    (∃ t : Nat,
      t ≤ (res₀ - floor) / (totalMetabolicDraw streams - renewal) + 1 ∧
      innerMetabolicOrbit res₀ renewal (totalMetabolicDraw streams) t < floor) := by
  refine ⟨fun s hs t =>
    ((innerMetabolic_viable_of_within_renewal floor res₀ renewal s.metabolicDraw
      hInit (hEachSolo s hs)).2 t).2, ?_⟩
  let sp : SharedPoolParams := ⟨floor, res₀, renewal, totalMetabolicDraw streams, 0, 0⟩
  obtain ⟨t, htLe, htBreach⟩ := sharedPool_uncond_breaches sp hFloor hJointOverload
  refine ⟨t, htLe, ?_⟩
  rw [innerMetabolicOrbit_eq_sharedOrbitUncond floor res₀ renewal (totalMetabolicDraw streams) t]
  exact htBreach

theorem concurrent_thought_overload_witness :
    let s₁ : ThoughtStream := ⟨2, 1, 4, 2⟩
    let s₂ : ThoughtStream := ⟨2, 1, 4, 2⟩
    s₁.metabolicDraw ≤ 3 ∧
    s₂.metabolicDraw ≤ 3 ∧
    (∀ t : Nat, 2 ≤ innerMetabolicOrbit 5 3 s₁.metabolicDraw t) ∧
    innerMetabolicOrbit 5 3 (totalMetabolicDraw [s₁, s₂]) 4 = 1 ∧
    innerMetabolicOrbit 5 3 (totalMetabolicDraw [s₁, s₂]) 4 < 2 := by
  refine ⟨by decide, by decide, ?_, rfl, by decide⟩
  intro t
  exact ((innerMetabolic_viable_of_within_renewal 2 5 3 2 (by decide) (by decide)).2 t).2

theorem attentional_pinwheel_blocks_abundant_substrate {X : Type} {x y z : X}
    (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z) (M : Nat) (hLarge : 7 ≤ M)
    (floor res₀ renewal draw : Nat) (hInit : floor ≤ res₀) (hAbundant : draw ≤ renewal) :
    (Viability.Kernel (SharedPoolProcess (innerMetabolicStep renewal draw))
      (fun r => res₀ ≤ r ∧ floor ≤ r) res₀ ∧
      ∀ t : Nat, floor ≤ innerMetabolicOrbit res₀ renewal draw t) ∧
    (3 * M + 2 * M + 6 < 6 * M) ∧
    (∀ s : Nat → X, ¬ (ReadingSchedule.Within s x 2 ∧ ReadingSchedule.Within s y 3 ∧
      ReadingSchedule.Within s z M)) := by
  have hMet := innerMetabolic_viable_of_within_renewal floor res₀ renewal draw hInit hAbundant
  exact ⟨⟨hMet.1, fun t => (hMet.2 t).2⟩,
    (ReadingSchedule.two_three_room hLarge).2.2.2,
    fun s => ReadingSchedule.no_two_three xy zy xz M⟩

theorem constructive_inner_ecology_viable {X : Type} [DecidableEq X]
    (cs : List X) (streamOf : X → ThoughtStream) (q : X → Nat)
    (D lag floor res₀ renewal : Nat)
    (hInit : floor ≤ res₀)
    (hMetab : total cs (fun c => (streamOf c).metabolicDraw) ≤ renewal)
    (hPosWin : ∀ c, c ∈ cs → 0 < (streamOf c).attnWindow)
    (hWeights : ∀ c, c ∈ cs → 2 ^ (D + 1) ≤ q c * (streamOf c).attnWindow)
    (hHalf : total cs q ≤ 2 ^ D)
    (hDriftMargin : ∀ c, c ∈ cs →
      ((streamOf c).attnWindow + lag) * (streamOf c).driftPerStep ≤ (streamOf c).errorMargin) :
    Viability.Kernel
      (SharedPoolProcess
        (innerMetabolicStep renewal (total cs (fun c => (streamOf c).metabolicDraw))))
      (fun r => res₀ ≤ r ∧ floor ≤ r) res₀ ∧
    (∃ s : Nat → Option X,
      (∀ c, c ∈ cs → ReadingSchedule.Within s (some c) (streamOf c).attnWindow) ∧
      (∀ c, c ∈ cs →
        ReadingSchedule.Keeps s some c lag (streamOf c).driftPerStep (streamOf c).errorMargin)) := by
  have hMet := innerMetabolic_viable_of_within_renewal floor res₀ renewal
    (total cs (fun c => (streamOf c).metabolicDraw)) hInit hMetab
  obtain ⟨s, hs⟩ := ReadingSchedule.half_suffices hPosWin hWeights hHalf
  exact ⟨hMet.1, s, hs, fun c hc => ReadingSchedule.keeps_of_within (hs c hc) (hDriftMargin c hc)⟩

def habitFocus (κc κo : Nat) (pos : 0 < κo) (x : RuleCapture.CarrierCounts)
    (reads : Nat → Bool) (t : Nat) : Bool :=
  Nat.ble
    (Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
      (x, ChoiceCountCapture.weighted κc κo pos x x) t).2.other
    (Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
      (x, ChoiceCountCapture.weighted κc κo pos x x) t).2.carrier

theorem sensitized_habit_hijacks_attention_and_starves_rival
    {κc κo : Nat} (pos : 0 < κo) {x : RuleCapture.CarrierCounts}
    (above : κo * x.other ≤ κc * x.carrier) (reads : Nat → Bool) :
    (∀ t : Nat, habitFocus κc κo pos x reads t = true) ∧
    ReadingSchedule.Within (habitFocus κc κo pos x reads) true 1 ∧
    (∀ T k : Nat, ReadingSchedule.Unread (habitFocus κc κo pos x reads) false T k) ∧
    (∀ a : Nat, ¬ ReadingSchedule.Within (habitFocus κc κo pos x reads) false a) ∧
    (∀ {fB : RuleCapture.CarrierCounts × Nat → RuleCapture.CarrierCounts → Nat},
      ClosedCapture.Accrues fB → ∀ b t : Nat,
        b + t ≤ (Pace.paced (ClosedCapture.join ChoiceCountCapture.choose fB)
          (ClosedCapture.joinRead (ChoiceCountCapture.weighted κc κo pos))
          reads ((x, b), ChoiceCountCapture.weighted κc κo pos x x) t).1.2) := by
  have hAllTrue : ∀ t : Nat, habitFocus κc κo pos x reads t = true := fun t =>
    (CoreHelpers.natBle_true_iff _ _).mpr
      (ChoiceCountCapture.counted_locks (pos := pos) above reads t).1.1
  refine ⟨hAllTrue, fun T => ⟨0, Nat.zero_lt_one, hAllTrue (T + 0)⟩,
    fun T k j _ hEq => Bool.noConfusion ((hAllTrue (T + j)).symm.trans hEq),
    fun a hW => match hW 0 with | ⟨j, _, hEq⟩ => Bool.noConfusion ((hAllTrue (0 + j)).symm.trans hEq),
    fun hAcc b t => (ChoiceCountCapture.counted_outlives_loss (pos := pos) hAcc above reads t).1⟩

theorem desensitized_habit_releases_attention_to_rival
    {κc κo : Nat} (pos : 0 < κo) {x : RuleCapture.CarrierCounts}
    (below : κc * x.carrier < κo * x.other) (reads : Nat → Bool) :
    (∀ t : Nat, habitFocus κc κo pos x reads t = false) ∧
    ReadingSchedule.Within (habitFocus κc κo pos x reads) false 1 ∧
    (∀ (s : Nat) (y : RuleCapture.CarrierCounts),
      0 < s → 0 < y.carrier → κc < κo → ∀ n : Nat,
        (Law.orbit (fun z => RuleCapture.CarrierCounts.select z (ChoiceCountCapture.byScore κc κo s pos)) y (n + 1)).carrier *
          (Law.orbit (fun z => RuleCapture.CarrierCounts.select z (ChoiceCountCapture.byScore κc κo s pos)) y n).other <
        (Law.orbit (fun z => RuleCapture.CarrierCounts.select z (ChoiceCountCapture.byScore κc κo s pos)) y n).carrier *
          (Law.orbit (fun z => RuleCapture.CarrierCounts.select z (ChoiceCountCapture.byScore κc κo s pos)) y (n + 1)).other) := by
  have hAllFalse : ∀ t : Nat, habitFocus κc κo pos x reads t = false := fun t =>
    (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := pos) below reads t).1
  exact ⟨hAllFalse, fun T => ⟨0, Nat.zero_lt_one, hAllFalse (T + 0)⟩,
    fun s y hs hy hScore n =>
      ChoiceCountCapture.posterior_course_falls (pos := pos) (x := y) hs hy hScore n⟩

/-! ### Bidirectional Material–Attentional Ecology Coupling (`res ↔ s : Nat → Option X`) -/

def interoceptiveSalience (warnMargin floor level : Nat) : Bool :=
  Nat.ble level (floor + warnMargin)

def effectiveAttnWindow (routineWin urgentWin warnMargin floor level : Nat) : Nat :=
  if interoceptiveSalience warnMargin floor level then urgentWin else routineWin

def eqOpt {X : Type} [DecidableEq X] (o : Option X) (c : X) : Bool :=
  match o with
  | none => false
  | some y => match decEq y c with | isTrue _ => true | isFalse _ => false

theorem eqOpt_true_iff {X : Type} [DecidableEq X] (o : Option X) (c : X) :
    eqOpt o c = true ↔ o = some c := by
  cases o with
  | none => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | some y =>
    change (match decEq y c with | isTrue _ => true | isFalse _ => false) = true ↔ some y = some c
    cases hD : decEq y c with
    | isTrue hEq => exact ⟨fun _ => congrArg some hEq, fun _ => rfl⟩
    | isFalse hNe =>
      exact ⟨fun h => Bool.noConfusion h, fun hSome => absurd (Option.some.inj hSome) hNe⟩

theorem eqOpt_false_iff {X : Type} [DecidableEq X] (o : Option X) (c : X) :
    eqOpt o c = false ↔ o ≠ some c := by
  cases h : eqOpt o c with
  | false => exact ⟨fun _ hEq => Bool.noConfusion ((eqOpt_true_iff o c).mpr hEq ▸ h), fun _ => rfl⟩
  | true => exact ⟨fun ht => Bool.noConfusion ht, fun hNe => absurd ((eqOpt_true_iff o c).mp h) hNe⟩

structure CoupledEcologyParams (X : Type) where
  cs : List X
  streamOf : X → ThoughtStream
  floor : Nat
  renewal : Nat
  warnMargin : Nat
  urgentWindow : X → Nat
  grace : X → Nat
  driftPenalty : X → Nat
  hiCap : Nat

structure CoupledEcologyState (X : Type) where
  res : Nat
  unreadAge : X → Nat
  time : Nat

def initCoupledEcologyState {X : Type} (res₀ : Nat) : CoupledEcologyState X :=
  ⟨res₀, fun _ => 0, 0⟩

def attnWindowOf {X : Type} (p : CoupledEcologyParams X) (res : Nat) (c : X) : Nat :=
  effectiveAttnWindow (p.streamOf c).attnWindow (p.urgentWindow c) p.warnMargin p.floor res

def poolCapOf {X : Type} (p : CoupledEcologyParams X) (res : Nat) : Nat :=
  if interoceptiveSalience p.warnMargin p.floor res then 1 else p.hiCap

def streamUnhandledDrift {X : Type} (p : CoupledEcologyParams X) (age : X → Nat) (c : X) : Nat :=
  if p.grace c ≤ age c then p.driftPenalty c else 0

def totalUnhandledDrift {X : Type} (p : CoupledEcologyParams X) (age : X → Nat) : Nat :=
  total p.cs (streamUnhandledDrift p age)

def coupledEcologyStep {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (st : CoupledEcologyState X) (obs : Option X) : CoupledEcologyState X :=
  let age' := fun c => if eqOpt obs c then 0 else st.unreadAge c + 1
  let metab := totalMetabolicDraw (p.cs.map p.streamOf)
  let draw := metab + totalUnhandledDrift p age'
  ⟨(st.res + p.renewal) - draw, age', st.time + 1⟩

def coupledEcologyProcess {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) : Generative.Process (CoupledEcologyState X) Unit :=
  Viability.disturbed (fun st (_ : Unit) => coupledEcologyStep p st (s st.time)) (fun _ => True)

def coupledEcologyOrbit {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (res₀ : Nat) : Nat → CoupledEcologyState X
  | 0 => initCoupledEcologyState res₀
  | t + 1 => coupledEcologyStep p (coupledEcologyOrbit p s res₀ t) (s t)

theorem coupledEcologyOrbit_time {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (res₀ : Nat) :
    ∀ t : Nat, (coupledEcologyOrbit p s res₀ t).time = t
  | 0 => rfl
  | t + 1 => congrArg Nat.succ (coupledEcologyOrbit_time p s res₀ t)

def coupledEcologyOrbitFrom {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (st₀ : CoupledEcologyState X) : Nat → CoupledEcologyState X
  | 0 => st₀
  | t + 1 => coupledEcologyStep p (coupledEcologyOrbitFrom p s st₀ t)
      (s (coupledEcologyOrbitFrom p s st₀ t).time)

theorem coupledEcologyOrbitFrom_shift {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (st₀ : CoupledEcologyState X) :
    ∀ t : Nat,
      coupledEcologyOrbitFrom p s st₀ (t + 1) =
        coupledEcologyOrbitFrom p s (coupledEcologyStep p st₀ (s st₀.time)) t
  | 0 => rfl
  | t + 1 => by
    change coupledEcologyStep p (coupledEcologyOrbitFrom p s st₀ (t + 1))
        (s (coupledEcologyOrbitFrom p s st₀ (t + 1)).time) =
      coupledEcologyStep p (coupledEcologyOrbitFrom p s (coupledEcologyStep p st₀ (s st₀.time)) t)
        (s (coupledEcologyOrbitFrom p s (coupledEcologyStep p st₀ (s st₀.time)) t).time)
    rw [coupledEcologyOrbitFrom_shift p s st₀ t]

theorem coupledEcologyOrbit_eq_from {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (res₀ : Nat) :
    ∀ t : Nat,
      coupledEcologyOrbit p s res₀ t =
        coupledEcologyOrbitFrom p s (initCoupledEcologyState res₀) t
  | 0 => rfl
  | t + 1 => by
    change coupledEcologyStep p (coupledEcologyOrbit p s res₀ t) (s t) =
      coupledEcologyStep p (coupledEcologyOrbitFrom p s (initCoupledEcologyState res₀) t)
        (s (coupledEcologyOrbitFrom p s (initCoupledEcologyState res₀) t).time)
    rw [← coupledEcologyOrbit_eq_from p s res₀ t, coupledEcologyOrbit_time]

theorem kernel_coupledEcologyOrbitFrom {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (guard : CoupledEcologyState X → Prop) :
    ∀ (t : Nat) (st₀ : CoupledEcologyState X),
      Viability.Kernel (coupledEcologyProcess p s) guard st₀ →
      guard (coupledEcologyOrbitFrom p s st₀ t)
  | 0, _, hK => (Viability.kernel_step_iff.mp hK).1
  | t + 1, st₀, hK => by
    rw [coupledEcologyOrbitFrom_shift]
    exact kernel_coupledEcologyOrbitFrom p s guard t (coupledEcologyStep p st₀ (s st₀.time))
      ((Viability.kernel_step_iff.mp hK).2 () _ ⟨trivial, rfl⟩)

theorem kernel_coupledEcologyOrbit {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (guard : CoupledEcologyState X → Prop) (res₀ : Nat)
    (hK : Viability.Kernel (coupledEcologyProcess p s) guard (initCoupledEcologyState res₀)) :
    ∀ t : Nat, guard (coupledEcologyOrbit p s res₀ t) := by
  intro t
  rw [coupledEcologyOrbit_eq_from]
  exact kernel_coupledEcologyOrbitFrom p s guard t (initCoupledEcologyState res₀) hK

theorem coupledEcologyOrbit_age_le_of_last_read {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X) :
    ∀ (T d : Nat), s T = some c →
      (coupledEcologyOrbit p s res₀ (T + 1 + d)).unreadAge c ≤ d
  | T, 0, hRead => by
    change (if eqOpt (s T) c then 0 else (coupledEcologyOrbit p s res₀ T).unreadAge c + 1) ≤ 0
    rw [(eqOpt_true_iff (s T) c).mpr hRead, if_pos rfl]
    exact Nat.le_refl 0
  | T, d + 1, hRead => by
    have hPrev := coupledEcologyOrbit_age_le_of_last_read p s res₀ c T d hRead
    show (if eqOpt (s (T + 1 + d)) c then 0 else
      (coupledEcologyOrbit p s res₀ (T + 1 + d)).unreadAge c + 1) ≤ d + 1
    cases hEq : eqOpt (s (T + 1 + d)) c with
    | true => rw [if_pos rfl]; exact Nat.zero_le _
    | false => rw [if_neg (fun ht => Bool.noConfusion ht)]; exact Nat.succ_le_succ hPrev

theorem coupledEcologyOrbit_age_le_time {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X) :
    ∀ t : Nat, (coupledEcologyOrbit p s res₀ t).unreadAge c ≤ t
  | 0 => Nat.le_refl 0
  | t + 1 => by
    show (if eqOpt (s t) c then 0 else (coupledEcologyOrbit p s res₀ t).unreadAge c + 1) ≤ t + 1
    cases eqOpt (s t) c with
    | true => rw [if_pos rfl]; exact Nat.zero_le _
    | false => rw [if_neg (fun ht => Bool.noConfusion ht)]; exact Nat.succ_le_succ (coupledEcologyOrbit_age_le_time p s res₀ c t)

theorem unreadAge_lt_of_within {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X) (a : Nat)
    (hPos : 0 < a) (hW : ReadingSchedule.Within s (some c) a) :
    ∀ t : Nat, (coupledEcologyOrbit p s res₀ t).unreadAge c < a := by
  have _ := hPos
  intro t
  cases Nat.lt_or_ge t a with
  | inl hLt => exact Nat.lt_of_le_of_lt (coupledEcologyOrbit_age_le_time p s res₀ c t) hLt
  | inr hGe =>
    obtain ⟨j, hj, hRead⟩ := hW (t - a)
    have hjSucc : j + 1 ≤ a := hj
    have hSub : t - a + (j + 1) ≤ t := by
      have h1 : t - a + (j + 1) ≤ t - a + a := Nat.add_le_add_left hjSucc (t - a)
      rwa [Naturals.sub_add_cancel hGe] at h1
    obtain ⟨d, hd⟩ := le_dest hSub
    have hdSum : (t - a + j) + 1 + d = t := by
      rw [Nat.add_assoc (t - a) j 1]
      exact hd.symm
    have hDlt : d < a := by
      have h1 : t - a + a = t := Naturals.sub_add_cancel hGe
      have h2 : (t - a + (j + 1)) + d = t - a + a := by
        rw [Nat.add_assoc (t - a) j 1] at hdSum
        exact hdSum.trans h1.symm
      rw [Nat.add_assoc] at h2
      have h3 : j + 1 + d = a := Naturals.add_left_cancel h2
      rw [← h3]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self d)
        (Nat.le_add_left (d + 1) j)) (by
          have hEq : j + (d + 1) = j + 1 + d := by rw [Nat.add_comm d 1, ← Nat.add_assoc]
          exact Nat.le_of_eq hEq)
    have hRead' : s (t - a + j) = some c := hRead
    have hAge := coupledEcologyOrbit_age_le_of_last_read p s res₀ c (t - a + j) d hRead'
    rw [hdSum] at hAge
    exact Nat.lt_of_le_of_lt hAge hDlt

theorem totalUnhandledDrift_zero_of_within {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (t : Nat)
    (hW : ∀ c, c ∈ p.cs → 0 < p.grace c ∧ ReadingSchedule.Within s (some c) (p.grace c)) :
    totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge = 0 := by
  unfold totalUnhandledDrift
  refine total_eq_zero fun c hc => ?_
  have hAge := unreadAge_lt_of_within p s res₀ c (p.grace c) (hW c hc).1 (hW c hc).2 (t + 1)
  unfold streamUnhandledDrift
  exact if_neg (Nat.not_le_of_lt hAge)

theorem unreadAge_ge_of_unread {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X) (T k : Nat)
    (hUn : ReadingSchedule.Unread s (some c) T k) :
    ∀ i : Nat, i ≤ k → i ≤ (coupledEcologyOrbit p s res₀ (T + i)).unreadAge c
  | 0, _ => Nat.zero_le _
  | i + 1, hi => by
    have hiLe : i ≤ k := Nat.le_trans (Nat.le_succ i) hi
    have hPrev := unreadAge_ge_of_unread p s res₀ c T k hUn i hiLe
    have hNe : s (T + i) ≠ some c := hUn i (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)
    show i + 1 ≤ (if eqOpt (s (T + i)) c then 0 else
      (coupledEcologyOrbit p s res₀ (T + i)).unreadAge c + 1)
    rw [(eqOpt_false_iff (s (T + i)) c).mpr hNe, if_neg (fun ht => Bool.noConfusion ht)]
    exact Nat.succ_le_succ hPrev

def hasReadWithin {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X) (T : Nat) : Nat → Bool
  | 0 => false
  | a + 1 => hasReadWithin s c T a || eqOpt (s (T + a)) c

def allReadUpTo {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X) (Tmax a : Nat) : Bool :=
  match Tmax with
  | 0 => hasReadWithin s c 0 a
  | T + 1 => allReadUpTo s c T a && hasReadWithin s c (T + 1) a

theorem hasReadWithin_true_iff {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X) (T : Nat) :
    ∀ a : Nat, hasReadWithin s c T a = true ↔ ∃ j, j < a ∧ s (T + j) = some c
  | 0 => ⟨fun h => Bool.noConfusion h, fun ⟨_, hLt, _⟩ => absurd hLt (Nat.not_lt_zero _)⟩
  | a + 1 => by
    change (hasReadWithin s c T a || eqOpt (s (T + a)) c) = true ↔
      ∃ j, j < a + 1 ∧ s (T + j) = some c
    refine ListTests.or_true_iff.trans ?_
    refine ⟨fun h => h.elim
      (fun h1 => let ⟨j, hj, hr⟩ := (hasReadWithin_true_iff s c T a).mp h1; ⟨j, Nat.lt_succ_of_lt hj, hr⟩)
      (fun h2 => ⟨a, Nat.lt_succ_self a, (eqOpt_true_iff _ _).mp h2⟩),
     fun ⟨j, hj, hr⟩ => ?_⟩
    cases Nat.lt_or_ge j a with
    | inl hLt => exact .inl ((hasReadWithin_true_iff s c T a).mpr ⟨j, hLt, hr⟩)
    | inr hGe =>
      have hEq : j = a := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
      exact .inr ((eqOpt_true_iff _ _).mpr (hEq ▸ hr))

theorem hasReadWithin_false_iff {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X) (T a : Nat) :
    hasReadWithin s c T a = false ↔ ReadingSchedule.Unread s (some c) T a := by
  cases h : hasReadWithin s c T a with
  | false =>
    exact ⟨fun _ j hj hRead =>
      Bool.noConfusion ((hasReadWithin_true_iff s c T a).mpr ⟨j, hj, hRead⟩ ▸ h), fun _ => rfl⟩
  | true =>
    exact ⟨fun ht => Bool.noConfusion ht, fun hUn =>
      let ⟨j, hj, hRead⟩ := (hasReadWithin_true_iff s c T a).mp h
      absurd hRead (hUn j hj)⟩

theorem allReadUpTo_true_iff {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X)
    (Tmax a : Nat) :
    allReadUpTo s c Tmax a = true ↔ ∀ T, T ≤ Tmax → ∃ j, j < a ∧ s (T + j) = some c := by
  induction Tmax with
  | zero =>
    change hasReadWithin s c 0 a = true ↔ ∀ T, T ≤ 0 → ∃ j, j < a ∧ s (T + j) = some c
    exact (hasReadWithin_true_iff s c 0 a).trans
      ⟨fun h T hT => (Nat.le_zero.mp hT) ▸ h, fun h => h 0 (Nat.le_refl 0)⟩
  | succ T ih =>
    change (allReadUpTo s c T a && hasReadWithin s c (T + 1) a) = true ↔
      ∀ T', T' ≤ T + 1 → ∃ j, j < a ∧ s (T' + j) = some c
    refine ListTests.and_true_iff.trans ?_
    refine ⟨fun ⟨h1, h2⟩ T' hT' => ?_, fun h => ?_⟩
    · cases Nat.lt_or_ge T' (T + 1) with
      | inl hLt => exact ih.mp h1 T' (Nat.le_of_lt_succ hLt)
      | inr hGe =>
        have hEq : T' = T + 1 := Nat.le_antisymm hT' hGe
        exact hEq ▸ (hasReadWithin_true_iff s c (T + 1) a).mp h2
    · exact ⟨ih.mpr fun T' hT' => h T' (Nat.le_trans hT' (Nat.le_succ T)),
        (hasReadWithin_true_iff s c (T + 1) a).mpr (h (T + 1) (Nat.le_refl _))⟩

theorem allReadUpTo_false_exists {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X)
    (a : Nat) : ∀ Tmax : Nat, allReadUpTo s c Tmax a = false →
    ∃ T, T ≤ Tmax ∧ ReadingSchedule.Unread s (some c) T a
  | 0, hF => ⟨0, Nat.le_refl 0, (hasReadWithin_false_iff s c 0 a).mp hF⟩
  | T + 1, hF => by
    change (allReadUpTo s c T a && hasReadWithin s c (T + 1) a) = false at hF
    cases h1 : allReadUpTo s c T a with
    | false =>
      obtain ⟨T', hT', hUn⟩ := allReadUpTo_false_exists s c a T h1
      exact ⟨T', Nat.le_trans hT' (Nat.le_succ T), hUn⟩
    | true =>
      rw [h1] at hF
      cases h2 : hasReadWithin s c (T + 1) a with
      | false => exact ⟨T + 1, Nat.le_refl _, (hasReadWithin_false_iff s c (T + 1) a).mp h2⟩
      | true => rw [h2] at hF; exact Bool.noConfusion hF

theorem no_two_three_finite_miss {X : Type} [DecidableEq X] (s : Nat → Option X)
    {x y z : X} (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z) (M : Nat) :
    (∃ T, T ≤ M + 1 ∧ ReadingSchedule.Unread s (some x) T 2) ∨
    (∃ T, T ≤ M + 1 ∧ ReadingSchedule.Unread s (some y) T 3) ∨
    (∃ T, T ≤ M + 1 ∧ ReadingSchedule.Unread s (some z) T M) := by
  cases hx : allReadUpTo s x (M + 1) 2 with
  | false => exact .inl (allReadUpTo_false_exists s x 2 (M + 1) hx)
  | true =>
    cases hy : allReadUpTo s y (M + 1) 3 with
    | false => exact .inr (.inl (allReadUpTo_false_exists s y 3 (M + 1) hy))
    | true =>
      cases hz : allReadUpTo s z (M + 1) M with
      | false => exact .inr (.inr (allReadUpTo_false_exists s z M (M + 1) hz))
      | true =>
        have hxAll := (allReadUpTo_true_iff s x (M + 1) 2).mp hx
        have hyAll := (allReadUpTo_true_iff s y (M + 1) 3).mp hy
        have hzAll := (allReadUpTo_true_iff s z (M + 1) M).mp hz
        obtain ⟨j, hj, hzRead⟩ := hzAll 1 (Nat.succ_le_succ (Nat.zero_le M))
        have mid : s (j + 1) = some z := (Nat.add_comm 1 j) ▸ hzRead
        have hjLe : j ≤ M + 1 := Nat.le_trans (Nat.le_of_lt hj) (Nat.le_succ M)
        have hj1Le : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (Nat.lt_succ_of_lt hj)
        have before : s j = some x := match hxAll j hjLe with
          | ⟨0, _, read⟩ => read
          | ⟨1, _, read⟩ => absurd (Option.some.inj (read.symm.trans mid)) xz
          | ⟨_ + 2, lt, _⟩ =>
            absurd lt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)
        have after : s (j + 2) = some x := match hxAll (j + 1) hj1Le with
          | ⟨0, _, read⟩ => absurd (Option.some.inj (read.symm.trans mid)) xz
          | ⟨1, _, read⟩ => read
          | ⟨_ + 2, lt, _⟩ =>
            absurd lt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)
        exact False.elim (match hyAll j hjLe with
          | ⟨0, _, read⟩ => xy (Option.some.inj (before.symm.trans read))
          | ⟨1, _, read⟩ => zy (Option.some.inj (mid.symm.trans read))
          | ⟨2, _, read⟩ => xy (Option.some.inj (after.symm.trans read))
          | ⟨_ + 3, lt, _⟩ =>
            absurd lt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ))

theorem coupledEcologyOrbit_res_ge_of_within {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat)
    (hBal : totalMetabolicDraw (p.cs.map p.streamOf) ≤ p.renewal)
    (hW : ∀ c, c ∈ p.cs → 0 < p.grace c ∧ ReadingSchedule.Within s (some c) (p.grace c)) :
    ∀ t : Nat, res₀ ≤ (coupledEcologyOrbit p s res₀ t).res
  | 0 => Nat.le_refl res₀
  | t + 1 => by
    have hPrev := coupledEcologyOrbit_res_ge_of_within p s res₀ hBal hW t
    have hDrift : totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge = 0 :=
      totalUnhandledDrift_zero_of_within p s res₀ t hW
    show res₀ ≤ ((coupledEcologyOrbit p s res₀ t).res + p.renewal) -
        (totalMetabolicDraw (p.cs.map p.streamOf) +
          totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge)
    change totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge = 0 at hDrift
    rw [hDrift, Nat.add_zero]
    exact Naturals.le_sub_of_add_le
      (Nat.add_comm res₀ (totalMetabolicDraw (p.cs.map p.streamOf)) ▸ Nat.add_le_add hPrev hBal)

theorem coupledEcologyOrbit_unread_breach_aux {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X)
    (hc : c ∈ p.cs) (hFloor : 0 < p.floor) (hGracePos : 0 < p.grace c)
    (hDrain : p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c) :
    ∀ (m t₀ : Nat),
      ReadingSchedule.Unread s (some c) t₀ m →
      p.grace c - 1 ≤ (coupledEcologyOrbit p s res₀ t₀).unreadAge c →
      (coupledEcologyOrbit p s res₀ t₀).res <
        p.floor + m * (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c - p.renewal) →
      ∃ t : Nat, t ≤ t₀ + m ∧ (coupledEcologyOrbit p s res₀ t).res < p.floor
  | 0, t₀, _, _, hLt => by
    rw [Nat.zero_mul, Nat.add_zero] at hLt
    exact ⟨t₀, Nat.le_refl t₀, hLt⟩
  | m + 1, t₀, hUn, hAge, hLt => by
    let metab := totalMetabolicDraw (p.cs.map p.streamOf)
    let Δ := (metab + p.driftPenalty c) - p.renewal
    cases Nat.lt_or_ge (coupledEcologyOrbit p s res₀ t₀).res p.floor with
    | inl hNow => exact ⟨t₀, Nat.le_add_right t₀ (m + 1), hNow⟩
    | inr _ =>
      cases Nat.lt_or_ge (coupledEcologyOrbit p s res₀ (t₀ + 1)).res p.floor with
      | inl hNext => exact ⟨t₀ + 1, Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) t₀, hNext⟩
      | inr hNextGe =>
        have hNe : s t₀ ≠ some c := hUn 0 (Nat.succ_pos m)
        have hAgeNext : p.grace c ≤ (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge c := by
          show p.grace c ≤ if eqOpt (s t₀) c then 0 else (coupledEcologyOrbit p s res₀ t₀).unreadAge c + 1
          rw [(eqOpt_false_iff (s t₀) c).mpr hNe, if_neg (fun ht => Bool.noConfusion ht)]
          have h1 : p.grace c ≤ (p.grace c - 1) + 1 :=
            Nat.le_of_eq (Naturals.sub_add_cancel hGracePos).symm
          exact Nat.le_trans h1 (Nat.succ_le_succ hAge)
        have hDriftGe : p.driftPenalty c ≤
            totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge := by
          have hS : streamUnhandledDrift p (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge c =
              p.driftPenalty c := if_pos hAgeNext
          unfold totalUnhandledDrift
          exact hS ▸ le_total_of_mem hc
        have hDrawGe : metab + p.driftPenalty c ≤
            metab + totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge :=
          Nat.add_le_add_left hDriftGe metab
        let draw := metab + totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge
        let r₀ := (coupledEcologyOrbit p s res₀ t₀).res
        let r₁ := (coupledEcologyOrbit p s res₀ (t₀ + 1)).res
        have hR₁Eq : r₁ = (r₀ + p.renewal) - draw := rfl
        have hPosR₁ : 0 < r₁ := Nat.lt_of_lt_of_le hFloor hNextGe
        have hDrawLe : draw ≤ r₀ + p.renewal := by
          cases Nat.lt_or_ge (r₀ + p.renewal) draw with
          | inl hSmall =>
            have hZ : r₁ = 0 := hR₁Eq ▸ sub_eq_zero_of_le (Nat.le_of_lt hSmall)
            rw [hZ] at hPosR₁
            exact absurd hPosR₁ (Nat.lt_irrefl 0)
          | inr hOk => exact hOk
        have hR₁Le : r₁ ≤ (r₀ + p.renewal) - (metab + p.driftPenalty c) := by
          have hSub : ∀ a b₁ b₂ : Nat, b₁ ≤ b₂ → a - b₂ ≤ a - b₁ := by
            intro a b₁ b₂ hB
            cases Nat.lt_or_ge a b₂ with
            | inl hLtA =>
              rw [sub_eq_zero_of_le (Nat.le_of_lt hLtA)]
              exact Nat.zero_le _
            | inr hGeA =>
              have hSum : (a - b₂) + b₁ ≤ (a - b₂) + b₂ := Nat.add_le_add_left hB (a - b₂)
              rw [Naturals.sub_add_cancel hGeA] at hSum
              exact Naturals.le_sub_of_add_le (Nat.add_comm (a - b₂) b₁ ▸ hSum)
          exact hR₁Eq ▸ hSub (r₀ + p.renewal) (metab + p.driftPenalty c) draw hDrawGe
        have hSumLe : metab + p.driftPenalty c ≤ r₀ + p.renewal :=
          Nat.le_trans hDrawGe hDrawLe
        have hStepLe : ((r₀ + p.renewal) - (metab + p.driftPenalty c)) + Δ = r₀ := by
          have h1 : ((r₀ + p.renewal) - (metab + p.driftPenalty c)) + (metab + p.driftPenalty c) =
              r₀ + p.renewal := Naturals.sub_add_cancel hSumLe
          have h2 : (((r₀ + p.renewal) - (metab + p.driftPenalty c)) + Δ) + p.renewal =
              r₀ + p.renewal := by
            rw [Nat.add_right_comm _ Δ p.renewal, Nat.add_assoc,
                Naturals.add_sub_of_le (Nat.le_of_lt hDrain)]
            exact h1
          exact add_right_cancel p.renewal h2
        have hR₁Delta : r₁ + Δ ≤ r₀ :=
          Nat.le_trans (Nat.add_le_add_right hR₁Le Δ) (Nat.le_of_eq hStepLe)
        have hLtNext : r₁ < p.floor + m * Δ := by
          have hRhs : p.floor + (m + 1) * Δ = (p.floor + m * Δ) + Δ := by
            rw [Nat.succ_mul, Nat.add_assoc]
          have h1 : r₁ + Δ < (p.floor + m * Δ) + Δ :=
            Nat.lt_of_le_of_lt hR₁Delta (hRhs ▸ hLt)
          exact le_of_add_le_add_right Δ (Nat.add_right_comm r₁ Δ 1 ▸ h1)
        have hUnNext : ReadingSchedule.Unread s (some c) (t₀ + 1) m := by
          intro j hj
          have hJ : s (t₀ + (j + 1)) ≠ some c := hUn (j + 1) (Nat.succ_lt_succ hj)
          have hEqIdx : (t₀ + 1) + j = t₀ + (j + 1) := by
            rw [Nat.add_assoc t₀ 1 j, Nat.add_comm 1 j]
          exact hEqIdx ▸ hJ
        have hAgeSub : p.grace c - 1 ≤ (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge c :=
          Nat.le_trans (Nat.sub_le (p.grace c) 1) hAgeNext
        obtain ⟨t, htLe, htBreach⟩ :=
          coupledEcologyOrbit_unread_breach_aux p s res₀ c hc hFloor hGracePos hDrain
            m (t₀ + 1) hUnNext hAgeSub hLtNext
        refine ⟨t, Nat.le_trans htLe ?_, htBreach⟩
        have hAssoc : (t₀ + 1) + m = t₀ + (m + 1) := by
          rw [Nat.add_assoc t₀ 1 m, Nat.add_comm 1 m]
        exact Nat.le_of_eq hAssoc

theorem coupledEcologyOrbit_unread_breach {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X)
    (hc : c ∈ p.cs) (hFloor : 0 < p.floor) (hGracePos : 0 < p.grace c)
    (hDrain : p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c)
    (T m : Nat) (hUn : ReadingSchedule.Unread s (some c) T ((p.grace c - 1) + m))
    (hSmall : (coupledEcologyOrbit p s res₀ (T + (p.grace c - 1))).res <
      p.floor + m * (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c - p.renewal)) :
    (∃ t : Nat, t ≤ T + (p.grace c - 1) + m ∧ (coupledEcologyOrbit p s res₀ t).res < p.floor) ∧
    ¬ Viability.Kernel (coupledEcologyProcess p s) (fun st => p.floor ≤ st.res)
        (initCoupledEcologyState res₀) := by
  have hUn1 : ReadingSchedule.Unread s (some c) T (p.grace c - 1) :=
    fun j hj => hUn j (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ m))
  have hAge := unreadAge_ge_of_unread p s res₀ c T (p.grace c - 1) hUn1 (p.grace c - 1) (Nat.le_refl _)
  have hUn2 : ReadingSchedule.Unread s (some c) (T + (p.grace c - 1)) m := by
    intro j hj
    rw [Nat.add_assoc]
    exact hUn ((p.grace c - 1) + j) (Nat.add_lt_add_left hj (p.grace c - 1))
  obtain ⟨t, htLe, htBreach⟩ :=
    coupledEcologyOrbit_unread_breach_aux p s res₀ c hc hFloor hGracePos hDrain m
      (T + (p.grace c - 1)) hUn2 hAge hSmall
  exact ⟨⟨t, htLe, htBreach⟩, fun hK =>
    Nat.not_lt_of_le (kernel_coupledEcologyOrbit p s (fun st => p.floor ≤ st.res) res₀ hK t) htBreach⟩

theorem coupledEcologyOrbit_res_le_of_le_metab {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat)
    (hGe : p.renewal ≤ totalMetabolicDraw (p.cs.map p.streamOf)) :
    ∀ t : Nat, (coupledEcologyOrbit p s res₀ t).res ≤ res₀
  | 0 => Nat.le_refl res₀
  | t + 1 => by
    have hPrev := coupledEcologyOrbit_res_le_of_le_metab p s res₀ hGe t
    let metab := totalMetabolicDraw (p.cs.map p.streamOf)
    let drift := totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge
    have hStep : ((coupledEcologyOrbit p s res₀ t).res + p.renewal) - (metab + drift) ≤
        (coupledEcologyOrbit p s res₀ t).res :=
      Naturals.sub_le_of_le_add
        (Nat.add_comm (metab + drift) _ ▸
          Nat.add_le_add_left (Nat.le_trans hGe (Nat.le_add_right metab drift)) _)
    exact Nat.le_trans hStep hPrev

theorem bidirectional_material_attentional_coupling {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (hFloor : 0 < p.floor)
    (hBal : totalMetabolicDraw (p.cs.map p.streamOf) ≤ p.renewal) :
    -- Direction A1: Attentional sufficiency inside grace preserves res Viability.Kernel and Keeps:
    (∀ (s : Nat → Option X) (res₀ lag : Nat),
      p.floor ≤ res₀ →
      p.floor + p.warnMargin < res₀ →
      (∀ c, c ∈ p.cs →
        0 < attnWindowOf p res₀ c ∧
        attnWindowOf p res₀ c ≤ p.grace c ∧
        ReadingSchedule.Within s (some c) (attnWindowOf p res₀ c) ∧
        (attnWindowOf p res₀ c + lag) * (p.streamOf c).driftPerStep ≤ (p.streamOf c).errorMargin) →
      (∀ t : Nat,
        totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge = 0 ∧
        res₀ ≤ (coupledEcologyOrbit p s res₀ t).res ∧
        (∀ c, c ∈ p.cs → attnWindowOf p (coupledEcologyOrbit p s res₀ t).res c = attnWindowOf p res₀ c)) ∧
      Viability.Kernel (coupledEcologyProcess p s) (fun st => p.floor ≤ st.res)
        (initCoupledEcologyState res₀) ∧
      (∀ c, c ∈ p.cs →
        ReadingSchedule.Keeps s some c lag (p.streamOf c).driftPerStep (p.streamOf c).errorMargin)) ∧
    -- Direction A2: Missed window feeds unhandled drift into res and crashes despite metab ≤ renewal:
    (∀ (s : Nat → Option X) (res₀ : Nat) (c : X),
      c ∈ p.cs → 0 < p.grace c →
      p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c →
      ∀ (T m : Nat),
        ReadingSchedule.Unread s (some c) T ((p.grace c - 1) + m) →
        (coupledEcologyOrbit p s res₀ (T + (p.grace c - 1))).res <
          p.floor + m * (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c - p.renewal) →
        (∃ t : Nat, t ≤ T + (p.grace c - 1) + m ∧ (coupledEcologyOrbit p s res₀ t).res < p.floor) ∧
        ¬ Viability.Kernel (coupledEcologyProcess p s) (fun st => p.floor ≤ st.res)
            (initCoupledEcologyState res₀)) ∧
    -- Direction B1: Low reserve drops poolCapOf to 1, blocking multi-stream pools above rate 1:
    (∀ (res : Nat) (q : X → Nat) (P : Nat),
      res ≤ p.floor + p.warnMargin →
      Distinct (p.cs.map some) →
      (∀ c, c ∈ p.cs → q c * attnWindowOf p res c ≤ P) →
      P < total p.cs q →
      poolCapOf p res = 1 ∧
      ¬ ∃ r : Nat → List (Option X),
        (∀ t, (r t).length ≤ poolCapOf p res) ∧
        (∀ c, c ∈ p.cs → ReadingSchedule.PoolWithin r (some c) (attnWindowOf p res c))) ∧
    -- Direction B2: Low reserve tightening to (2, 3, M) causes universal miss + drift crash:
    (∀ (res₀ M : Nat) (x y z : X),
      res₀ ≤ p.floor + p.warnMargin →
      x ∈ p.cs → y ∈ p.cs → z ∈ p.cs →
      x ≠ y → z ≠ y → x ≠ z →
      attnWindowOf p res₀ x = 2 →
      attnWindowOf p res₀ y = 3 →
      attnWindowOf p res₀ z = M →
      (¬ ∃ s : Nat → Option X,
        ReadingSchedule.Within s (some x) (attnWindowOf p res₀ x) ∧
        ReadingSchedule.Within s (some y) (attnWindowOf p res₀ y) ∧
        ReadingSchedule.Within s (some z) (attnWindowOf p res₀ z)) ∧
      (p.renewal ≤ totalMetabolicDraw (p.cs.map p.streamOf) →
       0 < p.grace x → p.grace x ≤ 2 →
       0 < p.grace y → p.grace y ≤ 3 →
       0 < p.grace z → p.grace z ≤ M →
       p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty x →
       p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty y →
       p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty z →
       res₀ < p.floor + (2 - (p.grace x - 1)) *
         (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty x - p.renewal) →
       res₀ < p.floor + (3 - (p.grace y - 1)) *
         (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty y - p.renewal) →
       res₀ < p.floor + (M - (p.grace z - 1)) *
         (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty z - p.renewal) →
       ∀ s : Nat → Option X,
         (∃ t : Nat, (coupledEcologyOrbit p s res₀ t).res < p.floor) ∧
         ¬ Viability.Kernel (coupledEcologyProcess p s) (fun st => p.floor ≤ st.res)
             (initCoupledEcologyState res₀))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s res₀ lag hResFloor hAbove hAll
    have hWithinGrace : ∀ c, c ∈ p.cs →
        0 < p.grace c ∧ ReadingSchedule.Within s (some c) (p.grace c) := fun c hc =>
      let ⟨hPos, hLe, hW, _⟩ := hAll c hc
      ⟨Nat.lt_of_lt_of_le hPos hLe, hW.mono hLe⟩
    have hOrbitSafe : ∀ t : Nat,
        totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge = 0 ∧
        res₀ ≤ (coupledEcologyOrbit p s res₀ t).res ∧
        (∀ c, c ∈ p.cs → attnWindowOf p (coupledEcologyOrbit p s res₀ t).res c = attnWindowOf p res₀ c) := by
      intro t
      have hDrift := totalUnhandledDrift_zero_of_within p s res₀ t hWithinGrace
      have hResGe := coupledEcologyOrbit_res_ge_of_within p s res₀ hBal hWithinGrace t
      refine ⟨hDrift, hResGe, fun c _ => ?_⟩
      have hSal0 : interoceptiveSalience p.warnMargin p.floor res₀ = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr hAbove
      have hSalT : interoceptiveSalience p.warnMargin p.floor (coupledEcologyOrbit p s res₀ t).res = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr (Nat.lt_of_lt_of_le hAbove hResGe)
      unfold attnWindowOf effectiveAttnWindow
      rw [hSal0, hSalT]
    let Inv : CoupledEcologyState X → Prop := fun st => ∃ t : Nat, st = coupledEcologyOrbit p s res₀ t
    let cert : Viability.Certificate (coupledEcologyProcess p s)
        (fun st => p.floor ≤ st.res) Inv :=
      ⟨fun _ ⟨t, ht⟩ => ht ▸ Nat.le_trans hResFloor (hOrbitSafe t).2.1,
       fun _ _ st' hStep ⟨t, ht⟩ => by
         refine ⟨t + 1, ?_⟩
         have hEq : coupledEcologyStep p (coupledEcologyOrbit p s res₀ t)
             (s (coupledEcologyOrbit p s res₀ t).time) =
             coupledEcologyOrbit p s res₀ (t + 1) := by
           rw [coupledEcologyOrbit_time]
           rfl
         have hStepEq : st' = coupledEcologyStep p (coupledEcologyOrbit p s res₀ t)
             (s (coupledEcologyOrbit p s res₀ t).time) := by
           have hS := hStep.2
           rw [ht] at hS
           exact hS
         exact hStepEq.trans hEq⟩
    exact ⟨hOrbitSafe, cert.kernel ⟨0, rfl⟩, fun c hc =>
      ReadingSchedule.keeps_of_within (hAll c hc).2.2.1 (hAll c hc).2.2.2⟩
  · intro s res₀ c hc hGracePos hDrain T m hUn hSmall
    exact coupledEcologyOrbit_unread_breach p s res₀ c hc hFloor hGracePos hDrain T m hUn hSmall
  · intro res q P hWarn hDist hFits hOver
    have hSal : interoceptiveSalience p.warnMargin p.floor res = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr hWarn
    have hCap : poolCapOf p res = 1 := by
      unfold poolCapOf
      rw [hSal]
      rfl
    refine ⟨hCap, fun ⟨r, hrCap, hrPool⟩ => ?_⟩
    have hDens := ReadingSchedule.pool_density (r := r) (k := 1)
      (fun t => hCap ▸ hrCap t) hDist hrPool hFits
    rw [Nat.mul_one] at hDens
    exact Nat.not_lt_of_le hDens hOver
  · intro res₀ M x y z hWarn hxMem hyMem hzMem hxy hzy hxz hWx hWy hWz
    refine ⟨fun ⟨s, hsx, hsy, hsz⟩ => ?_, ?_⟩
    · rw [hWx] at hsx; rw [hWy] at hsy; rw [hWz] at hsz
      exact ReadingSchedule.no_two_three (fun h => hxy (Option.some.inj h))
        (fun h => hzy (Option.some.inj h)) (fun h => hxz (Option.some.inj h)) M ⟨hsx, hsy, hsz⟩
    · intro hExact gxPos gxLe gyPos gyLe gzPos gzLe hDx hDy hDz hSx hSy hSz s
      have hMiss := no_two_three_finite_miss s hxy hzy hxz M
      rcases hMiss with ⟨T, _, hUnX⟩ | ⟨T, _, hUnY⟩ | ⟨T, _, hUnZ⟩
      · have hEq2 : (p.grace x - 1) + (2 - (p.grace x - 1)) = 2 := by
          have h1 : p.grace x - 1 ≤ 2 := Nat.le_trans (Nat.sub_le _ 1) gxLe
          exact Naturals.add_sub_of_le h1
        have hSmall : (coupledEcologyOrbit p s res₀ (T + (p.grace x - 1))).res <
            p.floor + (2 - (p.grace x - 1)) *
              (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty x - p.renewal) :=
          Nat.lt_of_le_of_lt (coupledEcologyOrbit_res_le_of_le_metab p s res₀ hExact _) hSx
        have hBr := coupledEcologyOrbit_unread_breach p s res₀ x hxMem hFloor gxPos hDx T
          (2 - (p.grace x - 1)) (hEq2.symm ▸ hUnX) hSmall
        let ⟨t, _, hLt⟩ := hBr.1
        exact ⟨⟨t, hLt⟩, hBr.2⟩
      · have hEq3 : (p.grace y - 1) + (3 - (p.grace y - 1)) = 3 := by
          have h1 : p.grace y - 1 ≤ 3 := Nat.le_trans (Nat.sub_le _ 1) gyLe
          exact Naturals.add_sub_of_le h1
        have hSmall : (coupledEcologyOrbit p s res₀ (T + (p.grace y - 1))).res <
            p.floor + (3 - (p.grace y - 1)) *
              (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty y - p.renewal) :=
          Nat.lt_of_le_of_lt (coupledEcologyOrbit_res_le_of_le_metab p s res₀ hExact _) hSy
        have hBr := coupledEcologyOrbit_unread_breach p s res₀ y hyMem hFloor gyPos hDy T
          (3 - (p.grace y - 1)) (hEq3.symm ▸ hUnY) hSmall
        let ⟨t, _, hLt⟩ := hBr.1
        exact ⟨⟨t, hLt⟩, hBr.2⟩
      · have hEqM : (p.grace z - 1) + (M - (p.grace z - 1)) = M := by
          have h1 : p.grace z - 1 ≤ M := Nat.le_trans (Nat.sub_le _ 1) gzLe
          exact Naturals.add_sub_of_le h1
        have hSmall : (coupledEcologyOrbit p s res₀ (T + (p.grace z - 1))).res <
            p.floor + (M - (p.grace z - 1)) *
              (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty z - p.renewal) :=
          Nat.lt_of_le_of_lt (coupledEcologyOrbit_res_le_of_le_metab p s res₀ hExact _) hSz
        have hBr := coupledEcologyOrbit_unread_breach p s res₀ z hzMem hFloor gzPos hDz T
          (M - (p.grace z - 1)) (hEqM.symm ▸ hUnZ) hSmall
        let ⟨t, _, hLt⟩ := hBr.1
        exact ⟨⟨t, hLt⟩, hBr.2⟩

theorem coupledEcology_fin3_witness :
    let streamOf : Fin 3 → ThoughtStream := fun c =>
      match c.val with
      | 0 => ⟨1, 1, 5, 4⟩
      | 1 => ⟨1, 1, 9, 8⟩
      | _ => ⟨1, 1, 9, 8⟩
    let p : CoupledEcologyParams (Fin 3) :=
      ⟨xs3, streamOf, 2, 3, 2,
        fun c => match c.val with | 0 => 2 | 1 => 3 | _ => 7,
        fun c => match c.val with | 0 => 4 | _ => 8,
        fun _ => 3, 2⟩
    let pTight : CoupledEcologyParams (Fin 3) :=
      ⟨xs3, streamOf, 2, 3, 2,
        fun c => match c.val with | 0 => 2 | 1 => 3 | _ => 7,
        fun c => match c.val with | 0 => 2 | 1 => 3 | _ => 7,
        fun _ => 3, 2⟩
    -- At high reserve res₀ = 6 (> 2 + 2 = 4), constructive schedule preserves Viability.Kernel & Keeps:
    (∃ s_good : Nat → Option (Fin 3),
      Viability.Kernel (coupledEcologyProcess p s_good) (fun st => p.floor ≤ st.res)
        (initCoupledEcologyState 6) ∧
      (∀ c, c ∈ p.cs → ReadingSchedule.Keeps s_good some c 1
        (p.streamOf c).driftPerStep (p.streamOf c).errorMargin)) ∧
    -- At low reserve res₀ = 4 (≤ 4), poolCapOf drops to 1 and (2, 3, 7) is unschedulable:
    (poolCapOf p 4 = 1 ∧
     (¬ ∃ s : Nat → Option (Fin 3),
       ReadingSchedule.Within s (some f3_0) (attnWindowOf p 4 f3_0) ∧
       ReadingSchedule.Within s (some f3_1) (attnWindowOf p 4 f3_1) ∧
       ReadingSchedule.Within s (some f3_2) (attnWindowOf p 4 f3_2)) ∧
     -- Any missed schedule feeds unhandled drift and crashes res < floor:
     (coupledEcologyOrbit p (fun _ => some f3_0) 4 8).res = 0 ∧
     (coupledEcologyOrbit p (fun _ => some f3_0) 4 8).res < p.floor ∧
     -- Under tight grace (2, 3, 7), EVERY single-reader schedule crashes:
     (∀ s : Nat → Option (Fin 3),
       (∃ t : Nat, (coupledEcologyOrbit pTight s 4 t).res < pTight.floor) ∧
       ¬ Viability.Kernel (coupledEcologyProcess pTight s) (fun st => pTight.floor ≤ st.res)
           (initCoupledEcologyState 4))) := by
  intro streamOf p pTight
  have hCoup := bidirectional_material_attentional_coupling p (by decide) (by decide)
  let q : Fin 3 → Nat := fun c => match c.val with | 0 => 2 | _ => 1
  have hHalf := ReadingSchedule.half_suffices (cs := xs3) (a := attnWindowOf p 6) (q := q) (D := 2)
    (fun c hc => by
      rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide)
    (fun c hc => by
      rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide)
    (by decide)
  obtain ⟨s_good, hs_good⟩ := hHalf
  have hA1 := hCoup.1 s_good 6 1 (by decide) (by decide) (fun c hc => by
    refine ⟨?_, ?_, hs_good c hc, ?_⟩
    · rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide
    · rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide
    · rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide)
  have hB2 := hCoup.2.2.2 4 7 f3_0 f3_1 f3_2 (by decide) (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (by decide) (by decide) (by decide) rfl rfl rfl
  have hTightCoup := bidirectional_material_attentional_coupling pTight (by decide) (by decide)
  have hTightB2 := (hTightCoup.2.2.2 4 7 f3_0 f3_1 f3_2 (by decide) (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (by decide) (by decide) (by decide) rfl rfl rfl).2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨s_good, hA1.2.1, hA1.2.2⟩, rfl, hB2.1, by decide, by decide, hTightB2⟩

/-! ## 5. Frontier 2 — Endogenous Interoceptive Salience vs. Panic Cascade -/

theorem interoceptive_salience_preempts_silent_breach
    (routineWin urgentWin warnMargin floor level₀ routineGap lag drift : Nat)
    (hFloor : 0 < floor)
    (hWarn : level₀ ≤ floor + warnMargin)
    (hRoutineMiss : level₀ < floor + (routineGap + lag) * drift)
    (hUrgentMargin : floor + (urgentWin + lag) * drift ≤ level₀) :
    interoceptiveSalience warnMargin floor level₀ = true ∧
    effectiveAttnWindow routineWin urgentWin warnMargin floor level₀ = urgentWin ∧
    level₀ - (routineGap + lag) * drift < floor ∧
    (∀ j : Nat, j ≤ effectiveAttnWindow routineWin urgentWin warnMargin floor level₀ →
      floor ≤ level₀ - (j + lag) * drift) := by
  have hSal : interoceptiveSalience warnMargin floor level₀ = true :=
    (CoreHelpers.natBle_true_iff _ _).mpr hWarn
  have hEff : effectiveAttnWindow routineWin urgentWin warnMargin floor level₀ = urgentWin := by
    unfold effectiveAttnWindow
    rw [hSal, if_pos rfl]
  have hBreach : level₀ - (routineGap + lag) * drift < floor := by
    cases Nat.lt_or_ge (level₀ - (routineGap + lag) * drift) floor with
    | inl hLt => exact hLt
    | inr hGe => exact absurd (add_le_of_pos_le_sub hFloor hGe) (Nat.not_le_of_lt hRoutineMiss)
  refine ⟨hSal, hEff, hBreach, fun j hj => ?_⟩
  rw [hEff] at hj
  have hMul : (j + lag) * drift ≤ (urgentWin + lag) * drift :=
    Nat.mul_le_mul_right drift (Nat.add_le_add_right hj lag)
  have hSum : floor + (j + lag) * drift ≤ level₀ :=
    Nat.le_trans (Nat.add_le_add_left hMul floor) hUrgentMargin
  exact Naturals.le_sub_of_add_le (Nat.add_comm floor _ ▸ hSum)

theorem unbounded_salience_panic_vs_graded_triage (M : Nat) (hLarge : 7 ≤ M) :
    ((3 * M + 2 * M + 6 < 6 * M) ∧
      ∀ s : Nat → Fin 3,
        ¬ (ReadingSchedule.Within s f3_0 (effectiveAttnWindow 8 2 10 2 5) ∧
           ReadingSchedule.Within s f3_1 (effectiveAttnWindow 8 3 10 2 6) ∧
           ReadingSchedule.Within s f3_2 (effectiveAttnWindow 16 M 10 2 9))) ∧
    (let streamOf : Fin 3 → ThoughtStream := fun c =>
       match c.val with
       | 0 => ⟨1, 1, 5, effectiveAttnWindow 8 4 3 2 5⟩
       | 1 => ⟨1, 1, 9, effectiveAttnWindow 8 3 3 2 6⟩
       | _ => ⟨1, 1, 9, effectiveAttnWindow 8 M 3 2 9⟩
     Viability.Kernel
       (SharedPoolProcess
         (innerMetabolicStep 4 (total xs3 (fun c => (streamOf c).metabolicDraw))))
       (fun r => 6 ≤ r ∧ 2 ≤ r) 6 ∧
     ∃ s : Nat → Option (Fin 3),
       (∀ c, c ∈ xs3 → ReadingSchedule.Within s (some c) (streamOf c).attnWindow) ∧
       (∀ c, c ∈ xs3 →
         ReadingSchedule.Keeps s some c 1 (streamOf c).driftPerStep (streamOf c).errorMargin)) := by
  have hPanic0 : effectiveAttnWindow 8 2 10 2 5 = 2 := rfl
  have hPanic1 : effectiveAttnWindow 8 3 10 2 6 = 3 := rfl
  have hPanic2 : effectiveAttnWindow 16 M 10 2 9 = M := rfl
  refine ⟨⟨(ReadingSchedule.two_three_room hLarge).2.2.2, fun s => ?_⟩, ?_⟩
  · rw [hPanic0, hPanic1, hPanic2]
    exact ReadingSchedule.no_two_three (s := s) (x := f3_0) (y := f3_1) (z := f3_2)
      (by decide) (by decide) (by decide) M
  · let streamClean : Fin 3 → ThoughtStream := fun c =>
      match c.val with
      | 0 => ⟨1, 1, 5, 4⟩
      | 1 => ⟨1, 1, 9, 8⟩
      | _ => ⟨1, 1, 9, 8⟩
    let q : Fin 3 → Nat := fun c => match c.val with | 0 => 2 | _ => 1
    change Viability.Kernel
        (SharedPoolProcess
          (innerMetabolicStep 4 (total xs3 (fun c => (streamClean c).metabolicDraw))))
        (fun r => 6 ≤ r ∧ 2 ≤ r) 6 ∧
      ∃ s : Nat → Option (Fin 3),
        (∀ c, c ∈ xs3 → ReadingSchedule.Within s (some c) (streamClean c).attnWindow) ∧
        (∀ c, c ∈ xs3 →
          ReadingSchedule.Keeps s some c 1 (streamClean c).driftPerStep (streamClean c).errorMargin)
    refine constructive_inner_ecology_viable xs3 streamClean q 2 1 2 6 4
      (by decide) (by decide) ?_ ?_ (by decide) ?_
    · intro c hc
      rcases ListTests.mem_cons_iff.mp hc with rfl | hc1
      · decide
      · rcases ListTests.mem_cons_iff.mp hc1 with rfl | hc2
        · decide
        · rw [ListTests.mem_singleton_iff.mp hc2]; decide
    · intro c hc
      rcases ListTests.mem_cons_iff.mp hc with rfl | hc1
      · decide
      · rcases ListTests.mem_cons_iff.mp hc1 with rfl | hc2
        · decide
        · rw [ListTests.mem_singleton_iff.mp hc2]; decide
    · intro c hc
      rcases ListTests.mem_cons_iff.mp hc with rfl | hc1
      · decide
      · rcases ListTests.mem_cons_iff.mp hc1 with rfl | hc2
        · decide
        · rw [ListTests.mem_singleton_iff.mp hc2]; decide

/-! ## 8a. Parametric Cross-Substrate Pillar I (`OrderedEcologySpec`) -/

structure OrderedEcologySpec (V : Type) where
  scale : Viability.OrderedScale V
  floor : V
  renewal : V
  metabDraw : V
  driftDraw : V
  stepRes : V → V → V → V
  iterAdd : Nat → V → V
  add_comm : ∀ a b : V, scale.add a b = scale.add b a
  add_assoc : ∀ a b c : V, scale.add (scale.add a b) c = scale.add a (scale.add b c)
  iterAdd_zero : ∀ d : V, iterAdd 0 d = scale.zero
  iterAdd_succ : ∀ n : Nat, ∀ d : V, iterAdd (n + 1) d = scale.add (iterAdd n d) d
  step_preserves : ∀ r b renew draw : V,
    scale.le draw renew → scale.le b r → scale.le b (stepRes r renew draw)
  step_drain_bound : ∀ r renew draw delta : V,
    scale.le floor (stepRes r renew draw) →
    scale.le (scale.add renew delta) draw →
    scale.le (scale.add (stepRes r renew draw) delta) r
  archimedean_breach : ∀ res₀ delta : V,
    ¬ scale.le delta scale.zero →
    ∃ n : Nat, ¬ scale.le (scale.add floor (iterAdd n delta)) res₀

def ecologyStep {V : Type} (spec : OrderedEcologySpec V) (r : V) : V :=
  spec.stepRes r spec.renewal (spec.scale.add spec.metabDraw spec.driftDraw)

def ecologyProcess {V : Type} (spec : OrderedEcologySpec V) : Generative.Process V Unit :=
  Viability.disturbed (fun r (_ : Unit) => ecologyStep spec r) (fun _ => True)

def ecologyOrbit {V : Type} (spec : OrderedEcologySpec V) (res₀ : V) : Nat → V
  | 0 => res₀
  | t + 1 => ecologyStep spec (ecologyOrbit spec res₀ t)

theorem ecologyOrbit_shift {V : Type} (spec : OrderedEcologySpec V) (res₀ : V) :
    ∀ t : Nat, ecologyOrbit spec res₀ (t + 1) = ecologyOrbit spec (ecologyStep spec res₀) t
  | 0 => rfl
  | t + 1 => congrArg (ecologyStep spec) (ecologyOrbit_shift spec res₀ t)

theorem kernel_ecologyOrbit {V : Type} (spec : OrderedEcologySpec V) (guard : V → Prop) :
    ∀ (t : Nat) (res₀ : V),
      Viability.Kernel (ecologyProcess spec) guard res₀ →
      guard (ecologyOrbit spec res₀ t)
  | 0, _, hK => (Viability.kernel_step_iff.mp hK).1
  | t + 1, res₀, hK => by
    rw [ecologyOrbit_shift]
    exact kernel_ecologyOrbit spec guard t (ecologyStep spec res₀)
      ((Viability.kernel_step_iff.mp hK).2 () _ ⟨trivial, rfl⟩)

theorem scale_ecology_viable_kernel {V : Type} (spec : OrderedEcologySpec V) (res₀ : V)
    (hInit : spec.scale.le spec.floor res₀)
    (hBal : spec.scale.le (spec.scale.add spec.metabDraw spec.driftDraw) spec.renewal) :
    Viability.Kernel (ecologyProcess spec) (fun r => spec.scale.le spec.floor r) res₀ ∧
    (∀ t : Nat, spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) := by
  let cert : Viability.Certificate (ecologyProcess spec)
      (fun r => spec.scale.le spec.floor r) (fun r => spec.scale.le spec.floor r) :=
    ⟨fun _ hr => hr, fun r _ _ hStep hr => by
      rcases hStep with ⟨_, rfl⟩
      exact spec.step_preserves r spec.floor spec.renewal
        (spec.scale.add spec.metabDraw spec.driftDraw) hBal hr⟩
  have hK := cert.kernel hInit
  exact ⟨hK, fun t => kernel_ecologyOrbit spec (fun r => spec.scale.le spec.floor r) t res₀ hK⟩

theorem scale_ecology_drain_accumulates {V : Type} (spec : OrderedEcologySpec V) (res₀ delta : V)
    (hDrain : spec.scale.le (spec.scale.add spec.renewal delta)
      (spec.scale.add spec.metabDraw spec.driftDraw)) :
    ∀ n : Nat,
      (∀ t : Nat, t ≤ n → spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) →
      spec.scale.le (spec.scale.add (ecologyOrbit spec res₀ n) (spec.iterAdd n delta)) res₀
  | 0, _ => by
    rw [spec.iterAdd_zero, spec.scale.add_zero]
    exact spec.scale.le_refl res₀
  | n + 1, hAll => by
    have hPrev := scale_ecology_drain_accumulates spec res₀ delta hDrain n
      (fun t ht => hAll t (Nat.le_trans ht (Nat.le_succ n)))
    have hStepBound : spec.scale.le
        (spec.scale.add (ecologyOrbit spec res₀ (n + 1)) delta)
        (ecologyOrbit spec res₀ n) :=
      spec.step_drain_bound (ecologyOrbit spec res₀ n) spec.renewal
        (spec.scale.add spec.metabDraw spec.driftDraw) delta
        (hAll (n + 1) (Nat.le_refl _)) hDrain
    have hAssoc : spec.scale.add (ecologyOrbit spec res₀ (n + 1)) (spec.iterAdd (n + 1) delta) =
        spec.scale.add (spec.scale.add (ecologyOrbit spec res₀ (n + 1)) delta) (spec.iterAdd n delta) := by
      rw [spec.iterAdd_succ, spec.add_comm (spec.iterAdd n delta) delta, ← spec.add_assoc]
    rw [hAssoc]
    exact spec.scale.le_trans
      (spec.scale.add_le_add hStepBound (spec.scale.le_refl (spec.iterAdd n delta))) hPrev

theorem scale_ecology_overload_breaches {V : Type} (spec : OrderedEcologySpec V)
    (res₀ delta : V) (hPos : ¬ spec.scale.le delta spec.scale.zero)
    (hDrain : spec.scale.le (spec.scale.add spec.renewal delta)
      (spec.scale.add spec.metabDraw spec.driftDraw)) :
    ¬ (∀ t : Nat, spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) ∧
    ¬ Viability.Kernel (ecologyProcess spec) (fun r => spec.scale.le spec.floor r) res₀ := by
  have hNotAll : ¬ (∀ t : Nat, spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) := by
    intro hAll
    obtain ⟨n, hn⟩ := spec.archimedean_breach res₀ delta hPos
    have hAcc := scale_ecology_drain_accumulates spec res₀ delta hDrain n (fun t _ => hAll t)
    have hFl := spec.scale.le_trans
      (spec.scale.add_le_add (hAll n) (spec.scale.le_refl (spec.iterAdd n delta))) hAcc
    exact hn hFl
  exact ⟨hNotAll, fun hK => hNotAll (fun t =>
    kernel_ecologyOrbit spec (fun r => spec.scale.le spec.floor r) t res₀ hK)⟩

def findScaleBreachAux {V : Type} (spec : OrderedEcologySpec V) (leBool : V → V → Bool)
    (res₀ : V) : Nat → Option Nat
  | 0 => if leBool spec.floor res₀ then none else some 0
  | n + 1 =>
    match findScaleBreachAux spec leBool res₀ n with
    | some t => some t
    | none => if leBool spec.floor (ecologyOrbit spec res₀ (n + 1)) then none else some (n + 1)

theorem findScaleBreachAux_some {V : Type} (spec : OrderedEcologySpec V)
    (leBool : V → V → Bool) (hLeBool : ∀ a b, leBool a b = true ↔ spec.scale.le a b)
    (res₀ : V) :
    ∀ n t : Nat, findScaleBreachAux spec leBool res₀ n = some t →
      t ≤ n ∧ ¬ spec.scale.le spec.floor (ecologyOrbit spec res₀ t)
  | 0, t, h => by
    unfold findScaleBreachAux at h
    cases hB : leBool spec.floor res₀ with
    | true => rw [hB, if_pos rfl] at h; exact nomatch h
    | false =>
      rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h
      have ht0 : 0 = t := Option.some.inj h
      subst ht0
      exact ⟨Nat.le_refl 0, fun hLe => Bool.noConfusion ((hLeBool _ _).mpr hLe ▸ hB)⟩
  | n + 1, t, h => by
    unfold findScaleBreachAux at h
    cases hPrev : findScaleBreachAux spec leBool res₀ n with
    | some t0 =>
      rw [hPrev] at h
      have htEq : t0 = t := Option.some.inj h
      subst htEq
      have hRec := findScaleBreachAux_some spec leBool hLeBool res₀ n t0 hPrev
      exact ⟨Nat.le_trans hRec.1 (Nat.le_succ n), hRec.2⟩
    | none =>
      rw [hPrev] at h
      cases hB : leBool spec.floor (ecologyOrbit spec res₀ (n + 1)) with
      | true => rw [hB, if_pos rfl] at h; exact nomatch h
      | false =>
        rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h
        have htEq : n + 1 = t := Option.some.inj h
        subst htEq
        exact ⟨Nat.le_refl _, fun hLe => Bool.noConfusion ((hLeBool _ _).mpr hLe ▸ hB)⟩

theorem findScaleBreachAux_none {V : Type} (spec : OrderedEcologySpec V)
    (leBool : V → V → Bool) (hLeBool : ∀ a b, leBool a b = true ↔ spec.scale.le a b)
    (res₀ : V) :
    ∀ n : Nat, findScaleBreachAux spec leBool res₀ n = none →
      ∀ t : Nat, t ≤ n → spec.scale.le spec.floor (ecologyOrbit spec res₀ t)
  | 0, h, t, ht => by
    unfold findScaleBreachAux at h
    cases hB : leBool spec.floor res₀ with
    | false => rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h; exact nomatch h
    | true =>
      have ht0 : t = 0 := Nat.le_zero.mp ht
      subst ht0
      exact (hLeBool _ _).mp hB
  | n + 1, h, t, ht => by
    unfold findScaleBreachAux at h
    cases hPrev : findScaleBreachAux spec leBool res₀ n with
    | some t0 => rw [hPrev] at h; exact nomatch h
    | none =>
      rw [hPrev] at h
      cases hB : leBool spec.floor (ecologyOrbit spec res₀ (n + 1)) with
      | false => rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h; exact nomatch h
      | true =>
        cases Nat.lt_or_ge t (n + 1) with
        | inl hLt =>
          exact findScaleBreachAux_none spec leBool hLeBool res₀ n hPrev t (Nat.le_of_lt_succ hLt)
        | inr hGe =>
          have htEq : t = n + 1 := Nat.le_antisymm ht hGe
          subst htEq
          exact (hLeBool _ _).mp hB

theorem scale_ecology_overload_breaches_within {V : Type} (spec : OrderedEcologySpec V)
    (leBool : V → V → Bool) (hLeBool : ∀ a b, leBool a b = true ↔ spec.scale.le a b)
    (res₀ delta : V) (n : Nat)
    (hN : ¬ spec.scale.le (spec.scale.add spec.floor (spec.iterAdd n delta)) res₀)
    (hDrain : spec.scale.le (spec.scale.add spec.renewal delta)
      (spec.scale.add spec.metabDraw spec.driftDraw)) :
    ∃ t : Nat, t ≤ n ∧ ¬ spec.scale.le spec.floor (ecologyOrbit spec res₀ t) := by
  cases hF : findScaleBreachAux spec leBool res₀ n with
  | some t => exact ⟨t, findScaleBreachAux_some spec leBool hLeBool res₀ n t hF⟩
  | none =>
    have hAll := findScaleBreachAux_none spec leBool hLeBool res₀ n hF
    have hAcc := scale_ecology_drain_accumulates spec res₀ delta hDrain n hAll
    exact absurd (spec.scale.le_trans
      (spec.scale.add_le_add (hAll n (Nat.le_refl n)) (spec.scale.le_refl (spec.iterAdd n delta)))
      hAcc) hN

def natEcologySpec (floor renewal metabDraw driftDraw : Nat) (hFloor : 0 < floor) :
    OrderedEcologySpec Nat where
  scale := Viability.natOrderedScale
  floor := floor
  renewal := renewal
  metabDraw := metabDraw
  driftDraw := driftDraw
  stepRes r renew draw := (r + renew) - draw
  iterAdd n d := n * d
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  iterAdd_zero d := Nat.zero_mul d
  iterAdd_succ n d := Nat.succ_mul n d
  step_preserves r b renew draw hBal hb :=
    Naturals.le_sub_of_add_le (Nat.add_comm b draw ▸ Nat.add_le_add hb hBal)
  step_drain_bound r renew draw delta hFl hDr := by
    have hPos : 0 < (r + renew) - draw := Nat.lt_of_lt_of_le hFloor hFl
    have hDrawLe : draw ≤ r + renew := by
      cases Nat.lt_or_ge (r + renew) draw with
      | inl hLt =>
        rw [sub_eq_zero_of_le (Nat.le_of_lt hLt)] at hPos
        exact absurd hPos (Nat.lt_irrefl 0)
      | inr hOk => exact hOk
    have hSum : ((r + renew) - draw + delta) + renew ≤ r + renew := by
      rw [Nat.add_assoc ((r + renew) - draw) delta renew, Nat.add_comm delta renew]
      exact Nat.le_trans (Nat.add_le_add_left hDr ((r + renew) - draw))
        (Nat.le_of_eq (Naturals.sub_add_cancel hDrawLe))
    have hCancel : ∀ a b k : Nat, a + k ≤ b + k → a ≤ b := by
      intro a b k h
      induction k with
      | zero => exact h
      | succ k ih => exact ih (Nat.le_of_succ_le_succ h)
    exact hCancel _ _ renew hSum
  archimedean_breach res₀ delta hPos := by
    have hDeltaPos : 0 < delta := by
      cases Nat.lt_or_ge 0 delta with
      | inl hLt => exact hLt
      | inr hGe => exact absurd hGe hPos
    refine ⟨res₀ + 1, fun hLe => ?_⟩
    have hMul : res₀ + 1 ≤ (res₀ + 1) * delta :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one (res₀ + 1)).symm)
        (Nat.mul_le_mul_left (res₀ + 1) hDeltaPos)
    have hLt : res₀ < floor + (res₀ + 1) * delta :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self res₀) (Nat.le_trans hMul (Nat.le_add_left _ floor))
    exact Nat.not_le_of_lt hLt hLe

theorem nat_ecology_via_ordered_spec
    (floor res₀ renewal metabDraw driftDraw : Nat) (hFloor : 0 < floor) :
    let spec := natEcologySpec floor renewal metabDraw driftDraw hFloor
    (floor ≤ res₀ → metabDraw + driftDraw ≤ renewal →
      Viability.Kernel (ecologyProcess spec) (fun r => floor ≤ r) res₀ ∧
      ∀ t : Nat, floor ≤ ecologyOrbit spec res₀ t) ∧
    (renewal < metabDraw + driftDraw →
      ¬ (∀ t : Nat, floor ≤ ecologyOrbit spec res₀ t) ∧
      ¬ Viability.Kernel (ecologyProcess spec) (fun r => floor ≤ r) res₀) := by
  intro spec
  refine ⟨fun hInit hBal => scale_ecology_viable_kernel spec res₀ hInit hBal,
    fun hDrain => ?_⟩
  let delta := (metabDraw + driftDraw) - renewal
  have hPos : 0 < delta := SupportGated.sub_pos_of_lt hDrain
  have hNotLe : ¬ (delta ≤ 0) := Nat.not_le_of_gt hPos
  have hEq : renewal + delta = metabDraw + driftDraw :=
    Naturals.add_sub_of_le (Nat.le_of_lt hDrain)
  exact scale_ecology_overload_breaches spec res₀ delta hNotLe (Nat.le_of_eq hEq)

end GenerativeViability
