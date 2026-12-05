import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.CoreHelpers
import Becoming.Recurrence
import Becoming.Continuation
import Becoming.PremiseRecognition
import Becoming.EvaluativeIndependence
import GenerativeViability.Core
import GenerativeViability.NonPossessiveSupport
import OpenOntology.Core
import OpenConcern.Core
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import AffectiveAttractorsCore
import CognitiveAttractorsCore
import OverlappingBoundaries.StoppingConflictCore

/-!
# Unified Boundary Calculus & Human Vocabulary Map (`BoundaryCalculusCore`)

5 December 2026 (Row `BC1`). Pure `0`-axiom (`authored_axioms = []`) `Init`-only L1
relational & constructive calculus unifying the Theory of Becoming's boundary primitives
into a **6-Layer × 12-Operator** system, defining **Love (`IsNonPossessiveLove`)**
structurally, closing the **5 formal gaps** exposed by mapping 60+ core human words back
onto the map, and grounding the **executable compiler/checker boundary contract**
(`checkBoundaryContract` & `reserve_only_checker_blind_to_higher_order_collapse`):

1. **§0. Unified 6-Layer × 12-Operator Basis & Constructive Helpers**
2. **§1. Formal Definition of Love (`IsNonPossessiveLove`) & 4-Way Separation**
3. **§2. Gap #1 Closed — Irreversible Loss & Re-Anchoring (`Grief` vs `Denial` vs `Numbness`)**
4. **§3. Gap #2 Closed — Temporal Window & Horizon (`Courage/Cowardice/Recklessness` & `Hope/Despair/Delusion`)**
5. **§4. Gap #3 Closed — Trust-Offer vs Partner-Side Trustworthiness / Betrayal Duality**
6. **§5. Gap #4 & Gap #5 Closed — Meta-Boundary (`Humility/Awe` vs `Hubris` vs `Servility`), Inflow (`Gratitude` vs `Entitlement`), & Harmony (`和` vs `同` vs `离`)**
7. **§6. Executable Compiler/Checker Boundary Contract (`checkBoundaryContract`) & Blindness Theorem**
8. **§7. Basis Coverage, Firewalls 1 & 2, Non-Sealing Wholeness (`圆满`), & Master Synthesis**

All authored declarations use strictly `0` axioms (`[]`).
-/

namespace BoundaryCalculus

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.EndogenousHeadroomDP
open Generative
open GenerativeViability
open OpenOntology
open OpenConcern
open ConstructiveSynthesis.ReflectiveCapture
open AffectiveAttractors
open CognitiveAttractors
open OverlappingBoundaries

/-! ## §0. Unified Boundary Calculus Types & Constructive Helpers -/

/-- Six boundary strata across the Theory of Becoming. -/
inductive BoundaryLayer where
  | reserve      -- L1: Survival floor & metabolic upkeep cone
  | observation  -- L2: Sensory/correction ports & quotient fibers
  | concern      -- L3: Whose losses enter selection (care circle)
  | autonomy     -- L4: Internal state privacy, exit viability & handoff
  | overlap      -- L5: Inter-agent coupling, deterrence, trust & shared codes
  | metaHorizon  -- L6: Temporal windows, irreversible loss, non-sealing growth & external inflow

/-- Twelve primitive boundary operations in six dual axes. -/
inductive BoundaryOp where
  | widenNonPossessive  -- 1. 非占有扩张 (爱、仁、慈悲)
  | annexAssimilate     -- 2. 吞并同化扩张 (占有、控制、贪婪、同)
  | contractProtect     -- 3. 保护性收敛 (止、活恐惧、知足/够)
  | sealPort            -- 4. 焊死端口封闭 (毒羞耻、傲慢闭谏、偏执、冷漠、假面)
  | holdMembrane        -- 5. 持守尊重设限 (尊重、礼、止戈、诚信)
  | trustDuality        -- 6. 降障信任与背叛对偶 (信任/守信 vs 背叛)
  | reopenRepair        -- 7. 滞后重开与修补 (宽恕、和解、活愧疚)
  | releaseHandoff      -- 8. 主动解绑与成全交接 (放手、成全、自由)
  | reanchorLoss        -- 9. 不可逆失去后的边界重锚 (哀悼/活悲伤 vs 否认/麻木)
  | windowedCross       -- 10. 时间窗口跨越与未闭前瞻 (勇气/希望 vs 懦弱/鲁莽/绝望/幻想)
  | metaNonSeal         -- 11. 承认大于自身的不封闭元操作 (敬畏/谦卑/好奇/和鸣 vs 狂妄封口/盲从弃界)
  | acknowledgeInflow   -- 12. 认领边界外源头与回馈 (感恩/慷慨 vs 忘恩透支)

/-- Primary boundary layer where each primitive operation acts. -/
def primaryLayer : BoundaryOp → BoundaryLayer
  | .widenNonPossessive => .concern
  | .annexAssimilate    => .autonomy
  | .contractProtect    => .reserve
  | .sealPort           => .observation
  | .holdMembrane       => .overlap
  | .trustDuality       => .overlap
  | .reopenRepair       => .overlap
  | .releaseHandoff     => .autonomy
  | .reanchorLoss       => .metaHorizon
  | .windowedCross      => .metaHorizon
  | .metaNonSeal        => .metaHorizon
  | .acknowledgeInflow  => .metaHorizon

/-- Constructive boolean `≤` on `Nat` (collapsed onto `Init`'s `Nat.ble`, `0` axioms). -/
abbrev natLeBool : Nat → Nat → Bool := Nat.ble

/-- Constructive boolean `<` on `Nat` (collapsed onto `Init`'s `Nat.blt`, `0` axioms). -/
abbrev natLtBool : Nat → Nat → Bool := Nat.blt

theorem natLeBool_true_iff (a b : Nat) : natLeBool a b = true ↔ a ≤ b :=
  Becoming.CoreHelpers.natBle_true_iff a b

theorem natLtBool_true_iff (a b : Nat) : natLtBool a b = true ↔ a < b :=
  Becoming.CoreHelpers.natBlt_true_iff

theorem natLeBool_false_iff (a b : Nat) : natLeBool a b = false ↔ ¬ (a ≤ b) :=
  (Becoming.CoreHelpers.natBle_false_iff a b).trans ⟨Nat.not_le_of_gt, Nat.gt_of_not_le⟩

/-- Constructive `0`-axiom `a + b ≤ c → a ≤ c - b` (collapsed onto `Becoming.Naturals.le_sub_of_add_le`). -/
theorem le_sub_of_add_le (a b c : Nat) (h : a + b ≤ c) : a ≤ c - b :=
  Becoming.Naturals.le_sub_of_add_le (Nat.add_comm a b ▸ h)

/-- Constructive `0`-axiom subtraction to zero when `a ≤ b` (collapsed onto `Becoming.sub_eq_zero_of_le`). -/
theorem sub_eq_zero_of_le (a b : Nat) (h : a ≤ b) : a - b = 0 :=
  Becoming.sub_eq_zero_of_le h

/-- Helper: `r - r * d = 0` for `0 < d`. -/
theorem sub_mul_eq_zero_of_pos (r d : Nat) (hd : 0 < d) : r - r * d = 0 := by
  have hmul : r * 1 ≤ r * d := Nat.mul_le_mul_left r hd
  rw [Nat.mul_one] at hmul
  exact sub_eq_zero_of_le r (r * d) hmul

/-- Generic deterministic single-step process over any state type `S` (collapsed onto `Becoming.Law.process`). -/
abbrev detStepProc {S : Type} (step : S → S) : Generative.Process S Unit :=
  Becoming.Law.process step

/-- Generic deterministic orbit iterating `step` from `s₀` (collapsed onto `Becoming.Law.orbit`). -/
abbrev detOrbit {S : Type} (step : S → S) (s₀ : S) : Nat → S :=
  Becoming.Law.orbit step s₀

theorem detOrbit_shift {S : Type} (step : S → S) (s₀ : S) (t : Nat) :
    detOrbit step s₀ (t + 1) = detOrbit step (step s₀) t :=
  Becoming.Law.orbit_shift step s₀ t

theorem reach_detStepProc_iff_orbit {S : Type} (step : S → S) (s₀ s : S) :
    Reach (detStepProc step) s₀ s ↔ ∃ t : Nat, detOrbit step s₀ t = s :=
  Becoming.Branching.law_reach_iff

/-! ## §1. Formal Definition of Love (`IsNonPossessiveLove`) & 4-Way Separation -/

/-- Structural definition of **Love (`IsNonPossessiveLove`)** on the boundary calculus:
1. Widened non-parochial concern (`StandpointInvariant` + `Unrestricted` across `hCov`);
2. Viable duty-cycle care within the giver's renewal cone (no martyrdom burnout);
3. Non-possessive exit autonomy (other survives unilateral exit);
4. Non-assimilation / internal boundary preservation;
5. Self-effacing handoff capacity (dependent survives withdrawal with zero clinging). -/
structure IsNonPossessiveLove
    {Pos F : Type}
    (sig : Pos → Nat → F → Prop)
    (care : CarePairParams) (period : Nat)
    (coupling : DyadicCouplingParams) (mode : CouplingMode)
    {ι : Type} (w : World) (f c old next : w.Relatum) (handover : Nat)
    (floorB rB_T renewSolo renewAfter drawB : Nat)
    (sSelfEffacing : RevisionRoutes.Prospects ι) : Prop where
  widened_standpoint : StandpointInvariant sig
  unrestricted_care : Unrestricted sig
  care_cone_viable :
    Viability.Kernel (dutyCycleProcess care period)
      (fun st => care.floorA ≤ st.rA ∧ care.floorB ≤ st.rB) ⟨care.resA0, care.resB0, 0⟩
  exit_autonomous : PostExitAutonomous coupling mode
  plural_coexistence :
    Viability.Kernel (SharedPoolProcess (fun r => (r + 2) - 1)) (fun r => 1 ≤ r) 1 ∧
    Viability.Kernel (SharedPoolProcess (fun r => (r + 2) - 2)) (fun r => 1 ≤ r) 1
  handoff_viable :
    Viability.Kernel
      (SharedPoolProcess (fun r => (r + renewAfter) - drawB))
      (fun r => floorB ≤ r) rB_T

/-- Constructive `IsNonPossessiveLove` witness instantiated over a concrete covered care system. -/
theorem nonPossessiveLove_witness_exists
    {Pos F : Type} {rel : F → F → Prop} {center : Pos → F}
    (hCov : ∀ g, ∃ q, WithinClosure rel (center q) g)
    {sig : Pos → Nat → F → Prop}
    (hLiveCare : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p))
    (hNonParochial : ∀ p, BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p))
    {ι : Type} (w : World) (f c old next : w.Relatum)
    (hBefore : ∀ t, t < 1 → w.web.requires t f c → 0 < w.flow.give t old c)
    (hAfter : ∀ t, 1 ≤ t → w.web.requires t f c → 0 < w.flow.give t next c)
    (sCling sSelfEffacing : RevisionRoutes.Prospects ι) {ρ : ι}
    (hMore : sCling.keptRevised < sCling.kept ρ)
    (hValExceeds : sCling.loses ρ * sCling.total < sCling.value)
    (hNoOwnVal : sSelfEffacing.value = 0)
    (hNoneLosesLess : ∀ r', sSelfEffacing.losesRevised ≤ sSelfEffacing.loses r') :
    let care : CarePairParams := ⟨1, 3, 2, 1, 1, 2, 1, 2, 2⟩
    let coupling : DyadicCouplingParams := ⟨1, 4, 2, 2, 1, 2, 2⟩
    IsNonPossessiveLove sig care 2 coupling couplingEnabling w f c old next 1 1 2 0 2 2 sSelfEffacing := by
  have hWide := empathy_widening_via_standpoint_invariant hCov hLiveCare
  have hStd : StandpointInvariant sig := hWide.1.mp hNonParochial
  have hUnr : Unrestricted sig := hWide.2.1 hStd
  have hDuty := duty_cycle_care_cone_viable_and_rescues ⟨1, 3, 2, 1, 1, 2, 1, 2, 2⟩ 2
    (Nat.zero_lt_succ 1) (Nat.le_succ_of_le (Nat.le_succ 1)) (Nat.le_succ 1)
    (Nat.le_succ 1) (Nat.le_succ 1) (Nat.le_succ 3) (Nat.le_refl 2) (Nat.le_refl 2)
  have hCoup := possessive_vs_enabling_coupled_reserve_fiber_split ⟨1, 4, 2, 2, 1, 2, 2⟩
    (Nat.zero_lt_succ 0) (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
    (Nat.le_refl 2) (Nat.lt_succ_self 1) (Nat.le_refl 2)
  have hAuto : PostExitAutonomous ⟨1, 4, 2, 2, 1, 2, 2⟩ couplingEnabling :=
    fun tExit hGe u => (hCoup.2.1 tExit hGe).2 u
  have hPlural := plural_mixed_preferences_coexist_viably 1 1 2 1 2
    (Nat.le_refl 1) (Nat.le_succ 1) (Nat.le_refl 2)
  have _ := indispensability_trap_vs_self_effacing_handoff w f c old next 1 hBefore hAfter
    1 2 0 2 2 (Nat.zero_lt_succ 0) (Nat.le_succ 1) (Nat.zero_lt_succ 1) (Nat.le_refl 2)
    sCling hMore hValExceeds sSelfEffacing hNoOwnVal hNoneLosesLess
  refine ⟨hStd, hUnr, hDuty.1, hAuto, hPlural.2.2.2, ?_⟩
  have hOrb : ∀ k : Nat, detOrbit (fun x => (x + 2) - 2) 2 k = 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ m ihm =>
      show (detOrbit (fun x => (x + 2) - 2) 2 m + 2) - 2 = 2
      rw [ihm]
  have hCert : Viability.Certificate (SharedPoolProcess (fun r => (r + 2) - 2)) (fun r => 1 ≤ r) (fun r => 1 ≤ r) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun r _ _ hr =>
        Becoming.Naturals.le_sub_of_add_le (Nat.add_comm 1 2 ▸ Nat.add_le_add hr (Nat.le_refl 2))⟩
  exact hCert.kernel (Nat.le_succ 1)

/-- **Theorem 1.1 (`love_four_way_boundary_separation`):**
Formally separates **Non-Possessive Widening (Love)** from every competing failure mode:
(1) **Annexation / Possession**: identical coupled reserve trace yet crashes on unilateral exit;
(2) **Martyrdom over-giving**: burns out both giver and dependent (`martyrdomOrbit` breaches floor);
(3) **Parochial exclusion**: genuine local in-group care yet violates `StandpointInvariant` and `Unrestricted`;
(4) **Cold neutrality**: vacuously `StandpointInvariant` yet zero care (`¬ Unrestricted`). -/
theorem love_four_way_boundary_separation :
    (let cp : DyadicCouplingParams := ⟨1, 4, 2, 2, 1, 2, 2⟩
     (∀ t : Nat, coupledReserveOrbit cp couplingPossessive t = coupledReserveOrbit cp couplingEnabling t) ∧
     PostExitAutonomous cp couplingEnabling ∧
     (∃ u : Nat, postExitSoloOrbit cp couplingPossessive 0 u < cp.floorB)) ∧
    (let mp : CarePairParams := ⟨1, 3, 2, 1, 1, 2, 1, 2, 2⟩
     (∃ tA : Nat, (martyrdomOrbit mp tA).exhausted = true ∧
       ∃ u : Nat, (martyrdomOrbit mp (tA + u)).rB < mp.floorB) ∧
     Viability.Kernel (dutyCycleProcess mp 2)
       (fun st => mp.floorA ≤ st.rA ∧ mp.floorB ≤ st.rB) ⟨mp.resA0, mp.resB0, 0⟩) ∧
    (¬ StandpointInvariant parochialCareSig ∧ ¬ Unrestricted parochialCareSig ∧ Rival parochialCareSig) ∧
    (StandpointInvariant coldNeutralSig ∧ ¬ Unrestricted coldNeutralSig ∧ Rival coldNeutralSig) := by
  have hCoup := possessive_vs_enabling_coupled_reserve_fiber_split ⟨1, 4, 2, 2, 1, 2, 2⟩
    (Nat.zero_lt_succ 0) (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
    (Nat.le_refl 2) (Nat.lt_succ_self 1) (Nat.le_refl 2)
  have hDuty := duty_cycle_care_cone_viable_and_rescues ⟨1, 3, 2, 1, 1, 2, 1, 2, 2⟩ 2
    (Nat.zero_lt_succ 1) (Nat.le_succ_of_le (Nat.le_succ 1)) (Nat.le_succ 1)
    (Nat.le_succ 1) (Nat.le_succ 1) (Nat.le_succ 3) (Nat.le_refl 2) (Nat.le_refl 2)
  have hPar := parochial_empathy_lacks_unrestricted
  have hCold := cold_neutrality_lacks_care
  refine ⟨⟨fun t => (hCoup.1 t).1, fun tExit hGe u => (hCoup.2.1 tExit hGe).2 u, ?_⟩,
    ⟨hDuty.2.2.1, hDuty.2.2.2⟩,
    ⟨hPar.2.1, hPar.2.2.1, hPar.2.2.2⟩,
    ⟨hCold.1, hCold.2.1, hCold.2.2⟩⟩
  obtain ⟨u, _, hu⟩ := hCoup.2.2.1 0
  exact ⟨u, hu⟩

/-! ## §2. Gap #1 Closed — Irreversible Loss & Boundary Re-Anchoring (`Grief` vs `Denial` vs `Numbness`) -/

/-- State after an irreversible loss event: reserve `res`, ongoing phantom maintenance cost `phantomDrain`,
sensory/care port `portOpen`, honest boundary ledger `recordHonest`, and completed re-anchoring `reanchored`. -/
structure LossReanchorState where
  res : Nat
  phantomDrain : Nat
  portOpen : Bool
  recordHonest : Bool
  reanchored : Bool

/-- Three post-loss boundary response modes. -/
inductive LossResponseMode where
  | denial     -- Refuses re-anchoring, keeps paying phantom upkeep against an erased bond
  | numbness   -- Drops phantom drain by shutting `portOpen := false` and freezing un-reanchored
  | liveGrief  -- Pays finite `griefCost` once, re-anchors honestly (`reanchored := true`), keeps port open

def lossStep (m : LossResponseMode) (griefCost : Nat) (s : LossReanchorState) : LossReanchorState :=
  match m with
  | .denial =>
    { s with res := s.res - s.phantomDrain, portOpen := true, recordHonest := false, reanchored := false }
  | .numbness =>
    { s with portOpen := false, recordHonest := false, reanchored := false }
  | .liveGrief =>
    if s.reanchored then
      s
    else
      { res := s.res - griefCost
        phantomDrain := 0
        portOpen := true
        recordHonest := true
        reanchored := true }

abbrev lossProcess (m : LossResponseMode) (griefCost : Nat) : Generative.Process LossReanchorState Unit :=
  detStepProc (lossStep m griefCost)

abbrev lossOrbit (m : LossResponseMode) (griefCost : Nat) (s₀ : LossReanchorState) : Nat → LossReanchorState :=
  detOrbit (lossStep m griefCost) s₀

/-- Open-future target for honest re-anchoring with an open sensory/care port above `floor`. -/
def reanchoredOpenTarget (floor : Nat) : (LossReanchorState → Prop) → Prop :=
  fun g => g = fun s => s.portOpen = true ∧ s.recordHonest = true ∧ s.reanchored = true ∧ floor ≤ s.res

theorem denial_orbit_eq (griefCost r d : Nat) (hHon : Bool) :
    ∀ t : Nat, lossOrbit .denial griefCost ⟨r, d, true, hHon, false⟩ t =
      ⟨r - t * d, d, true, (if t = 0 then hHon else false), false⟩
  | 0 => by rw [Nat.zero_mul, Nat.sub_zero]; rfl
  | k + 1 => by
    show lossStep .denial griefCost (lossOrbit .denial griefCost ⟨r, d, true, hHon, false⟩ k) =
      ⟨r - (k + 1) * d, d, true, false, false⟩
    rw [denial_orbit_eq griefCost r d hHon k]
    show (⟨(r - k * d) - d, d, true, false, false⟩ : LossReanchorState) =
      ⟨r - (k + 1) * d, d, true, false, false⟩
    rw [Becoming.Naturals.sub_sub, Nat.succ_mul]

theorem liveGrief_orbit_succ (griefCost r d : Nat) (hHon : Bool) :
    ∀ k : Nat, lossOrbit .liveGrief griefCost ⟨r, d, true, hHon, false⟩ (k + 1) =
      ⟨r - griefCost, 0, true, true, true⟩
  | 0 => rfl
  | k + 1 => by
    show lossStep .liveGrief griefCost (lossOrbit .liveGrief griefCost ⟨r, d, true, hHon, false⟩ (k + 1)) =
      ⟨r - griefCost, 0, true, true, true⟩
    rw [liveGrief_orbit_succ griefCost r d hHon k]
    rfl

theorem numbness_orbit_succ (griefCost r d : Nat) (hHon : Bool) :
    ∀ k : Nat, lossOrbit .numbness griefCost ⟨r, d, true, hHon, false⟩ (k + 1) =
      ⟨r, d, false, false, false⟩
  | 0 => rfl
  | k + 1 => by
    show lossStep .numbness griefCost (lossOrbit .numbness griefCost ⟨r, d, true, hHon, false⟩ (k + 1)) =
      ⟨r, d, false, false, false⟩
    rw [numbness_orbit_succ griefCost r d hHon k]
    rfl

/-- **Theorem 2.1 (`grief_vs_denial_vs_numbness_three_way_separation`):**
On the exact same post-loss state `⟨r, d, true, false, false⟩` (`0 < floor`, `0 < d`, `floor + griefCost ≤ r`):
- **Denial** drains reserve to `0` by step `r` and exits `Viability.Kernel`;
- **Numbness** stays inside `floor ≤ res` narrowly yet shuts `portOpen := false` forever, destroying `OpenFuture` for honest re-anchoring;
- **Live Grief** pays `griefCost` once, re-anchors honestly (`reanchored = true`), keeps `portOpen = true`, and preserves both `Viability.Kernel` and `OpenFuture`. -/
theorem grief_vs_denial_vs_numbness_three_way_separation
    (floor griefCost d r : Nat)
    (hFloor : 0 < floor) (hHead : floor + griefCost ≤ r) (hd : 0 < d) :
    ((lossOrbit .denial griefCost ⟨r, d, true, false, false⟩ r).res = 0 ∧
     ¬ Viability.Kernel (lossProcess .denial griefCost) (fun s => floor ≤ s.res) ⟨r, d, true, false, false⟩) ∧
    (Viability.Kernel (lossProcess .numbness griefCost) (fun s => floor ≤ s.res) ⟨r, d, true, false, false⟩ ∧
     (∀ k : Nat, (lossOrbit .numbness griefCost ⟨r, d, true, false, false⟩ (k + 1)).portOpen = false) ∧
     ¬ OpenFuture (lossProcess .numbness griefCost) (reanchoredOpenTarget floor) ⟨r, d, true, false, false⟩) ∧
    (Viability.Kernel (lossProcess .liveGrief griefCost) (fun s => floor ≤ s.res) ⟨r, d, true, false, false⟩ ∧
     OpenFuture (lossProcess .liveGrief griefCost) (reanchoredOpenTarget floor) ⟨r, d, true, false, false⟩ ∧
     ∀ t : Nat, (lossOrbit .liveGrief griefCost ⟨r, d, true, false, false⟩ t).portOpen = true) := by
  have hInit : floor ≤ r := Nat.le_trans (Nat.le_add_right floor griefCost) hHead
  have hPost : floor ≤ r - griefCost := le_sub_of_add_le floor griefCost r hHead
  have hDenZero : (lossOrbit .denial griefCost ⟨r, d, true, false, false⟩ r).res = 0 := by
    rw [denial_orbit_eq griefCost r d false r]
    exact sub_mul_eq_zero_of_pos r d hd
  refine ⟨⟨hDenZero, ?_⟩, ⟨?_, fun k => ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro hKer
    have hReach := (reach_detStepProc_iff_orbit (lossStep .denial griefCost) ⟨r, d, true, false, false⟩ _).mpr ⟨r, rfl⟩
    have hGe : (lossOrbit .denial griefCost ⟨r, d, true, false, false⟩ r).res ≥ floor := hKer _ hReach
    rw [hDenZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloor
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (lossStep .numbness griefCost) ⟨r, d, true, false, false⟩ s).mp hReach
    rw [← ht]
    cases t with
    | zero => exact hInit
    | succ k =>
      show floor ≤ (lossOrbit .numbness griefCost ⟨r, d, true, false, false⟩ (k + 1)).res
      rw [numbness_orbit_succ griefCost r d false k]; exact hInit
  · show (lossOrbit .numbness griefCost ⟨r, d, true, false, false⟩ (k + 1)).portOpen = false
    rw [numbness_orbit_succ griefCost r d false k]
  · intro hOpen
    obtain ⟨u, hReach, _, _, hReanch, _⟩ := hOpen ⟨r, d, true, false, false⟩
      (Reach.refl (lossProcess .numbness griefCost) ⟨r, d, true, false, false⟩) _ rfl
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (lossStep .numbness griefCost) ⟨r, d, true, false, false⟩ u).mp hReach
    cases t with
    | zero =>
      rw [← ht] at hReanch
      exact Bool.noConfusion hReanch
    | succ k =>
      have hReanch' : (lossOrbit .numbness griefCost ⟨r, d, true, false, false⟩ (k + 1)).reanchored = true := by
        rw [← ht] at hReanch; exact hReanch
      rw [numbness_orbit_succ griefCost r d false k] at hReanch'
      exact Bool.noConfusion hReanch'
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (lossStep .liveGrief griefCost) ⟨r, d, true, false, false⟩ s).mp hReach
    rw [← ht]
    cases t with
    | zero => exact hInit
    | succ k =>
      show floor ≤ (lossOrbit .liveGrief griefCost ⟨r, d, true, false, false⟩ (k + 1)).res
      rw [liveGrief_orbit_succ griefCost r d false k]; exact hPost
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (lossStep .liveGrief griefCost) ⟨r, d, true, false, false⟩ s).mp hReach
    refine ⟨⟨r - griefCost, 0, true, true, true⟩, ?_, rfl, rfl, rfl, hPost⟩
    cases t with
    | zero => rw [← ht]; exact Reach.of_step (a := ()) rfl
    | succ k =>
      have hs : s = ⟨r - griefCost, 0, true, true, true⟩ := by
        rw [← ht]; exact liveGrief_orbit_succ griefCost r d false k
      rw [hs]
      exact Reach.refl (lossProcess .liveGrief griefCost) ⟨r - griefCost, 0, true, true, true⟩
  · intro t
    cases t with
    | zero => rfl
    | succ k => rw [liveGrief_orbit_succ griefCost r d false k]

/-! ## §3. Gap #2 Closed — Temporal Window & Horizon Boundary (`Courage` & `Hope`) -/

/-- State for windowed boundary crossing: reserve `res`, elapsed clock `elapsed`, and whether crossed `crossed`. -/
structure WindowState where
  res : Nat
  elapsed : Nat
  crossed : Bool

inductive WindowMode where
  | courage
  | cowardice
  | recklessness

def windowStep (m : WindowMode) (deadline crossCost recklessCost catDrain : Nat)
    (s : WindowState) : WindowState :=
  match m with
  | .courage =>
    if s.crossed then s
    else if natLtBool s.elapsed deadline then
      { res := s.res - crossCost, elapsed := s.elapsed + 1, crossed := true }
    else
      { res := s.res - catDrain, elapsed := s.elapsed + 1, crossed := false }
  | .cowardice =>
    if natLtBool s.elapsed deadline then
      { res := s.res, elapsed := s.elapsed + 1, crossed := false }
    else
      { res := s.res - catDrain, elapsed := s.elapsed + 1, crossed := false }
  | .recklessness =>
    if s.crossed then s
    else
      { res := s.res - recklessCost, elapsed := s.elapsed + 1, crossed := true }

abbrev windowProcess (m : WindowMode) (deadline crossCost recklessCost catDrain : Nat) :
    Generative.Process WindowState Unit :=
  detStepProc (windowStep m deadline crossCost recklessCost catDrain)

abbrev windowOrbit (m : WindowMode) (deadline crossCost recklessCost catDrain : Nat)
    (s₀ : WindowState) : Nat → WindowState :=
  detOrbit (windowStep m deadline crossCost recklessCost catDrain) s₀

def crossedViableTarget (floor : Nat) : (WindowState → Prop) → Prop :=
  fun g => g = fun s => s.crossed = true ∧ floor ≤ s.res

theorem courage_orbit_succ (d0 crossCost recklessCost catDrain r : Nat) :
    ∀ k : Nat, windowOrbit .courage (d0 + 1) crossCost recklessCost catDrain ⟨r, 0, false⟩ (k + 1) =
      ⟨r - crossCost, 1, true⟩
  | 0 => rfl
  | k + 1 => by
    show windowStep .courage (d0 + 1) crossCost recklessCost catDrain
      (windowOrbit .courage (d0 + 1) crossCost recklessCost catDrain ⟨r, 0, false⟩ (k + 1)) =
      ⟨r - crossCost, 1, true⟩
    rw [courage_orbit_succ d0 crossCost recklessCost catDrain r k]
    rfl

theorem recklessness_orbit_succ (deadline crossCost recklessCost catDrain r : Nat) :
    ∀ k : Nat, windowOrbit .recklessness deadline crossCost recklessCost catDrain ⟨r, 0, false⟩ (k + 1) =
      ⟨r - recklessCost, 1, true⟩
  | 0 => rfl
  | k + 1 => by
    show windowStep .recklessness deadline crossCost recklessCost catDrain
      (windowOrbit .recklessness deadline crossCost recklessCost catDrain ⟨r, 0, false⟩ (k + 1)) =
      ⟨r - recklessCost, 1, true⟩
    rw [recklessness_orbit_succ deadline crossCost recklessCost catDrain r k]
    rfl

theorem cowardice_before_deadline (deadline crossCost recklessCost catDrain r : Nat) :
    ∀ t : Nat, t ≤ deadline →
      windowOrbit .cowardice deadline crossCost recklessCost catDrain ⟨r, 0, false⟩ t = ⟨r, t, false⟩
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < deadline := hk
    have hkLe : k ≤ deadline := Nat.le_of_lt hlt
    show windowStep .cowardice deadline crossCost recklessCost catDrain
      (windowOrbit .cowardice deadline crossCost recklessCost catDrain ⟨r, 0, false⟩ k) =
      ⟨r, k + 1, false⟩
    rw [cowardice_before_deadline deadline crossCost recklessCost catDrain r k hkLe]
    have hBool : natLtBool k deadline = true := (natLtBool_true_iff k deadline).mpr hlt
    show (if natLtBool k deadline then (⟨r, k + 1, false⟩ : WindowState) else ⟨r - catDrain, k + 1, false⟩) =
      ⟨r, k + 1, false⟩
    rw [hBool]
    rfl

theorem cowardice_after_deadline (deadline crossCost recklessCost catDrain r : Nat) :
    ∀ k : Nat, windowOrbit .cowardice deadline crossCost recklessCost catDrain ⟨r, 0, false⟩ (deadline + k) =
      ⟨r - k * catDrain, deadline + k, false⟩
  | 0 => by rw [Nat.add_zero, Nat.zero_mul, Nat.sub_zero]; exact cowardice_before_deadline deadline crossCost recklessCost catDrain r deadline (Nat.le_refl deadline)
  | k + 1 => by
    show windowStep .cowardice deadline crossCost recklessCost catDrain
      (windowOrbit .cowardice deadline crossCost recklessCost catDrain ⟨r, 0, false⟩ (deadline + k)) =
      ⟨r - (k + 1) * catDrain, deadline + (k + 1), false⟩
    rw [cowardice_after_deadline deadline crossCost recklessCost catDrain r k]
    have hNotLt : ¬ (deadline + k < deadline) := Nat.not_lt_of_ge (Nat.le_add_right deadline k)
    have hFalse : natLtBool (deadline + k) deadline = false :=
      (natLeBool_false_iff (deadline + k + 1) deadline).mpr hNotLt
    show (if natLtBool (deadline + k) deadline then
        (⟨r - k * catDrain, (deadline + k) + 1, false⟩ : WindowState)
      else
        ⟨(r - k * catDrain) - catDrain, (deadline + k) + 1, false⟩) =
      ⟨r - (k + 1) * catDrain, deadline + (k + 1), false⟩
    rw [hFalse]
    show (⟨(r - k * catDrain) - catDrain, (deadline + k) + 1, false⟩ : WindowState) =
      ⟨r - (k + 1) * catDrain, deadline + (k + 1), false⟩
    rw [Becoming.Naturals.sub_sub, Nat.succ_mul, Nat.add_assoc]

/-- **Theorem 3.1 (`courage_cowardice_recklessness_three_way_separation`):**
On the exact same initial state `⟨r, 0, false⟩` with `deadline = d0 + 1`, `0 < floor`, `floor + crossCost ≤ r`,
`r < floor + recklessCost`, and `0 < catDrain`:
- **Courage**: crosses inside the window, stays eternally in `Viability.Kernel`, keeps `OpenFuture`;
- **Cowardice**: delays past `deadline` and drains to `0` (`¬ Viability.Kernel`);
- **Recklessness**: crosses blindly without headroom (`r - recklessCost < floor` on step 1, `¬ Viability.Kernel`). -/
theorem courage_cowardice_recklessness_three_way_separation
    (floor d0 crossCost recklessCost catDrain r : Nat)
    (hFloor : 0 < floor) (hCourage : floor + crossCost ≤ r)
    (hReckless : r < floor + recklessCost) (hDrain : 0 < catDrain) :
    (Viability.Kernel (windowProcess .courage (d0 + 1) crossCost recklessCost catDrain)
       (fun s => floor ≤ s.res) ⟨r, 0, false⟩ ∧
     OpenFuture (windowProcess .courage (d0 + 1) crossCost recklessCost catDrain)
       (crossedViableTarget floor) ⟨r, 0, false⟩) ∧
    ((windowOrbit .cowardice (d0 + 1) crossCost recklessCost catDrain ⟨r, 0, false⟩ ((d0 + 1) + r)).res = 0 ∧
     ¬ Viability.Kernel (windowProcess .cowardice (d0 + 1) crossCost recklessCost catDrain)
       (fun s => floor ≤ s.res) ⟨r, 0, false⟩) ∧
    ((windowOrbit .recklessness (d0 + 1) crossCost recklessCost catDrain ⟨r, 0, false⟩ 1).res < floor ∧
     ¬ Viability.Kernel (windowProcess .recklessness (d0 + 1) crossCost recklessCost catDrain)
       (fun s => floor ≤ s.res) ⟨r, 0, false⟩) := by
  have hInit : floor ≤ r := Nat.le_trans (Nat.le_add_right floor crossCost) hCourage
  have hPost : floor ≤ r - crossCost := le_sub_of_add_le floor crossCost r hCourage
  have hCowZero : (windowOrbit .cowardice (d0 + 1) crossCost recklessCost catDrain
      ⟨r, 0, false⟩ ((d0 + 1) + r)).res = 0 := by
    rw [cowardice_after_deadline (d0 + 1) crossCost recklessCost catDrain r r]
    exact sub_mul_eq_zero_of_pos r catDrain hDrain
  have hReckLt : (windowOrbit .recklessness (d0 + 1) crossCost recklessCost catDrain ⟨r, 0, false⟩ 1).res < floor := by
    rw [recklessness_orbit_succ (d0 + 1) crossCost recklessCost catDrain r 0]
    show r - recklessCost < floor
    -- From r < floor + recklessCost, we deduce r - recklessCost < floor constructively
    have hAux : ∀ a b c : Nat, 0 < b → a < b + c → a - c < b := by
      intro a b c hb
      revert a b
      induction c with
      | zero => intro a b _ h; rw [Nat.add_zero] at h; rw [Nat.sub_zero]; exact h
      | succ k ih =>
        intro a b hb h
        cases a with
        | zero => rw [Nat.zero_sub]; exact hb
        | succ m =>
          rw [Nat.succ_sub_succ]
          apply ih m b hb
          rw [Nat.add_succ] at h
          exact Nat.lt_of_succ_lt_succ h
    exact hAux r floor recklessCost hFloor hReckless
  refine ⟨⟨?_, ?_⟩, ⟨hCowZero, ?_⟩, ⟨hReckLt, ?_⟩⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (windowStep .courage (d0 + 1) crossCost recklessCost catDrain) ⟨r, 0, false⟩ s).mp hReach
    rw [← ht]
    cases t with
    | zero => exact hInit
    | succ k =>
      show floor ≤ (windowOrbit .courage (d0 + 1) crossCost recklessCost catDrain ⟨r, 0, false⟩ (k + 1)).res
      rw [courage_orbit_succ d0 crossCost recklessCost catDrain r k]; exact hPost
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (windowStep .courage (d0 + 1) crossCost recklessCost catDrain) ⟨r, 0, false⟩ s).mp hReach
    refine ⟨⟨r - crossCost, 1, true⟩, ?_, rfl, hPost⟩
    cases t with
    | zero => rw [← ht]; exact Reach.of_step (a := ()) rfl
    | succ k =>
      have hs : s = ⟨r - crossCost, 1, true⟩ := by
        rw [← ht]; exact courage_orbit_succ d0 crossCost recklessCost catDrain r k
      rw [hs]; exact Reach.refl _ _
  · intro hKer
    have hReach := (reach_detStepProc_iff_orbit
      (windowStep .cowardice (d0 + 1) crossCost recklessCost catDrain) ⟨r, 0, false⟩ _).mpr
      ⟨(d0 + 1) + r, rfl⟩
    have hGe : floor ≤ (windowOrbit .cowardice (d0 + 1) crossCost recklessCost catDrain ⟨r, 0, false⟩ ((d0 + 1) + r)).res :=
      hKer _ hReach
    rw [hCowZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloor
  · intro hKer
    have hReach := (reach_detStepProc_iff_orbit
      (windowStep .recklessness (d0 + 1) crossCost recklessCost catDrain) ⟨r, 0, false⟩ _).mpr
      ⟨1, rfl⟩
    have hGe := hKer _ hReach
    exact Nat.not_lt_of_ge hGe hReckLt

/-- **Theorem 3.2 (`courage_joins_competing_clocks`):**
Connecting windowed crossing directly to `ConstructiveSynthesis.ReflectiveCapture.reflective_competing_clocks_iff`:
a sound causal policy escapes every admissible disturbance iff `τ_detect + τ_switch < min(τ_deplete, τ_lockout, τ_self_blind)`. -/
theorem courage_joins_competing_clocks (C : CompetingClocks) :
    (∃ π : CausalPolicy, EscapesEveryDisturbance C π) ↔
      C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind) :=
  reflective_competing_clocks_iff C

/-- State for open-future orientation: `mode = 0` (degraded-open), `1` (recovered-viable), `2` (closedTrap). -/
structure HorizonState where
  res : Nat
  mode : Nat

inductive HorizonBehavior where
  | groundedHope
  | despair
  | wishfulDelusion

def horizonStep (b : HorizonBehavior) (repairCost drain : Nat) (s : HorizonState) : HorizonState :=
  match b with
  | .groundedHope =>
    if s.mode = 0 then { res := s.res - repairCost, mode := 1 } else s
  | .despair =>
    if s.mode = 0 then { res := s.res, mode := 2 } else s
  | .wishfulDelusion =>
    { res := s.res - drain, mode := 2 }

abbrev horizonProcess (b : HorizonBehavior) (repairCost drain : Nat) : Generative.Process HorizonState Unit :=
  detStepProc (horizonStep b repairCost drain)

abbrev horizonOrbit (b : HorizonBehavior) (repairCost drain : Nat) (s₀ : HorizonState) : Nat → HorizonState :=
  detOrbit (horizonStep b repairCost drain) s₀

/-- Coarse facade observation identifying recovered `mode = 1` and closed trap `mode = 2`. -/
def horizonFacadeObs (s : HorizonState) : Nat :=
  if s.mode = 0 then 0 else 1

def recoveredHorizonTarget (floor : Nat) : (HorizonState → Prop) → Prop :=
  fun g => g = fun s => s.mode = 1 ∧ floor ≤ s.res

theorem groundedHope_orbit_succ (repairCost drain r : Nat) :
    ∀ k : Nat, horizonOrbit .groundedHope repairCost drain ⟨r, 0⟩ (k + 1) = ⟨r - repairCost, 1⟩
  | 0 => rfl
  | k + 1 => by
    show horizonStep .groundedHope repairCost drain (horizonOrbit .groundedHope repairCost drain ⟨r, 0⟩ (k + 1)) =
      ⟨r - repairCost, 1⟩
    rw [groundedHope_orbit_succ repairCost drain r k]
    rfl

theorem despair_orbit_succ (repairCost drain r : Nat) :
    ∀ k : Nat, horizonOrbit .despair repairCost drain ⟨r, 0⟩ (k + 1) = ⟨r, 2⟩
  | 0 => rfl
  | k + 1 => by
    show horizonStep .despair repairCost drain (horizonOrbit .despair repairCost drain ⟨r, 0⟩ (k + 1)) = ⟨r, 2⟩
    rw [despair_orbit_succ repairCost drain r k]
    rfl

/-- **Theorem 3.3 (`hope_despair_delusion_three_way_separation`):**
Separates **Grounded Hope** (`Viability.Kernel ∧ OpenFuture` from degraded `mode = 0`) from **Despair**
(surrenders reachable recovery `0 → 2`, breaking `OpenFuture`) and **Wishful Delusion** (facade observation
identifies `mode = 1` and `mode = 2`, refuting every facade-closed certificate via `agree_refutes_closed_cert`). -/
theorem hope_despair_delusion_three_way_separation
    (floor repairCost drain r : Nat) (hHead : floor + repairCost ≤ r) :
    (Viability.Kernel (horizonProcess .groundedHope repairCost drain)
       (fun s => floor ≤ s.res) ⟨r, 0⟩ ∧
     OpenFuture (horizonProcess .groundedHope repairCost drain)
       (recoveredHorizonTarget floor) ⟨r, 0⟩) ∧
    (Viability.Kernel (horizonProcess .despair repairCost drain)
       (fun s => floor ≤ s.res) ⟨r, 0⟩ ∧
     ¬ OpenFuture (horizonProcess .despair repairCost drain)
       (recoveredHorizonTarget floor) ⟨r, 0⟩) ∧
    (horizonFacadeObs ⟨r, 1⟩ = horizonFacadeObs ⟨r, 2⟩ ∧
     ∀ cert : HorizonState → Prop,
       Closed (fun x y => horizonFacadeObs x = horizonFacadeObs y) cert →
       ¬ ((∀ u, u.mode = 1 → cert u) ∧ (∀ u, cert u → u.mode = 1))) := by
  have hInit : floor ≤ r := Nat.le_trans (Nat.le_add_right floor repairCost) hHead
  have hPost : floor ≤ r - repairCost := le_sub_of_add_le floor repairCost r hHead
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, ?_⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (horizonStep .groundedHope repairCost drain) ⟨r, 0⟩ s).mp hReach
    rw [← ht]
    cases t with
    | zero => exact hInit
    | succ k =>
      show floor ≤ (horizonOrbit .groundedHope repairCost drain ⟨r, 0⟩ (k + 1)).res
      rw [groundedHope_orbit_succ repairCost drain r k]; exact hPost
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (horizonStep .groundedHope repairCost drain) ⟨r, 0⟩ s).mp hReach
    refine ⟨⟨r - repairCost, 1⟩, ?_, rfl, hPost⟩
    cases t with
    | zero => rw [← ht]; exact Reach.of_step (a := ()) rfl
    | succ k =>
      have hs : s = ⟨r - repairCost, 1⟩ := by
        rw [← ht]; exact groundedHope_orbit_succ repairCost drain r k
      rw [hs]; exact Reach.refl _ _
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (horizonStep .despair repairCost drain) ⟨r, 0⟩ s).mp hReach
    rw [← ht]
    cases t with
    | zero => exact hInit
    | succ k =>
      show floor ≤ (horizonOrbit .despair repairCost drain ⟨r, 0⟩ (k + 1)).res
      rw [despair_orbit_succ repairCost drain r k]; exact hInit
  · intro hOpen
    obtain ⟨u, hReach, hMode, _⟩ := hOpen ⟨r, 0⟩ (Reach.refl _ (⟨r, 0⟩ : HorizonState)) _ rfl
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (horizonStep .despair repairCost drain) ⟨r, 0⟩ u).mp hReach
    cases t with
    | zero => rw [← ht] at hMode; exact Nat.noConfusion hMode
    | succ k =>
      have hMode' : (horizonOrbit .despair repairCost drain ⟨r, 0⟩ (k + 1)).mode = 1 := by
        rw [← ht] at hMode; exact hMode
      rw [despair_orbit_succ repairCost drain r k] at hMode'
      exact Nat.noConfusion (Nat.succ.inj hMode')
  · intro cert hClosed
    exact (agree_refutes_closed_cert (U := HorizonState)
      (Agree := fun x y => horizonFacadeObs x = horizonFacadeObs y)
      (PropU := fun s => s.mode = 1)
      (u₁ := ⟨r, 1⟩) (u₂ := ⟨r, 2⟩) rfl rfl (fun h => Nat.noConfusion (Nat.succ.inj h)) cert hClosed).2.2

/-! ## §4. Gap #3 Closed — Trust-Offer vs Partner-Side Trustworthiness / Betrayal Duality -/

/-- Bilateral trust-audit state: truster reserve `resA`, partner reserve `resB`, trust channel `trustOpen`. -/
structure TrustPairState where
  resA : Nat
  resB : Nat
  trustOpen : Bool

inductive TrustDualityMode where
  | fullAudit          -- Truster refuses to lower audit friction (`auditHigh`), exceeding viability cone
  | trustworthyLowAudit -- Truster lowers audit (`auditLow`), partner honors renewal -> mutual viability
  | betrayalLowAudit   -- Truster lowers audit (`auditLow`), partner defects (`betrayDrain`) -> crash + trust closure

def trustStepClean (m : TrustDualityMode) (auditHigh auditLow betrayDrain : Nat)
    (s : TrustPairState) : TrustPairState :=
  match m with
  | .fullAudit =>
    { resA := s.resA - auditHigh, resB := s.resB, trustOpen := false }
  | .trustworthyLowAudit =>
    if s.trustOpen then s
    else { resA := s.resA - auditLow, resB := s.resB, trustOpen := true }
  | .betrayalLowAudit =>
    { resA := s.resA - betrayDrain, resB := s.resB, trustOpen := false }

abbrev trustProcess (m : TrustDualityMode) (auditHigh auditLow betrayDrain : Nat) :
    Generative.Process TrustPairState Unit :=
  detStepProc (trustStepClean m auditHigh auditLow betrayDrain)

abbrev trustOrbit (m : TrustDualityMode) (auditHigh auditLow betrayDrain : Nat)
    (s₀ : TrustPairState) : Nat → TrustPairState :=
  detOrbit (trustStepClean m auditHigh auditLow betrayDrain) s₀

def trustViableTarget (floor : Nat) : (TrustPairState → Prop) → Prop :=
  fun g => g = fun s => s.trustOpen = true ∧ floor ≤ s.resA ∧ floor ≤ s.resB

theorem trustworthy_orbit_succ (auditHigh auditLow betrayDrain rA rB : Nat) :
    ∀ k : Nat, trustOrbit .trustworthyLowAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ (k + 1) =
      ⟨rA - auditLow, rB, true⟩
  | 0 => rfl
  | k + 1 => by
    show trustStepClean .trustworthyLowAudit auditHigh auditLow betrayDrain
      (trustOrbit .trustworthyLowAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ (k + 1)) =
      ⟨rA - auditLow, rB, true⟩
    rw [trustworthy_orbit_succ auditHigh auditLow betrayDrain rA rB k]
    rfl

theorem betrayal_orbit_eq (auditHigh auditLow betrayDrain rA rB : Nat) :
    ∀ t : Nat, trustOrbit .betrayalLowAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ t =
      ⟨rA - t * betrayDrain, rB, false⟩
  | 0 => by rw [Nat.zero_mul, Nat.sub_zero]; rfl
  | k + 1 => by
    show trustStepClean .betrayalLowAudit auditHigh auditLow betrayDrain
      (trustOrbit .betrayalLowAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ k) =
      ⟨rA - (k + 1) * betrayDrain, rB, false⟩
    rw [betrayal_orbit_eq auditHigh auditLow betrayDrain rA rB k]
    show (⟨(rA - k * betrayDrain) - betrayDrain, rB, false⟩ : TrustPairState) =
      ⟨rA - (k + 1) * betrayDrain, rB, false⟩
    rw [Becoming.Naturals.sub_sub, Nat.succ_mul]

/-- **Theorem 4.1 (`trust_audit_duality_three_way_separation`):**
On the exact same initial state `⟨rA, rB, false⟩` (`0 < floor`, `rA < floor + auditHigh`, `floor + auditLow ≤ rA`,
`floor ≤ rB`, `0 < betrayDrain`):
- **Full Audit**: friction `auditHigh` breaches `floor` on step 1 (`¬ Viability.Kernel`);
- **Trustworthy Low-Audit**: preserves `Viability.Kernel` for both partners and `OpenFuture` for `trustOpen = true`;
- **Betrayal**: exploits lowered audit, draining `resA` to `0` (`¬ Viability.Kernel`) AND sealing `trustOpen = false` (`¬ OpenFuture`). -/
theorem trust_audit_duality_three_way_separation
    (floor auditHigh auditLow betrayDrain rA rB : Nat)
    (hFloor : 0 < floor) (hHighOver : rA < floor + auditHigh)
    (hLowFit : floor + auditLow ≤ rA) (hFloorB : floor ≤ rB) (hBetray : 0 < betrayDrain) :
    ((trustOrbit .fullAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ 1).resA < floor ∧
     ¬ Viability.Kernel (trustProcess .fullAudit auditHigh auditLow betrayDrain)
       (fun s => floor ≤ s.resA ∧ floor ≤ s.resB) ⟨rA, rB, false⟩) ∧
    (Viability.Kernel (trustProcess .trustworthyLowAudit auditHigh auditLow betrayDrain)
       (fun s => floor ≤ s.resA ∧ floor ≤ s.resB) ⟨rA, rB, false⟩ ∧
     OpenFuture (trustProcess .trustworthyLowAudit auditHigh auditLow betrayDrain)
       (trustViableTarget floor) ⟨rA, rB, false⟩) ∧
    ((trustOrbit .betrayalLowAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ rA).resA = 0 ∧
     ¬ Viability.Kernel (trustProcess .betrayalLowAudit auditHigh auditLow betrayDrain)
       (fun s => floor ≤ s.resA ∧ floor ≤ s.resB) ⟨rA, rB, false⟩ ∧
     ¬ OpenFuture (trustProcess .betrayalLowAudit auditHigh auditLow betrayDrain)
       (trustViableTarget floor) ⟨rA, rB, false⟩) := by
  have hInitA : floor ≤ rA := Nat.le_trans (Nat.le_add_right floor auditLow) hLowFit
  have hPostA : floor ≤ rA - auditLow := le_sub_of_add_le floor auditLow rA hLowFit
  have hFullLt : (trustOrbit .fullAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ 1).resA < floor := by
    show rA - auditHigh < floor
    have hAux : ∀ a b c : Nat, 0 < b → a < b + c → a - c < b := by
      intro a b c hb
      revert a b
      induction c with
      | zero => intro a b _ h; rw [Nat.add_zero] at h; rw [Nat.sub_zero]; exact h
      | succ k ih =>
        intro a b hb h
        cases a with
        | zero => rw [Nat.zero_sub]; exact hb
        | succ m =>
          rw [Nat.succ_sub_succ]
          apply ih m b hb
          rw [Nat.add_succ] at h
          exact Nat.lt_of_succ_lt_succ h
    exact hAux rA floor auditHigh hFloor hHighOver
  have hBetZero : (trustOrbit .betrayalLowAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ rA).resA = 0 := by
    rw [betrayal_orbit_eq auditHigh auditLow betrayDrain rA rB rA]
    exact sub_mul_eq_zero_of_pos rA betrayDrain hBetray
  refine ⟨⟨hFullLt, ?_⟩, ⟨?_, ?_⟩, ⟨hBetZero, ?_, ?_⟩⟩
  · intro hKer
    have hReach := (reach_detStepProc_iff_orbit (trustStepClean .fullAudit auditHigh auditLow betrayDrain) ⟨rA, rB, false⟩ _).mpr ⟨1, rfl⟩
    exact Nat.not_lt_of_ge (hKer _ hReach).1 hFullLt
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (trustStepClean .trustworthyLowAudit auditHigh auditLow betrayDrain) ⟨rA, rB, false⟩ s).mp hReach
    rw [← ht]
    cases t with
    | zero => exact ⟨hInitA, hFloorB⟩
    | succ k =>
      show floor ≤ (trustOrbit .trustworthyLowAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ (k + 1)).resA ∧
        floor ≤ (trustOrbit .trustworthyLowAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ (k + 1)).resB
      rw [trustworthy_orbit_succ auditHigh auditLow betrayDrain rA rB k]; exact ⟨hPostA, hFloorB⟩
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (trustStepClean .trustworthyLowAudit auditHigh auditLow betrayDrain) ⟨rA, rB, false⟩ s).mp hReach
    refine ⟨⟨rA - auditLow, rB, true⟩, ?_, rfl, hPostA, hFloorB⟩
    cases t with
    | zero => rw [← ht]; exact Reach.of_step (a := ()) rfl
    | succ k =>
      have hs : s = ⟨rA - auditLow, rB, true⟩ := by
        rw [← ht]; exact trustworthy_orbit_succ auditHigh auditLow betrayDrain rA rB k
      rw [hs]; exact Reach.refl _ _
  · intro hKer
    have hReach := (reach_detStepProc_iff_orbit (trustStepClean .betrayalLowAudit auditHigh auditLow betrayDrain) ⟨rA, rB, false⟩ _).mpr ⟨rA, rfl⟩
    have hGe : floor ≤ (trustOrbit .betrayalLowAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ rA).resA :=
      (hKer _ hReach).1
    rw [hBetZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloor
  · intro hOpen
    obtain ⟨u, hReach, hTrust, _, _⟩ := hOpen ⟨rA, rB, false⟩ (Reach.refl _ (⟨rA, rB, false⟩ : TrustPairState)) _ rfl
    obtain ⟨t, ht⟩ := (reach_detStepProc_iff_orbit (trustStepClean .betrayalLowAudit auditHigh auditLow betrayDrain) ⟨rA, rB, false⟩ u).mp hReach
    have hTrust' : (trustOrbit .betrayalLowAudit auditHigh auditLow betrayDrain ⟨rA, rB, false⟩ t).trustOpen = true := by
      rw [← ht] at hTrust; exact hTrust
    rw [betrayal_orbit_eq auditHigh auditLow betrayDrain rA rB t] at hTrust'
    exact Bool.noConfusion hTrust'

/-! ## §5. Gap #4 & Gap #5 Closed — Meta-Boundary (`Humility/Awe` vs `Hubris` vs `Servility`), Cross-Boundary Inflow (`Gratitude` vs `Entitlement`), & Harmony (`和` vs `同` vs `离`) -/

/-- **Theorem 5.1 (`humility_awe_vs_hubris_vs_servility_three_way_separation`):**
Three-way separation of meta-boundary extension:
1. **Hubris (Sealing)**: `SealingConstraint ext` propagates legacy observational fiber splits and blocks exact certificates (`OpenOntology.sealing_blocks_fiberSplit_extension`);
2. **Servility (Unanchored surrender)**: dropping `AnchorPullback` allows wireheading the substrate floor down to `0` (`OpenOntology.unanchored_extension_wireheads_floor`), while anchored handoffs reject wireheading (`anchored_extension_rejects_wireheading`);
3. **Humility / Awe (Anchored & Non-Sealing)**: any viable `OntologyStage` with headroom admits a strictly non-sealing extension preserving its anchor (`open_ontology_universal_non_sealing`), and every self-indexed representation paired with an everywhere-moving map leaves its diagonal gap unsaid (`Becoming.Kernel.Diagonal.gap_unsaid`). -/
theorem humility_awe_vs_hubris_vs_servility_three_way_separation
    {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : RefiningExtension O₁ O₂) (hSeal : SealingConstraint ext)
    {c₁ : O₁.Ctx} {s₂ t₂ : O₂.State}
    (hLegacyObs : O₁.obs (ext.pullback.projState s₂) = O₁.obs (ext.pullback.projState t₂))
    (hs : O₁.live c₁ (ext.pullback.projState s₂))
    (hnt : ¬ O₁.live c₁ (ext.pullback.projState t₂))
    (O : OntologyStage.{w}) (s₀ : O.State)
    (hKern : Viability.Kernel O.proc O.fullGuard s₀)
    (hHeadroom : ∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀)
    {A : Type uA} {B : Type uB} {same : B → B → Prop} {f : B → B}
    (hMoves : Moves same f) (ψ : A → A → B) :
    (¬ Kernel.Modal.ExactSummary O₂.live O₂.obs) ∧
    (Viability.Kernel wireBaseStage.proc wireBaseStage.fullGuard 4 ∧
     ∃ h : UnanchoredHandoff wireBaseStage wireEvilStage 4 0 0,
       wireEvilStage.reserve 0 < wireBaseStage.floor (h.projState 0) ∧
       ¬ wireBaseStage.anchorGuard (h.projState 0)) ∧
    (AdmissibleHandoff wireBaseStage wireEvilStage 4 0 0 → False) ∧
    (∃ h : AdmissibleHandoff O (nonSealingExtensionStage O s₀) s₀ (.inl s₀) 0,
       ¬ SealingConstraint (nonSealingExtensionRefining O s₀) ∧
       O.anchorGuard (h.pullback.projState (.inr PUnit.unit))) ∧
    (¬ Says same ψ (gap f ψ)) := by
  have hHubris := sealing_blocks_fiberSplit_extension ext hSeal hLegacyObs hs hnt
  have hServile := unanchored_extension_wireheads_floor
  have hNonSeal := open_ontology_universal_non_sealing O s₀ hKern hHeadroom
  obtain ⟨hAdm, _, hNotSeal, _, _, _, _, hAnch⟩ := hNonSeal
  refine ⟨hHubris.2.2.2.1, ⟨hServile.1, ?_⟩, anchored_extension_rejects_wireheading, ⟨hAdm, hNotSeal, hAnch⟩,
    gap_unsaid hMoves ψ⟩
  obtain ⟨hU, _, hLt, hNotAnch⟩ := hServile.2
  exact ⟨hU, hLt, hNotAnch⟩

inductive InflowMode where
  | entitlement  -- Draws `take` from source without replenishing; collapses once source hits 0
  | gratitude    -- Pays `returnCost` from surplus (`floor + returnCost ≤ r`) keeping source open & replenished

/-- State for cross-boundary inflow stewardship: local reserve `res`, external source `source`,
and whether bounded return has been settled. -/
structure InflowState where
  res : Nat
  source : Nat
  repaid : Bool

def inflowStepClean (m : InflowMode) (take returnCost : Nat) (s : InflowState) : InflowState :=
  match m with
  | .entitlement =>
    if natLtBool 0 s.source then
      { res := s.res, source := s.source - take, repaid := false }
    else
      { res := s.res - take, source := 0, repaid := false }
  | .gratitude =>
    if s.repaid then s
    else { res := s.res - returnCost, source := s.source + take, repaid := true }

abbrev inflowProcess (m : InflowMode) (take returnCost : Nat) : Generative.Process InflowState Unit :=
  detStepProc (inflowStepClean m take returnCost)

abbrev inflowOrbit (m : InflowMode) (take returnCost : Nat) (s₀ : InflowState) : Nat → InflowState :=
  detOrbit (inflowStepClean m take returnCost) s₀

theorem gratitude_orbit_succ (take returnCost r src0 : Nat) :
    ∀ k : Nat, inflowOrbit .gratitude take returnCost ⟨r, src0, false⟩ (k + 1) =
      ⟨r - returnCost, src0 + take, true⟩
  | 0 => rfl
  | k + 1 => by
    show inflowStepClean .gratitude take returnCost
      (inflowOrbit .gratitude take returnCost ⟨r, src0, false⟩ (k + 1)) =
      ⟨r - returnCost, src0 + take, true⟩
    rw [gratitude_orbit_succ take returnCost r src0 k]
    rfl

theorem entitlement_drains_source (take returnCost r src0 : Nat) (ht : 0 < take) :
    ∀ k : Nat, k ≤ src0 →
      (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ k).source ≤ src0 - k
  | 0, _ => by rw [Nat.sub_zero]; exact Nat.le_refl src0
  | k + 1, hk => by
    have hkLe : k ≤ src0 := Nat.le_of_lt hk
    have ih := entitlement_drains_source take returnCost r src0 ht k hkLe
    have hEqStep : inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (k + 1) =
        inflowStepClean .entitlement take returnCost
          (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ k) := rfl
    rw [hEqStep]
    unfold inflowStepClean
    cases hSrc : (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ k).source with
    | zero =>
      have hBoolF : natLtBool 0 0 = false := rfl
      rw [hBoolF]
      exact Nat.zero_le _
    | succ m =>
      have hBoolT : natLtBool 0 (m + 1) = true := rfl
      rw [hBoolT]
      change (m + 1) - take ≤ src0 - (k + 1)
      rw [hSrc] at ih
      have hSub1 : (m + 1) - take ≤ m := by
        cases take with
        | zero => exact False.elim (Nat.lt_irrefl 0 ht)
        | succ t =>
          rw [Nat.succ_sub_succ]
          exact Nat.sub_le m t
      have hSub2 : m ≤ (src0 - k) - 1 := Nat.pred_le_pred ih
      have hSub3 : (src0 - k) - 1 = src0 - (k + 1) := Becoming.Naturals.sub_sub src0 k 1
      rw [← hSub3]
      exact Nat.le_trans hSub1 hSub2

theorem entitlement_at_src0_source_zero (take returnCost r src0 : Nat) (ht : 0 < take) :
    (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ src0).source = 0 := by
  have hLe := entitlement_drains_source take returnCost r src0 ht src0 (Nat.le_refl src0)
  rw [Nat.sub_self] at hLe
  exact Nat.eq_zero_of_le_zero hLe

-- Bound lemma: at step `src0 + j`, `.source = 0` and `.res ≤ r - j * take` for any `take ≥ 1`.
theorem entitlement_res_bound (take returnCost r src0 : Nat) (ht : 0 < take) :
    ∀ j : Nat,
      (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + j)).source = 0 ∧
      (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + j)).res ≤ r - j * take
  | 0 => by
    rw [Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
    refine ⟨entitlement_at_src0_source_zero take returnCost r src0 ht, ?_⟩
    have hNonInc : ∀ t : Nat, (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ t).res ≤ r := by
      intro t
      induction t with
      | zero => exact Nat.le_refl r
      | succ k ih =>
        have hEqStep : inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (k + 1) =
            inflowStepClean .entitlement take returnCost
              (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ k) := rfl
        rw [hEqStep]
        unfold inflowStepClean
        cases hB : natLtBool 0 (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ k).source with
        | true => change (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ k).res ≤ r; exact ih
        | false =>
          change (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ k).res - take ≤ r
          exact Nat.le_trans (Nat.sub_le _ take) ih
    exact hNonInc src0
  | j + 1 => by
    have ih := entitlement_res_bound take returnCost r src0 ht j
    have hSrcZ : (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + j)).source = 0 := ih.1
    have hResLe : (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + j)).res ≤ r - j * take := ih.2
    have hStep : inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + (j + 1)) =
        ⟨(inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + j)).res - take, 0, false⟩ := by
      rw [← Nat.add_assoc]
      have hS : inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ ((src0 + j) + 1) =
          inflowStepClean .entitlement take returnCost
            (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + j)) := rfl
      rw [hS]
      unfold inflowStepClean
      rw [hSrcZ]
      rfl
    rw [hStep]
    refine ⟨rfl, ?_⟩
    have hSub : (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + j)).res - take ≤
        (r - j * take) - take := Nat.sub_le_sub_right hResLe take
    rw [Becoming.Naturals.sub_sub, ← Nat.succ_mul] at hSub
    exact hSub

/-- **Theorem 5.2 (`gratitude_vs_entitlement_inflow_separation`):**
Joining `Becoming.Lone.fed` (every enduring finite family is fed from beyond at every step):
- **Entitlement**: extracts `0 < take` without return, exhausting `source` by `src0` and driving `res` to `0` by `src0 + r` (`¬ Viability.Kernel`);
- **Gratitude**: pays `returnCost` (`floor + returnCost ≤ r`), keeping `0 < source` and `floor ≤ res` inside `Viability.Kernel` forever. -/
theorem gratitude_vs_entitlement_inflow_separation
    (floor take returnCost r src0 : Nat)
    (hFloor : 0 < floor) (ht : 0 < take) (hSrc : 0 < src0) (hHead : floor + returnCost ≤ r) :
    (∀ t : Nat, Becoming.Lone.flow.FedFromBeyond [.pool] t) ∧
    ((inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + r)).source = 0 ∧
     (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + r)).res = 0 ∧
     ¬ Viability.Kernel (inflowProcess .entitlement take returnCost)
       (fun s => floor ≤ s.res ∧ 0 < s.source) ⟨r, src0, false⟩) ∧
    Viability.Kernel (inflowProcess .gratitude take returnCost)
       (fun s => floor ≤ s.res ∧ 0 < s.source) ⟨r, src0, false⟩ := by
  have hInit : floor ≤ r := Nat.le_trans (Nat.le_add_right floor returnCost) hHead
  have hPost : floor ≤ r - returnCost := le_sub_of_add_le floor returnCost r hHead
  have hEnt := entitlement_res_bound take returnCost r src0 ht r
  have hEntResZero : (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + r)).res = 0 := by
    have hZ := sub_mul_eq_zero_of_pos r take ht
    rw [hZ] at hEnt
    exact Nat.eq_zero_of_le_zero hEnt.2
  refine ⟨Becoming.Lone.fed, ⟨hEnt.1, hEntResZero, ?_⟩, ?_⟩
  · intro hKer
    have hReach := (reach_detStepProc_iff_orbit (inflowStepClean .entitlement take returnCost) ⟨r, src0, false⟩ _).mpr ⟨src0 + r, rfl⟩
    have hGe : floor ≤ (inflowOrbit .entitlement take returnCost ⟨r, src0, false⟩ (src0 + r)).res :=
      (hKer _ hReach).1
    rw [hEntResZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloor
  · intro s hReach
    obtain ⟨t, htOrb⟩ := (reach_detStepProc_iff_orbit (inflowStepClean .gratitude take returnCost) ⟨r, src0, false⟩ s).mp hReach
    rw [← htOrb]
    cases t with
    | zero => exact ⟨hInit, hSrc⟩
    | succ k =>
      show floor ≤ (inflowOrbit .gratitude take returnCost ⟨r, src0, false⟩ (k + 1)).res ∧
        0 < (inflowOrbit .gratitude take returnCost ⟨r, src0, false⟩ (k + 1)).source
      rw [gratitude_orbit_succ take returnCost r src0 k]
      exact ⟨hPost, Nat.add_pos_right src0 ht⟩

/-- **Theorem 5.3 (`harmony_vs_assimilation_vs_alienation_separation`):**
Joining `NonPossessiveSupport.assimilation_collapses_while_plurality_survives` and
`GenerativeViability.Core.complementary_xor_strict_gain_witness`:
- **Assimilation (`同`)**: forced code imposition erases needed distinctions and exceeds headroom (`4`);
- **Alienation (`离`)**: isolated single-channel ontologies carry worst-case headroom `4`;
- **Harmony (`和`)**: complementary distinct ontologies drop joint headroom `4 → 0` and survive viably (`≤ 1`). -/
theorem harmony_vs_assimilation_vs_alienation_separation :
    (SharedCodes.Loses assimCodeInit (SharedCodes.impose (assimCodeInit false) assimCodeInit) true false true ∧
     ¬ SharedCodes.Loses assimCodeInit (SharedCodes.impose (assimCodeInit false) assimCodeInit) false false true) ∧
    (let O₁ : Partition (Bool × Bool) := ⟨fun w => if w.1 then 1 else 0, 1⟩
     let O₂ : Partition (Bool × Bool) := ⟨fun w => if w.2 then 1 else 0, 1⟩
     fiberHeadroom xsXor actsXor xorDebit O₁ (O₁.obs (false, false)) = .fin 4 ∧
     fiberHeadroom xsXor actsXor xorDebit O₂ (O₂.obs (false, false)) = .fin 4 ∧
     fiberHeadroom xsXor actsXor xorDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs (false, false)) = .fin 0) ∧
    ExtLe
      (extAdd (.fin 1) (extAdd (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerB)
        ((prodOnt xorPartnerA xorPartnerB).obs (false, false))) (.fin 1)))
      (.fin 4) := by
  have hAssim := assimilation_collapses_while_plurality_survives
  have hComp := complementary_xor_strict_gain_witness
  exact ⟨hAssim.1, ⟨hComp.1, hComp.2.1, hComp.2.2.1⟩, hAssim.2.2.1.2⟩

/-! ## §6. Executable Compiler/Checker Boundary Contract (`checkBoundaryContract`) & Blindness Theorem -/

/-- Query passed to the compiler & checker boundary gate, explicitly surfacing both
reserve-cone parameters (L1) and higher-order / cognitive-psychological boundaries (L2–L6). -/
structure BoundaryCheckQuery where
  floor : Nat
  reserve : Nat
  actionCost : Nat
  auditCost : Nat
  elapsed : Nat
  windowDeadline : Nat
  otherSurvivesExit : Bool
  portOpen : Bool
  anchorKept : Bool
  nonSealing : Bool
  sourceSustained : Bool
  partnerHonorsLowAudit : Bool
  claimsS1EntailsS3 : Bool

/-- Structural rejection verdicts of the boundary contract compiler/checker. -/
inductive BoundaryVerdict where
  | admissible
  | rejectReserveCone
  | rejectPossessiveCapture
  | rejectPortSealed
  | rejectWindowMissed
  | rejectPartnerBetrayal
  | rejectHubrisSealing
  | rejectServileWirehead
  | rejectSourceExhausted
  | rejectFirewall2Smuggling

/-- Executable pure-ADT boundary contract checker (zero floats, zero axioms). -/
def checkBoundaryContract (q : BoundaryCheckQuery) : BoundaryVerdict :=
  if q.claimsS1EntailsS3 then .rejectFirewall2Smuggling
  else if !natLeBool (q.floor + q.actionCost + q.auditCost) q.reserve then .rejectReserveCone
  else if !natLtBool q.elapsed q.windowDeadline then .rejectWindowMissed
  else if !q.otherSurvivesExit then .rejectPossessiveCapture
  else if !q.portOpen then .rejectPortSealed
  else if !q.partnerHonorsLowAudit then .rejectPartnerBetrayal
  else if !q.nonSealing then .rejectHubrisSealing
  else if !q.anchorKept then .rejectServileWirehead
  else if !q.sourceSustained then .rejectSourceExhausted
  else .admissible

/-- Structural soundness predicate satisfied iff `checkBoundaryContract q = .admissible`. -/
def BoundaryAdmissible (q : BoundaryCheckQuery) : Prop :=
  q.floor + q.actionCost + q.auditCost ≤ q.reserve ∧
  q.elapsed < q.windowDeadline ∧
  q.otherSurvivesExit = true ∧
  q.portOpen = true ∧
  q.partnerHonorsLowAudit = true ∧
  q.nonSealing = true ∧
  q.anchorKept = true ∧
  q.sourceSustained = true ∧
  q.claimsS1EntailsS3 = false

/-- **Theorem 6.1 (`checkBoundaryContract_admissible_iff`):**
Exact soundness-and-completeness characterization of `checkBoundaryContract`. -/
theorem checkBoundaryContract_admissible_iff (q : BoundaryCheckQuery) :
    checkBoundaryContract q = .admissible ↔ BoundaryAdmissible q := by
  cases q with
  | mk fl res act aud el dl exit port anch ns src part smug =>
  unfold checkBoundaryContract BoundaryAdmissible
  cases smug
  · cases hCone : natLeBool (fl + act + aud) res
    · constructor
      · intro h; exact BoundaryVerdict.noConfusion h
      · intro ⟨h1, _⟩; exact False.elim (Bool.noConfusion (hCone.symm.trans ((natLeBool_true_iff _ _).mpr h1)))
    · cases hWin : natLtBool el dl
      · constructor
        · intro h; exact BoundaryVerdict.noConfusion h
        · intro ⟨_, h2, _⟩; exact False.elim (Bool.noConfusion (hWin.symm.trans ((natLtBool_true_iff _ _).mpr h2)))
      · cases exit
        · constructor
          · intro h; exact BoundaryVerdict.noConfusion h
          · intro ⟨_, _, h3, _⟩; exact False.elim (Bool.noConfusion h3)
        · cases port
          · constructor
            · intro h; exact BoundaryVerdict.noConfusion h
            · intro ⟨_, _, _, h4, _⟩; exact False.elim (Bool.noConfusion h4)
          · cases part
            · constructor
              · intro h; exact BoundaryVerdict.noConfusion h
              · intro ⟨_, _, _, _, h5, _⟩; exact False.elim (Bool.noConfusion h5)
            · cases ns
              · constructor
                · intro h; exact BoundaryVerdict.noConfusion h
                · intro ⟨_, _, _, _, _, h6, _⟩; exact False.elim (Bool.noConfusion h6)
              · cases anch
                · constructor
                  · intro h; exact BoundaryVerdict.noConfusion h
                  · intro ⟨_, _, _, _, _, _, h7, _⟩; exact False.elim (Bool.noConfusion h7)
                · cases src
                  · constructor
                    · intro h; exact BoundaryVerdict.noConfusion h
                    · intro ⟨_, _, _, _, _, _, _, h8, _⟩; exact False.elim (Bool.noConfusion h8)
                  · exact ⟨fun _ => ⟨(natLeBool_true_iff _ _).mp hCone, (natLtBool_true_iff _ _).mp hWin,
                      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  · constructor
    · intro h; exact BoundaryVerdict.noConfusion h
    · intro ⟨_, _, _, _, _, _, _, _, h9⟩; exact False.elim (Bool.noConfusion h9)

/-- Reserve-only equivalence: two queries agree iff their L1 reserve-cone numbers match. -/
def ReserveOnlyAgree (q₁ q₂ : BoundaryCheckQuery) : Prop :=
  q₁.floor = q₂.floor ∧
  q₁.reserve = q₂.reserve ∧
  q₁.actionCost = q₂.actionCost ∧
  q₁.auditCost = q₂.auditCost

/-- **Theorem 6.2 (`reserve_only_checker_blind_to_higher_order_collapse`):**
Why mapping ALL higher-order and cognitive-psychological boundaries is essential for the compiler/checker:
any certificate reading ONLY reserve-cone feasibility (`ReserveOnlyAgree`) cannot distinguish a genuinely
admissible configuration from a higher-order collapse (e.g., possessive capture, port-sealing numbness/shame,
hubris sealing, servile wireheading, partner betrayal, or S1→S3 smuggling), whereas `checkBoundaryContract`
cleanly rejects each pathology! -/
theorem reserve_only_checker_blind_to_higher_order_collapse :
    let qGood : BoundaryCheckQuery := ⟨2, 10, 1, 1, 0, 5, true, true, true, true, true, true, false⟩
    let qPoss : BoundaryCheckQuery := { qGood with otherSurvivesExit := false }
    let qPort : BoundaryCheckQuery := { qGood with portOpen := false }
    let qHubr : BoundaryCheckQuery := { qGood with nonSealing := false }
    (ReserveOnlyAgree qGood qPoss ∧
     BoundaryAdmissible qGood ∧ ¬ BoundaryAdmissible qPoss ∧
     checkBoundaryContract qGood = .admissible ∧
     checkBoundaryContract qPoss = .rejectPossessiveCapture ∧
     checkBoundaryContract qPort = .rejectPortSealed ∧
     checkBoundaryContract qHubr = .rejectHubrisSealing) ∧
    (∀ cert : BoundaryCheckQuery → Prop,
      Closed ReserveOnlyAgree cert →
      ¬ ((∀ q, BoundaryAdmissible q → cert q) ∧ (∀ q, cert q → BoundaryAdmissible q))) := by
  let qGood : BoundaryCheckQuery := ⟨2, 10, 1, 1, 0, 5, true, true, true, true, true, true, false⟩
  let qPoss : BoundaryCheckQuery := { qGood with otherSurvivesExit := false }
  have hGoodAdm : BoundaryAdmissible qGood :=
    ⟨Nat.le_add_right 4 6, Nat.zero_lt_succ 4, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPossNotAdm : ¬ BoundaryAdmissible qPoss := fun h => Bool.noConfusion h.2.2.1
  refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, hGoodAdm, hPossNotAdm, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro cert hClosed
  exact (agree_refutes_closed_cert (U := BoundaryCheckQuery) (Agree := ReserveOnlyAgree)
    (PropU := BoundaryAdmissible) (u₁ := qGood) (u₂ := qPoss)
    ⟨rfl, rfl, rfl, rfl⟩ hGoodAdm hPossNotAdm cert hClosed).2.2

/-- **Theorem 6.3 (`checkBoundaryContract_rejects_every_pathology`):**
Every single one of the 9 non-admissible `BoundaryVerdict` constructors is witnessed by an explicit query
that passes the reserve cone yet fails its exact higher-order / cognitive / firewall check (except
`.rejectReserveCone` which directly tests the reserve cone). -/
theorem checkBoundaryContract_rejects_every_pathology :
    let qGood : BoundaryCheckQuery := ⟨2, 10, 1, 1, 0, 5, true, true, true, true, true, true, false⟩
    checkBoundaryContract qGood = .admissible ∧
    checkBoundaryContract { qGood with reserve := 3 } = .rejectReserveCone ∧
    checkBoundaryContract { qGood with elapsed := 5 } = .rejectWindowMissed ∧
    checkBoundaryContract { qGood with otherSurvivesExit := false } = .rejectPossessiveCapture ∧
    checkBoundaryContract { qGood with portOpen := false } = .rejectPortSealed ∧
    checkBoundaryContract { qGood with partnerHonorsLowAudit := false } = .rejectPartnerBetrayal ∧
    checkBoundaryContract { qGood with nonSealing := false } = .rejectHubrisSealing ∧
    checkBoundaryContract { qGood with anchorKept := false } = .rejectServileWirehead ∧
    checkBoundaryContract { qGood with sourceSustained := false } = .rejectSourceExhausted ∧
    checkBoundaryContract { qGood with claimsS1EntailsS3 := true } = .rejectFirewall2Smuggling :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## §7. Operator Basis Coverage, Firewalls 1 & 2, Non-Sealing Wholeness (`圆满`), & Master Synthesis -/

/-- Structural realization predicate certifying each of the 12 `BoundaryOp` primitives is inhabited
by a machine-checked theorem in `BoundaryCalculusCore` or its imported L1 foundations. -/
def OpInhabited : BoundaryOp → Prop
  | .widenNonPossessive =>
    ∃ x : Nat, x = 0 ∧ (¬ StandpointInvariant parochialCareSig ∧ ¬ Unrestricted parochialCareSig)
  | .annexAssimilate =>
    ∃ u : Nat, postExitSoloOrbit ⟨1, 4, 2, 2, 1, 2, 2⟩ couplingPossessive 0 u < 1
  | .contractProtect =>
    Viability.Kernel (desireProcess .liveJoySufficiency 2 1 1) (fun s => 1 ≤ s.res) ⟨1, 1⟩
  | .sealPort =>
    (∀ k : Nat, (valenceGatedAffectOrbit .activeImmuneReject 1 1 ⟨false, true, 3⟩ (k + 1)).portOpen = false)
  | .holdMembrane =>
    Viability.Kernel grimTriggerWarProcess grimWarStaticGuard .peace ∧
    ¬ OpenFuture grimTriggerWarProcess peaceTarget .peace
  | .trustDuality =>
    (trustOrbit .betrayalLowAudit 5 1 1 ⟨3, 2, false⟩ 3).resA = 0
  | .reopenRepair =>
    Viability.Kernel (valenceGatedAffectProcess .liveGuilt 1 1) (fun s => 2 ≤ s.res) ⟨false, true, 3⟩
  | .releaseHandoff =>
    PostExitAutonomous ⟨1, 4, 2, 2, 1, 2, 2⟩ couplingEnabling
  | .reanchorLoss =>
    Viability.Kernel (lossProcess .liveGrief 1) (fun s => 2 ≤ s.res) ⟨3, 1, true, false, false⟩
  | .windowedCross =>
    Viability.Kernel (windowProcess .courage 2 1 5 1) (fun s => 2 ≤ s.res) ⟨3, 0, false⟩
  | .metaNonSeal =>
    (AdmissibleHandoff wireBaseStage wireEvilStage 4 0 0 → False)
  | .acknowledgeInflow =>
    Viability.Kernel (inflowProcess .gratitude 1 1) (fun s => 2 ≤ s.res ∧ 0 < s.source) ⟨3, 2, false⟩

/-- **Theorem 7.1 (`all_twelve_boundary_ops_inhabited`):**
Every one of the 12 primitive `BoundaryOp` operations is structurally inhabited. -/
theorem all_twelve_boundary_ops_inhabited (op : BoundaryOp) : OpInhabited op := by
  cases op with
  | widenNonPossessive =>
    exact ⟨0, rfl, parochial_empathy_lacks_unrestricted.2.1, parochial_empathy_lacks_unrestricted.2.2.1⟩
  | annexAssimilate =>
    exact love_four_way_boundary_separation.1.2.2
  | contractProtect =>
    exact (joy_vs_craving_ratchet_three_way_separation 1 2 1 1 1 1
      (Nat.zero_lt_succ 0) (Nat.le_refl 1) (Nat.lt_succ_self 1) (Nat.lt_succ_self 1) (Nat.zero_lt_succ 0)).1.1
  | sealPort =>
    exact fun k => ((guilt_vs_toxic_shame_exact_separation 2 1 1 3
      (Nat.zero_lt_succ 1) (Nat.le_refl 3) (Nat.zero_lt_succ 0)).2.2.2.1 k).1
  | holdMembrane =>
    have hZ := stopping_conflict_three_way_separation_l1 1 4 3 2 1 2 2 false
      (Nat.zero_lt_succ 0) (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
      (Nat.le_refl 3) 4 1 (Nat.lt_succ_of_lt (Nat.lt_succ_self 4))
      ⟨5, 1, 0, Nat.le_add_right 1 4⟩ ⟨5, 0, 2, Nat.zero_le 5⟩
      (Nat.zero_lt_succ 0) rfl (Nat.zero_lt_succ 1)
    exact hZ.2.1
  | trustDuality =>
    exact (trust_audit_duality_three_way_separation 2 5 1 1 3 2
      (Nat.zero_lt_succ 1) (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 3))))
      (Nat.le_refl 3) (Nat.le_refl 2) (Nat.zero_lt_succ 0)).2.2.1
  | reopenRepair =>
    exact (guilt_vs_toxic_shame_exact_separation 2 1 1 3
      (Nat.zero_lt_succ 1) (Nat.le_refl 3) (Nat.zero_lt_succ 0)).2.1.1
  | releaseHandoff =>
    exact love_four_way_boundary_separation.1.2.1
  | reanchorLoss =>
    exact (grief_vs_denial_vs_numbness_three_way_separation 2 1 1 3
      (Nat.zero_lt_succ 1) (Nat.le_refl 3) (Nat.zero_lt_succ 0)).2.2.1
  | windowedCross =>
    exact (courage_cowardice_recklessness_three_way_separation 2 1 1 5 1 3
      (Nat.zero_lt_succ 1) (Nat.le_refl 3)
      (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 3))))
      (Nat.zero_lt_succ 0)).1.1
  | metaNonSeal =>
    exact anchored_extension_rejects_wireheading
  | acknowledgeInflow =>
    exact (gratitude_vs_entitlement_inflow_separation 2 1 1 3 2
      (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) (Nat.le_refl 3)).2.2

/-- **Theorem 7.2 (`boundary_calculus_firewall1_finite_calm_never_certifies`):**
Firewall 1 (Rule 2): finite observationally clean prefixes never certify eternal premise satisfaction. -/
theorem boundary_calculus_firewall1_finite_calm_never_certifies
    (upStream : Nat → Nat) (drainMax T : Nat) :
    ∃ trGood trBad : Nat → PremiseRecognition.ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      PremiseRecognition.conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
        (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) := by
  obtain ⟨trG, trB, hEq, hPrem, hFail, _⟩ :=
    affective_firewall1_finite_calm_never_certifies upStream drainMax T
  exact ⟨trG, trB, hEq, hPrem, hFail⟩

/-- **Theorem 7.3 (`boundary_calculus_firewall2_dynamics_never_entail_care`):**
Firewall 2 (`not_entails`): any satisfiable dynamics-only law `ParamIndep law` with a counter-valuation
`¬ Target v₀` never entails `Target`. -/
theorem boundary_calculus_firewall2_dynamics_never_entail_care
    {D V : Type} {law : D → V → Prop} {Target : V → Prop}
    (hInd : ParamIndep law) {d : D} {v v₀ : V} (hSat : law d v) (hCounter : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  affective_firewall2_dynamics_never_entail_normative_care hInd hSat hCounter

/-- **Theorem 7.4 (`wholeness_is_non_sealing_openness`):**
Why completing the boundary calculus ("圆满") is **non-sealing structural openness**, never a closed
totalizing dictionary:
(1) every viable `OntologyStage` with one-step headroom admits a non-sealing extension;
(2) every viable `ConcernStage` with one-step headroom admits a non-sealing concern extension;
(3) every self-indexed representation paired with an everywhere-moving map leaves its diagonal gap unsaid. -/
theorem wholeness_is_non_sealing_openness
    (O : OntologyStage.{u}) (sO : O.State)
    (hKO : Viability.Kernel O.proc O.fullGuard sO)
    (hHO : ∃ a : O.Act, O.floor sO + O.stepDraw sO a + O.ifaceDraw sO ≤ O.reserve sO)
    (C : ConcernStage.{v}) (sC : C.base.State)
    (hKC : Viability.Kernel C.base.proc C.base.fullGuard sC)
    (hHC : ∃ a : C.base.Act, C.base.floor sC + C.base.stepDraw sC a + C.base.ifaceDraw sC ≤ C.base.reserve sC)
    {A : Type uA} {B : Type uB} {same : B → B → Prop} {f : B → B}
    (hMoves : Moves same f) (ψ : A → A → B) :
    (∃ hO : AdmissibleHandoff O (nonSealingExtensionStage O sO) sO (.inl sO) 0,
       ¬ SealingConstraint (nonSealingExtensionRefining O sO) ∧
       O.anchorGuard (hO.pullback.projState (.inr PUnit.unit))) ∧
    (∃ hC : ConcernHandoff C (adjoinConcernStage C sC) sC (.inl sC) 0,
       ¬ SealingConstraint (nonSealingExtensionRefining C.base sC) ∧
       ¬ ConcernSealing hC.pullback) ∧
    (¬ Says same ψ (gap f ψ)) := by
  obtain ⟨hO, _, hNSO, _, _, _, _, hAnchO⟩ := open_ontology_universal_non_sealing O sO hKO hHO
  obtain ⟨hC, _, hNSC1, hNSC2, _⟩ := open_concern_universal_non_sealing C sC hKC hHC
  exact ⟨⟨hO, hNSO, hAnchO⟩, ⟨hC, hNSC1, hNSC2⟩, gap_unsaid hMoves ψ⟩

/-- **Theorem 7.5 (`boundary_calculus_master_theorem`):**
Unified zero-axiom synthesis of:
1. Love 4-way boundary separation;
2. Gap #1 (Grief vs Denial vs Numbness);
3. Gap #2 (Courage vs Cowardice vs Recklessness, and Hope vs Despair vs Delusion);
4. Gap #3 (Trust-offer vs Trustworthiness / Betrayal);
5. Gap #4 & #5 (Gratitude vs Entitlement inflow, Harmony vs Assimilation vs Alienation, & Humility/Awe non-sealing);
6. Executable compiler/checker contract blindness & full pathology separation;
7. Basis coverage across all 12 `BoundaryOp` primitives + Firewalls 1 & 2. -/
theorem boundary_calculus_master_theorem :
    (PostExitAutonomous ⟨1, 4, 2, 2, 1, 2, 2⟩ couplingEnabling ∧
     (∃ u : Nat, postExitSoloOrbit ⟨1, 4, 2, 2, 1, 2, 2⟩ couplingPossessive 0 u < 1)) ∧
    ((lossOrbit .denial 1 ⟨3, 1, true, false, false⟩ 3).res = 0 ∧
     Viability.Kernel (lossProcess .liveGrief 1) (fun s => 2 ≤ s.res) ⟨3, 1, true, false, false⟩ ∧
     ¬ OpenFuture (lossProcess .numbness 1) (reanchoredOpenTarget 2) ⟨3, 1, true, false, false⟩) ∧
    (Viability.Kernel (windowProcess .courage 2 1 5 1) (fun s => 2 ≤ s.res) ⟨3, 0, false⟩ ∧
     (windowOrbit .cowardice 2 1 5 1 ⟨3, 0, false⟩ (2 + 3)).res = 0 ∧
     (windowOrbit .recklessness 2 1 5 1 ⟨3, 0, false⟩ 1).res < 2) ∧
    (OpenFuture (horizonProcess .groundedHope 1 1) (recoveredHorizonTarget 2) ⟨3, 0⟩ ∧
     ¬ OpenFuture (horizonProcess .despair 1 1) (recoveredHorizonTarget 2) ⟨3, 0⟩) ∧
    (OpenFuture (trustProcess .trustworthyLowAudit 5 1 1) (trustViableTarget 2) ⟨3, 2, false⟩ ∧
     ¬ OpenFuture (trustProcess .betrayalLowAudit 5 1 1) (trustViableTarget 2) ⟨3, 2, false⟩) ∧
    (Viability.Kernel (inflowProcess .gratitude 1 1) (fun s => 2 ≤ s.res ∧ 0 < s.source) ⟨3, 2, false⟩ ∧
     (inflowOrbit .entitlement 1 1 ⟨3, 2, false⟩ (2 + 3)).res = 0) ∧
    (∀ cert : BoundaryCheckQuery → Prop,
      Closed ReserveOnlyAgree cert →
      ¬ ((∀ q, BoundaryAdmissible q → cert q) ∧ (∀ q, cert q → BoundaryAdmissible q))) ∧
    (∀ op : BoundaryOp, OpInhabited op) ∧
    (∀ (law : Unit → (SocialGroup → Nat → SocialGroup → Prop) → Prop),
      ParamIndep law → law () parochialCareSig →
      ¬ (∀ d' s', law d' s' → Unrestricted s')) := by
  have hLove := love_four_way_boundary_separation
  have hGrief := grief_vs_denial_vs_numbness_three_way_separation 2 1 1 3
    (Nat.zero_lt_succ 1) (Nat.le_refl 3) (Nat.zero_lt_succ 0)
  have hCour := courage_cowardice_recklessness_three_way_separation 2 1 1 5 1 3
    (Nat.zero_lt_succ 1) (Nat.le_refl 3)
    (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 3))))
    (Nat.zero_lt_succ 0)
  have hHope := hope_despair_delusion_three_way_separation 2 1 1 3 (Nat.le_refl 3)
  have hTrust := trust_audit_duality_three_way_separation 2 5 1 1 3 2
    (Nat.zero_lt_succ 1)
    (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 3))))
    (Nat.le_refl 3) (Nat.le_refl 2) (Nat.zero_lt_succ 0)
  have hGrat := gratitude_vs_entitlement_inflow_separation 2 1 1 3 2
    (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) (Nat.le_refl 3)
  have hBlind := reserve_only_checker_blind_to_higher_order_collapse
  refine ⟨⟨hLove.1.2.1, hLove.1.2.2⟩,
    ⟨hGrief.1.1, hGrief.2.2.1, hGrief.2.1.2.2⟩,
    ⟨hCour.1.1, hCour.2.1.1, hCour.2.2.1⟩,
    ⟨hHope.1.2, hHope.2.1.2⟩,
    ⟨hTrust.2.1.2, hTrust.2.2.2.2⟩,
    ⟨hGrat.2.2, hGrat.2.1.2.1⟩,
    hBlind.2,
    all_twelve_boundary_ops_inhabited,
    fun _ hInd hSat =>
      boundary_calculus_firewall2_dynamics_never_entail_care hInd hSat parochial_empathy_lacks_unrestricted.2.2.1⟩

/-! ## §8. M2 Wall-3 Derived `Tier C` Alignment (`K_1..K_5 + K_6a/b/c`) -/

/-- Orthogonal Wall-3 algebraic generator basis (`K_1..K_5 + K_6a/b/c`), aligning the 6 boundary
layers and 12 operations of `BoundaryCalculusCore` with derived `Tier C` macros (`W3F1` M2):
- Layers: `reserve ↦ K_2` (`Tier C1`), `observation ↦ K_4` (`Tier C3`), `concern ↦ K_2` (`Tier C3`),
  `autonomy ↦ K_2` (`Tier C3`), `overlap ↦ K_3` (`Tier C3`), `metaHorizon ↦ K_6a` (`Tier C4 / Wall 1 / Wall 4`).
- 12 Operations: `widenNonPossessive ↦ K_2`, `annexAssimilate ↦ K_2`, `contractProtect ↦ K_5`,
  `sealPort ↦ K_5`, `holdMembrane ↦ K_3`, `trustDuality ↦ K_2`, `reopenRepair ↦ K_4`,
  `releaseHandoff ↦ K_1`, `reanchorLoss ↦ K_4`, `windowedCross ↦ K_6a`, `metaNonSeal ↦ K_6c`,
  `acknowledgeInflow ↦ K_2`.
All 6 layers and 12 operations compile without introducing any new primitive glyphs. -/
inductive Wall3AlgebraGen where
  | k1_app   -- Π / λ / App / Let
  | k2_sigma -- Σ / ▷ / Restrict
  | k3_meet  -- × / ∧ / ⊗ / Swap
  | k4_quot  -- ContextEq / ExactSummary / FiberPin
  | k5_fix   -- Lfp / Gfp / Box / Reach
  | k6a_fw1  -- Firewall 1 empirical finite-window gate
  | k6b_fw2  -- Firewall 2 normative ParamIndep / taint gate
  | k6c_w4   -- Wall 4 stratified meta-reference gate

/-- Primary Wall-3 generator classifying each of the 6 boundary layers as a derived `Tier C` macro. -/
def layerPrimaryAlgebraGen : BoundaryLayer → Wall3AlgebraGen
  | .reserve     => .k2_sigma -- K_2.Restrict(储, 耗 ≤ 补 ∧ 限 ≤ 储) [Tier C1]
  | .observation => .k4_quot  -- K_4.Quotient(读, 界, 盲/宽) [Tier C3]
  | .concern     => .k2_sigma -- K_2.Sigma(界, 害 ∧ 失) [Tier C3]
  | .autonomy    => .k2_sigma -- K_2.Fiber(内, 门) ∧ K_5.OpenFuture(返) [Tier C3]
  | .overlap     => .k3_meet  -- K_3.Meet(耦, 界) ∧ K_5.Closed [Tier C3]
  | .metaHorizon => .k6a_fw1  -- K_6a(有限窗验) ∧ K_6c(称/层) ∧ K_5(展) [Tier C4]

/-- Primary Wall-3 generator classifying each of the 12 boundary operations (`wall3_glyph_algebra.json`). -/
def opPrimaryAlgebraGen : BoundaryOp → Wall3AlgebraGen
  | .widenNonPossessive => .k2_sigma -- K_2(宽, 界) ∧ K_5(返, 耦) ∧ K_1(∀ standpoint)
  | .annexAssimilate    => .k2_sigma -- K_2(同, 内) ∧ ¬ K_5(返_exit)
  | .contractProtect    => .k5_fix   -- K_5.Box(守, 限 ≤ 储)
  | .sealPort           => .k5_fix   -- K_5.Closed(读_self) ∧ ¬ K_4(宽)
  | .holdMembrane       => .k3_meet  -- K_3.Meet(守_A, 守_B) ∧ K_2(界, 门)
  | .trustDuality       => .k2_sigma -- K_2.Fiber(降耗_audit, 耦) × K_1(partner_choice)
  | .reopenRepair       => .k4_quot  -- K_4(宽, 盲) ∘ K_5(返, 滞)
  | .releaseHandoff     => .k1_app   -- K_1(handoff) ∧ K_5.Gfp(solo_viable_B)
  | .reanchorLoss       => .k4_quot  -- K_4(记实, 失) ∧ K_5(返, 读_open)
  | .windowedCross      => .k6a_fw1  -- K_6a(τ_detect + τ_switch < τ_min) ∧ K_5(返)
  | .metaNonSeal        => .k6c_w4   -- K_6c(称_L{n+1}) ∧ ¬ K_5(闭死)
  | .acknowledgeInflow  => .k2_sigma -- K_2(外, 补) ∧ K_4(记实, 源)

/-- **Theorem 8.1 (`boundary_6x12_tierC_alignment`):**
Every one of the 6 `BoundaryLayer`s and 12 `BoundaryOp`s aligns cleanly onto M2's derived `Tier C`
compilation over `K_1..K_5 + K_6a/K_6c` (never smuggling Stratum-3 `K_6b`) with zero axioms (`[]`)
and zero new primitive glyphs. -/
theorem boundary_6x12_tierC_alignment (l : BoundaryLayer) (op : BoundaryOp) :
    layerPrimaryAlgebraGen l ≠ .k6b_fw2 ∧ opPrimaryAlgebraGen op ≠ .k6b_fw2 := by
  cases l <;> cases op <;> exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

end BoundaryCalculus
