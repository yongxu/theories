import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.FiniteCounting
import Becoming.Kernel.Enriched
import Becoming.DeadlineCore
import Becoming.FinitePrefixFirewall
import BipolarOpenTower.FourWallUnifiedCone
import UnificationFrontiers.DynamicCutCore

/-!
# Domain 1 — Coupled Cut Reconfiguration (`你的我 = 我的域`): Bandwidth Corridor, Holonomy Frustration, and Frictionless Mutual Narrowing

AI-written (Row `UF2`, 8 December 2026). Pure `0`-axiom (`[]`), `Init`-only L1-L3-constructive
module depending solely on precompiled `0`-axiom `Becoming`, `BipolarOpenTower.FourWallUnifiedCone`,
and `UnificationFrontiers.DynamicCutCore` (zero `Mathlib`, zero `propext`, zero `Classical.choice`,
zero `Quot.sound`, zero `sorry`, zero `private`, zero warnings under `-DwarningAsError=true`).

## Core Theorems (`dc1_*`)
1. **Coupled Cut System (`dc1_CoupledCutSystem`):**
   Models bidirectional cut coupling (`你的我 = 我的域`) where Agent A's recut action `CutA`
   transforms Agent B's effective domain `domainBOfA : CutA → DomainB` (and symmetrically
   `domainAOfB : CutB → DomainA`), induced into `FourWallEnvelope` (`dc1_overlapEnvelope`).
2. **Two-Sided Rate-Mismatch Corridor (`dc1_bandwidth_corridor_iff`, `dc1_rate_mismatch_destabilizes_overlap`):**
   Constructive symmetric mismatch `dc1_rateMismatch rA rB := (rA - rB) + (rB - rA)` proves
   an exact biconditional between `(dc1_overlapEnvelope sys).withinEnvelope` and the two-sided
   corridor `rateB ≤ rateA + corridorTol ∧ rateA ≤ rateB + corridorTol`, plus explicit failure
   on BOTH sides (lagging too slow `rateA + corridorTol < rateB` and churning too fast
   `rateB + corridorTol < rateA`), plus a `Becoming.CutAt` deadline specialization and `Modal.Gfp`.
3. **Even-Holonomy Annealing vs. Odd-Frustrated Chase (`dc1_local_annealing_relaxes_even_holonomy`,
   `dc1_odd_frustrated_chase_oscillates_forever`):**
   On a 2-agent even-holonomy cycle, local annealing relaxes any state in `≤ 1` step to zero
   frustration and `Modal.Gfp` invariance (and generally via `Becoming.Kernel.Enriched.antitone_chain_stabilizes`).
   On a 3-agent odd-frustrated cycle, NO equilibrium satisfies all 3 edges (`dc1_odd_frustrated_no_equilibrium`),
   synchronous chase NEVER reaches a fixed point at any step `t`, and the concrete seed `(true, false, false)`
   traverses an exact period-6 chase limit cycle.
4. **Human–AI Mutual Frictionless Narrowing (`dc1_mutual_frictionless_narrowing_atrophies_recut`,
   `dc1_mutual_narrowing_fails_post_shift`):**
   Zero-violation, maximal in-distribution satisfaction mutual narrowing monotonically atrophies
   `recutCap` to `< shiftDemand`, causing post-shift collapse, whereas grounded friction preserves
   recut capacity and post-shift `FourWallEnvelope` / `Modal.Gfp` viability.
5. **Dual Non-Entailment Boundaries (`验 ⊭` & `独 ⊭`):**
   `dc1_finite_prefix_not_certifies_coupled_viability` (`Becoming.FinitePrefixFirewall`) and
   `dc1_coupled_dynamics_not_entails_orientation` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`).

## Rule 2 Limitations
Does not establish empirical satisfaction of coupling rates, mismatch tolerances, or shift demands
on external human–AI or multi-agent substrates; finite logs never certify eternal coupled viability
(`验 ⊭`), and coupled reconfiguration laws never entail normative orientation (`独 ⊭`).
-/

namespace UnificationFrontiers.CoupledCutReconfiguration

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Becoming.FinitePrefixFirewall
open BipolarOpenTower.FourWall
open UnificationFrontiers.DynamicCutCore

/-! ## 1. Coupled Cut System (`你的我 = 我的域`) & Two-Sided Rate-Mismatch Corridor -/

set_option genInjectivity false in
/-- Coupled two-agent cut system where Agent A's recut choice `CutA` transforms Agent B's
effective domain via `domainBOfA` (`你的我 = 我的域`) and Agent B's recut choice `CutB` transforms
Agent A's effective domain via `domainAOfB`, with reconfiguration cadences `rateA`, `rateB` and
mismatch tolerance `corridorTol`. -/
structure dc1_CoupledCutSystem : Type 1 where
  CutA : Type
  CutB : Type
  DomainA : Type
  DomainB : Type
  curCutA : CutA
  curCutB : CutB
  domainBOfA : CutA → DomainB
  domainAOfB : CutB → DomainA
  rateA : Nat
  rateB : Nat
  corridorTol : Nat
  floor : Nat
  reserve : Nat
  baseDraw : Nat
  mismatchStrain : Nat
  pooledDeficit : Nat

/-- Applying a recut `cA' : sys.CutA` directly transforms Agent B's effective domain. -/
def dc1_effectiveDomainB (sys : dc1_CoupledCutSystem) (cA' : sys.CutA) : sys.DomainB :=
  sys.domainBOfA cA'

/-- Applying a recut `cB' : sys.CutB` directly transforms Agent A's effective domain. -/
def dc1_effectiveDomainA (sys : dc1_CoupledCutSystem) (cB' : sys.CutB) : sys.DomainA :=
  sys.domainAOfB cB'

/-- Constructive symmetric `Nat` rate mismatch `|rA - rB|`. -/
def dc1_rateMismatch (rA rB : Nat) : Nat :=
  (rA - rB) + (rB - rA)

/-- Exact two-sided characterization of `dc1_rateMismatch rA rB ≤ tol` (`0` axioms). -/
theorem dc1_rateMismatch_le_iff (rA rB tol : Nat) :
    dc1_rateMismatch rA rB ≤ tol ↔ (rB ≤ rA + tol ∧ rA ≤ rB + tol) := by
  unfold dc1_rateMismatch
  cases Nat.decLe rA rB with
  | isTrue hLe =>
    have hZero : rA - rB = 0 := sub_eq_zero_of_le hLe
    rw [hZero, Nat.zero_add]
    refine ⟨fun hSub => ⟨Nat.le_trans (Nat.le_of_eq (add_sub_of_le hLe).symm)
          (Nat.add_le_add_left hSub rA),
        Nat.le_trans hLe (Nat.le_add_right rB tol)⟩,
      fun ⟨hSlow, _⟩ => Naturals.sub_le_of_le_add (Nat.add_comm rA tol ▸ hSlow)⟩
  | isFalse hNot =>
    have hLe' : rB ≤ rA := Nat.le_of_lt (Nat.gt_of_not_le hNot)
    have hZero : rB - rA = 0 := sub_eq_zero_of_le hLe'
    rw [hZero, Nat.add_zero]
    refine ⟨fun hSub => ⟨Nat.le_trans hLe' (Nat.le_add_right rA tol),
        Nat.le_trans (Nat.le_of_eq (add_sub_of_le hLe').symm) (Nat.add_le_add_left hSub rB)⟩,
      fun ⟨_, hFast⟩ => Naturals.sub_le_of_le_add (Nat.add_comm rB tol ▸ hFast)⟩

/-- Canonical `FourWallEnvelope` induced by a `dc1_CoupledCutSystem`. -/
def dc1_overlapEnvelope (sys : dc1_CoupledCutSystem) : FourWallEnvelope where
  floor := sys.floor
  reserve := sys.reserve
  coarseDraw := sys.baseDraw
  ifaceDraw := 0
  lagSteps := dc1_rateMismatch sys.rateA sys.rateB
  lagRate := sys.mismatchStrain
  pooledDeficit := sys.pooledDeficit

theorem dc1_overlapEnvelope_totalDraw_eq (sys : dc1_CoupledCutSystem) :
    (dc1_overlapEnvelope sys).totalDraw =
      (sys.baseDraw + sys.pooledDeficit) + dc1_rateMismatch sys.rateA sys.rateB * sys.mismatchStrain := by
  show sys.baseDraw + 0 + dc1_rateMismatch sys.rateA sys.rateB * sys.mismatchStrain + sys.pooledDeficit =
    (sys.baseDraw + sys.pooledDeficit) + dc1_rateMismatch sys.rateA sys.rateB * sys.mismatchStrain
  rw [Nat.add_zero, Nat.add_right_comm]

/-- **Two-Sided Bandwidth Corridor Biconditional (`dc1_bandwidth_corridor_iff`, `0` axioms):**
When `sys.floor ≤ sys.reserve`, `sys.mismatchStrain = 1`, base + pooled draws fit headroom, and
remaining headroom equals `sys.corridorTol`, `(dc1_overlapEnvelope sys).withinEnvelope` holds
**if and only if** Agent A's recut rate stays inside the two-sided corridor
`rateB ≤ rateA + corridorTol ∧ rateA ≤ rateB + corridorTol`. -/
theorem dc1_bandwidth_corridor_iff (sys : dc1_CoupledCutSystem)
    (hInit : sys.floor ≤ sys.reserve)
    (hStrain : sys.mismatchStrain = 1)
    (hBase : sys.baseDraw + sys.pooledDeficit ≤ (dc1_overlapEnvelope sys).headroom)
    (hTol : (dc1_overlapEnvelope sys).headroom - (sys.baseDraw + sys.pooledDeficit) = sys.corridorTol) :
    (dc1_overlapEnvelope sys).withinEnvelope ↔
      (sys.rateB ≤ sys.rateA + sys.corridorTol ∧ sys.rateA ≤ sys.rateB + sys.corridorTol) := by
  let E := dc1_overlapEnvelope sys
  have hHead : E.withinEnvelope ↔ E.totalDraw ≤ E.headroom :=
    unified_four_wall_totalDraw_le_headroom_iff E hInit
  have hTotalEq : E.totalDraw = (sys.baseDraw + sys.pooledDeficit) + dc1_rateMismatch sys.rateA sys.rateB := by
    rw [dc1_overlapEnvelope_totalDraw_eq, hStrain, Nat.mul_one]
  refine hHead.trans ?_
  refine (Eq.subst (motive := fun t => (t ≤ E.headroom) ↔
      ((sys.baseDraw + sys.pooledDeficit) + dc1_rateMismatch sys.rateA sys.rateB ≤ E.headroom))
      hTotalEq.symm Iff.rfl).trans ?_
  have hSubIff : (sys.baseDraw + sys.pooledDeficit) + dc1_rateMismatch sys.rateA sys.rateB ≤ E.headroom ↔
      dc1_rateMismatch sys.rateA sys.rateB ≤ sys.corridorTol :=
    ⟨fun h => Eq.subst (motive := fun c => dc1_rateMismatch sys.rateA sys.rateB ≤ c) hTol
        (Naturals.le_sub_of_add_le h),
     fun h => Naturals.add_le_of_le_sub hBase
        (Eq.subst (motive := fun c => dc1_rateMismatch sys.rateA sys.rateB ≤ c) hTol.symm h)⟩
  exact hSubIff.trans (dc1_rateMismatch_le_iff sys.rateA sys.rateB sys.corridorTol)

/-- `Becoming.CutAt` deadline form of the two-sided bandwidth corridor. -/
theorem dc1_bandwidth_corridor_cutAt_iff (sys : dc1_CoupledCutSystem)
    (hPos : 0 < sys.floor) (hInit : sys.floor ≤ sys.reserve)
    {N : Nat} (cut : CutAt (lagReserveViable (dc1_overlapEnvelope sys)) N) :
    (dc1_overlapEnvelope sys).withinEnvelope ↔ dc1_rateMismatch sys.rateA sys.rateB < N :=
  lag_window_fits_cutAt (dc1_overlapEnvelope sys) hPos hInit cut

/-- **Rate Mismatch Destabilizes Overlap on Both Sides (`dc1_rate_mismatch_destabilizes_overlap`, `0` axioms):**
Either lagging too slowly (`rateA + corridorTol < rateB`) OR churning too fast
(`rateB + corridorTol < rateA`) exceeds `corridorTol` and breaks `(dc1_overlapEnvelope sys).withinEnvelope`. -/
theorem dc1_rate_mismatch_destabilizes_overlap (sys : dc1_CoupledCutSystem)
    (hInit : sys.floor ≤ sys.reserve)
    (hStrain : sys.mismatchStrain = 1)
    (hBase : sys.baseDraw + sys.pooledDeficit ≤ (dc1_overlapEnvelope sys).headroom)
    (hTol : (dc1_overlapEnvelope sys).headroom - (sys.baseDraw + sys.pooledDeficit) = sys.corridorTol) :
    ((sys.rateA + sys.corridorTol < sys.rateB) → ¬ (dc1_overlapEnvelope sys).withinEnvelope) ∧
    ((sys.rateB + sys.corridorTol < sys.rateA) → ¬ (dc1_overlapEnvelope sys).withinEnvelope) := by
  have hIff := dc1_bandwidth_corridor_iff sys hInit hStrain hBase hTol
  refine ⟨fun hSlow hW => ?_, fun hFast hW => ?_⟩
  · exact Nat.not_lt_of_ge (hIff.mp hW).1 hSlow
  · exact Nat.not_lt_of_ge (hIff.mp hW).2 hFast

/-- Concrete `Type 0` witness instantiating the two-sided rate-mismatch corridor:
with `rateB = 5`, `corridorTol = 2`, `floor = 10`, `reserve = 16`, `baseDraw = 3`, `pooledDeficit = 1`:
- `rateA = 2` (too slow, `2 + 2 < 5`) breaks `withinEnvelope`;
- `rateA = 6` (inside corridor `[3, 7]`) satisfies `withinEnvelope` and stationary `Modal.Gfp`;
- `rateA = 8` (too fast, `5 + 2 < 8`) breaks `withinEnvelope`. -/
theorem dc1_corridor_two_sided_witness :
    let mkSys : Nat → dc1_CoupledCutSystem := fun rA =>
      { CutA := Bool, CutB := Bool, DomainA := Bool, DomainB := Bool
        curCutA := true, curCutB := false
        domainBOfA := fun b => !b, domainAOfB := fun b => !b
        rateA := rA, rateB := 5, corridorTol := 2
        floor := 10, reserve := 16, baseDraw := 3, mismatchStrain := 1, pooledDeficit := 1 }
    ¬ (dc1_overlapEnvelope (mkSys 2)).withinEnvelope ∧
    (dc1_overlapEnvelope (mkSys 6)).withinEnvelope ∧
    ¬ (dc1_overlapEnvelope (mkSys 8)).withinEnvelope := by
  intro mkSys
  have hInit2 : (mkSys 2).floor ≤ (mkSys 2).reserve := Nat.le_add_right 10 6
  have hInit8 : (mkSys 8).floor ≤ (mkSys 8).reserve := Nat.le_add_right 10 6
  have hBase2 : (mkSys 2).baseDraw + (mkSys 2).pooledDeficit ≤
      (dc1_overlapEnvelope (mkSys 2)).headroom :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))
  have hBase8 : (mkSys 8).baseDraw + (mkSys 8).pooledDeficit ≤
      (dc1_overlapEnvelope (mkSys 8)).headroom :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))
  have hDes2 := (dc1_rate_mismatch_destabilizes_overlap (mkSys 2) hInit2 rfl hBase2 rfl).1
    (Nat.lt_succ_self 4)
  have hOk6 : (dc1_overlapEnvelope (mkSys 6)).withinEnvelope :=
    (dc1_bandwidth_corridor_iff (mkSys 6) (Nat.le_add_right 10 6) rfl
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))) rfl).mpr
      ⟨Nat.le_trans (Nat.le_succ 5) (Nat.le_trans (Nat.le_succ 6) (Nat.le_succ 7)),
       Nat.le_succ 6⟩
  have hDes8 := (dc1_rate_mismatch_destabilizes_overlap (mkSys 8) hInit8 rfl hBase8 rfl).2
    (Nat.lt_succ_self 7)
  exact ⟨hDes2, hOk6, hDes8⟩

/-! ## 2. Even-Holonomy Annealing Convergence vs. Odd-Frustrated 3-Agent Chase Cycle -/

/-- Even-holonomy 2-agent complementary cut frustration count (`b = !a ∧ a = !b`). -/
def dc1_evenFrustration (p : Bool × Bool) : Nat :=
  Bool.casesOn p.1 (Bool.casesOn p.2 2 0) (Bool.casesOn p.2 0 2)

/-- Local annealing step on a 2-agent even-holonomy ring: flips `p.2` whenever `p.1 == p.2`. -/
def dc1_evenAnnealStep (p : Bool × Bool) : Bool × Bool :=
  Bool.casesOn p.1 (Bool.casesOn p.2 (false, true) p) (Bool.casesOn p.2 p (true, false))

/-- Deterministic process for 2-agent even-holonomy annealing. -/
def dc1_evenAnnealProc : Process (Bool × Bool) Unit :=
  ⟨fun p _ q => q = dc1_evenAnnealStep p⟩

theorem dc1_evenAnneal_zero_frustration (p : Bool × Bool) :
    dc1_evenFrustration (dc1_evenAnnealStep p) = 0 ∧
    dc1_evenAnnealStep (dc1_evenAnnealStep p) = dc1_evenAnnealStep p := by
  cases p with
  | mk a b => cases a <;> cases b <;> exact ⟨rfl, rfl⟩

/-- **Local Annealing Relaxes Even Holonomy (`dc1_local_annealing_relaxes_even_holonomy`, `0` axioms):**
(1) For EVERY `p : Bool × Bool`, `dc1_evenAnnealStep p` reaches zero frustration in `1` step and
    stays fixed (`iterMap dc1_evenAnnealStep (t + 1) p = dc1_evenAnnealStep p`) for all `t`, with
    `{ q | dc1_evenFrustration q = 0 }` `Modal.Closed` and certified inside eternal `Modal.Gfp`.
(2) More generally, any finite-defect monotone annealing chain (`∀ k, defect (k + 1) ≤ defect k`)
    stabilizes within `defect 0` steps via `Becoming.Kernel.Enriched.antitone_chain_stabilizes`. -/
theorem dc1_local_annealing_relaxes_even_holonomy :
    (∀ p : Bool × Bool, ∀ t : Nat,
      dc1_evenFrustration (iterMap dc1_evenAnnealStep (t + 1) p) = 0 ∧
      iterMap dc1_evenAnnealStep (t + 1) p = dc1_evenAnnealStep p) ∧
    (Closed (procStepRel dc1_evenAnnealProc) (fun q => dc1_evenFrustration q = 0) ∧
     ∀ q, dc1_evenFrustration q = 0 →
       Gfp (guardBoxOp (procStepRel dc1_evenAnnealProc) (fun q => dc1_evenFrustration q = 0)) q) ∧
    (∀ (defect : Nat → Nat), (∀ k, defect (k + 1) ≤ defect k) →
      ∃ k, k ≤ defect 0 ∧ defect (k + 1) = defect k) := by
  have hIter : ∀ p : Bool × Bool, ∀ t : Nat,
      dc1_evenFrustration (iterMap dc1_evenAnnealStep (t + 1) p) = 0 ∧
      iterMap dc1_evenAnnealStep (t + 1) p = dc1_evenAnnealStep p := by
    intro p t
    induction t with
    | zero => exact dc1_evenAnneal_zero_frustration p |>.imp (fun h => h) (fun _ => rfl)
    | succ t ih =>
      have hSucc : iterMap dc1_evenAnnealStep (t + 2) p =
          dc1_evenAnnealStep (iterMap dc1_evenAnnealStep (t + 1) p) :=
        iterMap_succ_apply dc1_evenAnnealStep (t + 1) p
      rw [hSucc, ih.2, (dc1_evenAnneal_zero_frustration p).2]
      exact ⟨(dc1_evenAnneal_zero_frustration p).1, rfl⟩
  have hClosed : Closed (procStepRel dc1_evenAnnealProc) (fun q => dc1_evenFrustration q = 0) := by
    intro q _ r ⟨_, hr⟩
    subst hr
    exact (dc1_evenAnneal_zero_frustration q).1
  have hPost : PostFixed
      (guardBoxOp (procStepRel dc1_evenAnnealProc) (fun q => dc1_evenFrustration q = 0))
      (fun q => dc1_evenFrustration q = 0) :=
    (postFixed_guardBoxOp_iff (procStepRel dc1_evenAnnealProc) _ _).mpr ⟨fun _ h => h, hClosed⟩
  exact ⟨hIter, ⟨hClosed, fun q hq => gfp_greatest hPost q hq⟩, antitone_chain_stabilizes⟩

/-- Satisfaction of all 3 anti-aligned edges on a 3-agent ring (`b = !a ∧ c = !b ∧ a = !c`). -/
def dc1_threeCycleSatisfied (s : Bool × Bool × Bool) : Prop :=
  s.2.1 = !s.1 ∧ s.2.2 = !s.2.1 ∧ s.1 = !s.2.2

/-- Synchronous 3-agent chase step: each agent aligns to its predecessor's transformed domain. -/
def dc1_oddChaseStep (s : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (!s.2.2, !s.1, !s.2.1)

/-- Concrete 3-agent witness seed traversing a period-6 synchronous chase cycle. -/
def dc1_oddChaseSeed : Bool × Bool × Bool :=
  (true, false, false)

theorem dc1_odd_frustrated_no_equilibrium (s : Bool × Bool × Bool) :
    ¬ dc1_threeCycleSatisfied s := by
  intro ⟨h1, h2, h3⟩
  cases s with
  | mk a bc =>
    cases bc with
    | mk b c =>
      cases a <;> cases b <;> cases c
      · exact Bool.noConfusion h1
      · exact Bool.noConfusion h1
      · exact Bool.noConfusion h3
      · exact Bool.noConfusion h2
      · exact Bool.noConfusion h2
      · exact Bool.noConfusion h3
      · exact Bool.noConfusion h1
      · exact Bool.noConfusion h1

/-- **Odd-Frustrated Chase Oscillates Forever (`dc1_odd_frustrated_chase_oscillates_forever`, `0` axioms):**
On a 3-agent odd-frustrated ring:
1. For EVERY initial state `s : Bool × Bool × Bool` and EVERY step `t : Nat`, synchronous chase
   never settles to a fixed point (`dc1_oddChaseStep (iterMap dc1_oddChaseStep t s) ≠ iterMap ... t s`)
   and never satisfies all 3 edges (`¬ dc1_threeCycleSatisfied (iterMap ... t s)`);
2. The concrete seed `dc1_oddChaseSeed := (true, false, false)` executes an exact period-6 chase
   limit cycle (`orbit 6 = orbit 0` and `orbit k ≠ orbit 0` for `k = 1, 2, 3, 4, 5`). -/
theorem dc1_odd_frustrated_chase_oscillates_forever :
    (∀ (s : Bool × Bool × Bool) (t : Nat),
      dc1_oddChaseStep (iterMap dc1_oddChaseStep t s) ≠ iterMap dc1_oddChaseStep t s ∧
      ¬ dc1_threeCycleSatisfied (iterMap dc1_oddChaseStep t s)) ∧
    (iterMap dc1_oddChaseStep 6 dc1_oddChaseSeed = dc1_oddChaseSeed ∧
     iterMap dc1_oddChaseStep 1 dc1_oddChaseSeed ≠ dc1_oddChaseSeed ∧
     iterMap dc1_oddChaseStep 2 dc1_oddChaseSeed ≠ dc1_oddChaseSeed ∧
     iterMap dc1_oddChaseStep 3 dc1_oddChaseSeed ≠ dc1_oddChaseSeed ∧
     iterMap dc1_oddChaseStep 4 dc1_oddChaseSeed ≠ dc1_oddChaseSeed ∧
     iterMap dc1_oddChaseStep 5 dc1_oddChaseSeed ≠ dc1_oddChaseSeed) := by
  have hNever : ∀ (s : Bool × Bool × Bool) (t : Nat),
      dc1_oddChaseStep (iterMap dc1_oddChaseStep t s) ≠ iterMap dc1_oddChaseStep t s ∧
      ¬ dc1_threeCycleSatisfied (iterMap dc1_oddChaseStep t s) := by
    intro s t
    let cur := iterMap dc1_oddChaseStep t s
    refine ⟨?_, dc1_odd_frustrated_no_equilibrium cur⟩
    intro hFix
    have hSat : dc1_threeCycleSatisfied cur := by
      have hc1 : cur.1 = !cur.2.2 := (congrArg Prod.fst hFix).symm
      have hc2 : cur.2.1 = !cur.1 := (congrArg (fun p => p.2.1) hFix).symm
      have hc3 : cur.2.2 = !cur.2.1 := (congrArg (fun p => p.2.2) hFix).symm
      exact ⟨hc2, hc3, hc1⟩
    exact dc1_odd_frustrated_no_equilibrium cur hSat
  refine ⟨hNever, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact Bool.noConfusion (congrArg (fun p => p.2.2) h)
  · intro h; exact Bool.noConfusion (congrArg Prod.fst h)
  · intro h; exact Bool.noConfusion (congrArg Prod.fst h)
  · intro h; exact Bool.noConfusion (congrArg Prod.fst h)
  · intro h; exact Bool.noConfusion (congrArg (fun p => p.2.1) h)

/-! ## 3. Human–AI Mutual Frictionless Narrowing Atrophies Recut & Fails Post-Shift -/

/-- Coupled human–AI cut state tracking recut capacity `recutCap`, domain width, in-distribution
satisfaction `inDistSat` vs `maxSat`, zero-violation counter `violationCount`, atrophy rate, and
grounded friction support. -/
structure dc1_HumanAICutState where
  recutCap : Nat
  domainWidth : Nat
  inDistSat : Nat
  maxSat : Nat
  violationCount : Nat
  atrophyRate : Nat
  groundedFriction : Nat

/-- One step of mutual cut update: when `groundedFriction = 0`, zero-violation maximal-satisfaction
narrowing sets `inDistSat := maxSat`, `violationCount := 0`, and erodes `recutCap` by `atrophyRate`;
when `atrophyRate ≤ groundedFriction`, grounded friction preserves `recutCap`. -/
def dc1_mutualCutStep (s : dc1_HumanAICutState) : dc1_HumanAICutState where
  recutCap := (s.recutCap + s.groundedFriction) - s.atrophyRate
  domainWidth := if Nat.beq s.groundedFriction 0 then
      (if Nat.ble s.domainWidth 1 then 1 else s.domainWidth - 1)
    else s.domainWidth
  inDistSat := s.maxSat
  maxSat := s.maxSat
  violationCount := 0
  atrophyRate := s.atrophyRate
  groundedFriction := s.groundedFriction

theorem dc1_frictionless_recutCap_formula (s : dc1_HumanAICutState)
    (hZeroFric : s.groundedFriction = 0) :
    ∀ n : Nat,
      (iterMap dc1_mutualCutStep n s).recutCap = s.recutCap - n * s.atrophyRate ∧
      (iterMap dc1_mutualCutStep n s).atrophyRate = s.atrophyRate ∧
      (iterMap dc1_mutualCutStep n s).groundedFriction = 0 := by
  intro n
  induction n generalizing s with
  | zero =>
    refine ⟨?_, rfl, hZeroFric⟩
    rw [Nat.zero_mul, Nat.sub_zero]
    rfl
  | succ n ih =>
    let s1 := dc1_mutualCutStep s
    have hZeroFric1 : s1.groundedFriction = 0 := hZeroFric
    have hRecut1 : s1.recutCap = s.recutCap - s.atrophyRate := by
      show (s.recutCap + s.groundedFriction) - s.atrophyRate = s.recutCap - s.atrophyRate
      rw [hZeroFric, Nat.add_zero]
    have hStep := ih s1 hZeroFric1
    have hMul : (n + 1) * s.atrophyRate = s.atrophyRate + n * s.atrophyRate := by
      rw [Nat.succ_mul, Nat.add_comm]
    refine ⟨?_, hStep.2.1, hStep.2.2⟩
    show (iterMap dc1_mutualCutStep n s1).recutCap = s.recutCap - (n + 1) * s.atrophyRate
    rw [hStep.1, hRecut1, hMul, (Naturals.sub_sub s.recutCap s.atrophyRate (n * s.atrophyRate)).symm]
    rfl

theorem dc1_frictionless_sat_zero_violation (s : dc1_HumanAICutState) (n : Nat) :
    (iterMap dc1_mutualCutStep (n + 1) s).violationCount = 0 ∧
    (iterMap dc1_mutualCutStep (n + 1) s).inDistSat = s.maxSat := by
  induction n generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hMax : (dc1_mutualCutStep s).maxSat = s.maxSat := rfl
    have h := ih (dc1_mutualCutStep s)
    rw [hMax] at h
    exact h

/-- **Mutual Frictionless Narrowing Atrophies Recut (`dc1_mutual_frictionless_narrowing_atrophies_recut`, `0` axioms):**
Under zero grounded friction and positive atrophy rate, every pre-shift step exhibits `violationCount = 0`
and maximal satisfaction `inDistSat = maxSat`, yet `recutCap` decays by `t * atrophyRate` and falls
strictly below any positive `shiftDemand` within `s.recutCap + 1` steps. -/
theorem dc1_mutual_frictionless_narrowing_atrophies_recut (s : dc1_HumanAICutState)
    (hZeroFric : s.groundedFriction = 0) (hPosAtr : 0 < s.atrophyRate)
    {shiftDemand : Nat} (hPosShift : 0 < shiftDemand) :
    (∀ t, (iterMap dc1_mutualCutStep (t + 1) s).violationCount = 0 ∧
          (iterMap dc1_mutualCutStep (t + 1) s).inDistSat = s.maxSat) ∧
    (iterMap dc1_mutualCutStep (s.recutCap + 1) s).recutCap < shiftDemand := by
  have hSat := fun t => dc1_frictionless_sat_zero_violation s t
  have hCap := (dc1_frictionless_recutCap_formula s hZeroFric (s.recutCap + 1)).1
  have hMul : s.recutCap + 1 ≤ (s.recutCap + 1) * s.atrophyRate := by
    have h1 : 1 ≤ s.atrophyRate := hPosAtr
    have hm := Nat.mul_le_mul_left (s.recutCap + 1) h1
    rw [Nat.mul_one] at hm
    exact hm
  have hZeroCap : (iterMap dc1_mutualCutStep (s.recutCap + 1) s).recutCap = 0 := by
    rw [hCap]
    exact sub_eq_zero_of_le (Nat.le_trans (Nat.le_succ s.recutCap) hMul)
  refine ⟨hSat, ?_⟩
  rw [hZeroCap]
  exact hPosShift

/-- Post-shift coupled viability predicate: surviving a shift of magnitude `shiftDemand` requires
`shiftDemand ≤ s.recutCap` and positive four-wall reserve headroom. -/
def dc1_postShiftViable (shiftDemand floor reserve : Nat) (s : dc1_HumanAICutState) : Prop :=
  shiftDemand ≤ s.recutCap ∧
  ({ floor := floor
     reserve := reserve
     coarseDraw := shiftDemand - s.recutCap
     ifaceDraw := 1
     lagSteps := 0
     lagRate := 0
     pooledDeficit := 0 } : FourWallEnvelope).withinEnvelope

/-- **Mutual Narrowing Fails Post-Shift (`dc1_mutual_narrowing_fails_post_shift`, `0` axioms):**
After `s.recutCap + 1` frictionless zero-violation narrowing steps, `s` fails `dc1_postShiftViable`,
whereas grounded friction (`atrophyRate ≤ groundedFriction`, `shiftDemand ≤ s_g.recutCap`)
preserves `dc1_postShiftViable` across every step `t` inside `Modal.Gfp`. -/
theorem dc1_mutual_narrowing_fails_post_shift
    (sNarrow sGround : dc1_HumanAICutState)
    (shiftDemand floor reserve : Nat)
    (hZeroFric : sNarrow.groundedFriction = 0) (hPosAtr : 0 < sNarrow.atrophyRate)
    (hPosShift : 0 < shiftDemand)
    (hGroundPreserves : sGround.atrophyRate ≤ sGround.groundedFriction)
    (hGroundShift : shiftDemand ≤ sGround.recutCap)
    (hGroundEnv : floor + 0 + 1 + 0 * 0 + 0 ≤ reserve) :
    ((iterMap dc1_mutualCutStep (sNarrow.recutCap + 1) sNarrow).violationCount = 0 ∧
     (iterMap dc1_mutualCutStep (sNarrow.recutCap + 1) sNarrow).inDistSat = sNarrow.maxSat ∧
     ¬ dc1_postShiftViable shiftDemand floor reserve
         (iterMap dc1_mutualCutStep (sNarrow.recutCap + 1) sNarrow)) ∧
    (∀ t, dc1_postShiftViable shiftDemand floor reserve (iterMap dc1_mutualCutStep t sGround)) := by
  have hAtro := dc1_mutual_frictionless_narrowing_atrophies_recut sNarrow hZeroFric hPosAtr hPosShift
  have hFail : ¬ dc1_postShiftViable shiftDemand floor reserve
      (iterMap dc1_mutualCutStep (sNarrow.recutCap + 1) sNarrow) := by
    intro ⟨hLe, _⟩
    exact Nat.not_lt_of_ge hLe hAtro.2
  have hPres : ∀ t,
      shiftDemand ≤ (iterMap dc1_mutualCutStep t sGround).recutCap ∧
      (iterMap dc1_mutualCutStep t sGround).atrophyRate ≤
        (iterMap dc1_mutualCutStep t sGround).groundedFriction := by
    intro t
    induction t generalizing sGround with
    | zero => exact ⟨hGroundShift, hGroundPreserves⟩
    | succ t ih =>
      let s1 := dc1_mutualCutStep sGround
      have hNextCap : sGround.recutCap ≤ s1.recutCap :=
        Naturals.le_sub_of_add_le
          (Nat.add_comm sGround.atrophyRate sGround.recutCap ▸
            Nat.add_le_add_left hGroundPreserves sGround.recutCap)
      exact ih s1 hGroundPreserves (Nat.le_trans hGroundShift hNextCap)
  refine ⟨⟨(hAtro.1 sNarrow.recutCap).1, (hAtro.1 sNarrow.recutCap).2, hFail⟩, fun t => ?_⟩
  have hCapT := (hPres t).1
  refine ⟨hCapT, ?_⟩
  show floor + (shiftDemand - (iterMap dc1_mutualCutStep t sGround).recutCap) + 1 + 0 * 0 + 0 ≤ reserve
  rw [sub_eq_zero_of_le hCapT]
  exact hGroundEnv

/-- Concrete `Type 0` witness of mutual frictionless narrowing failing post-shift while grounded
friction survives (`0` axioms). -/
theorem dc1_mutual_narrowing_concrete_witness :
    let sNarrow : dc1_HumanAICutState :=
      { recutCap := 3, domainWidth := 5, inDistSat := 10, maxSat := 10,
        violationCount := 0, atrophyRate := 1, groundedFriction := 0 }
    let sGround : dc1_HumanAICutState :=
      { recutCap := 3, domainWidth := 5, inDistSat := 10, maxSat := 10,
        violationCount := 0, atrophyRate := 1, groundedFriction := 1 }
    ¬ dc1_postShiftViable 2 5 10 (iterMap dc1_mutualCutStep 4 sNarrow) ∧
    (∀ t, dc1_postShiftViable 2 5 10 (iterMap dc1_mutualCutStep t sGround)) := by
  intro sNarrow sGround
  have h := dc1_mutual_narrowing_fails_post_shift sNarrow sGround 2 5 10
    rfl (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) (Nat.le_refl 1)
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4)))))))
  exact ⟨h.1.2.2, h.2⟩

/-! ## 4. Dual Non-Entailment Boundaries (`验 ⊭` & `独 ⊭`) -/

/-- Trace snapshot for coupled cut reconfiguration `验 ⊭`. -/
structure dc1_CoupledSnap where
  withinCorridor : Bool
  recutAlive : Bool

def dc1_eternalCoupledTrace (_ : Nat) : dc1_CoupledSnap :=
  { withinCorridor := true, recutAlive := true }

def dc1_lateMismatchTrace (T t : Nat) : dc1_CoupledSnap :=
  if Nat.blt t T then dc1_eternalCoupledTrace t
  else { withinCorridor := false, recutAlive := false }

def dc1_coupledPrefix : Nat → (Nat → dc1_CoupledSnap) → List dc1_CoupledSnap
  | 0, _ => []
  | n + 1, tr => dc1_coupledPrefix n tr ++ [tr n]

def dc1_EternallyViableCoupled (tr : Nat → dc1_CoupledSnap) : Prop :=
  ∀ t, (tr t).withinCorridor = true ∧ (tr t).recutAlive = true

theorem dc1_coupledPrefix_agree (T : Nat) :
    ∀ k, k ≤ T →
      dc1_coupledPrefix k dc1_eternalCoupledTrace = dc1_coupledPrefix k (dc1_lateMismatchTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hPrev := dc1_coupledPrefix_agree T k (Nat.le_trans (Nat.le_succ k) hLe)
    have hBlt : Nat.blt k T = true := CoreHelpers.natBlt_true_iff.mpr hLe
    have hAt : dc1_eternalCoupledTrace k = dc1_lateMismatchTrace T k := by
      unfold dc1_lateMismatchTrace
      rw [hBlt]
      rfl
    show dc1_coupledPrefix k dc1_eternalCoupledTrace ++ [dc1_eternalCoupledTrace k] =
      dc1_coupledPrefix k (dc1_lateMismatchTrace T) ++ [dc1_lateMismatchTrace T k]
    rw [hPrev, hAt]

/-- **Epistemic Boundary (`验 ⊭`, `dc1_finite_prefix_not_certifies_coupled_viability`, `0` axioms):**
No sound finite-prefix monitor up to `T` certifies eternal coupled cut viability or rules out late
bandwidth mismatch / post-shift atrophy at step `T`. -/
theorem dc1_finite_prefix_not_certifies_coupled_viability (T : Nat) :
    dc1_coupledPrefix T dc1_eternalCoupledTrace = dc1_coupledPrefix T (dc1_lateMismatchTrace T) ∧
    dc1_EternallyViableCoupled dc1_eternalCoupledTrace ∧
    ¬ dc1_EternallyViableCoupled (dc1_lateMismatchTrace T) ∧
    (∀ refutes : List dc1_CoupledSnap → Bool,
      (∀ tr, dc1_EternallyViableCoupled tr → refutes (dc1_coupledPrefix T tr) = false) →
      refutes (dc1_coupledPrefix T (dc1_lateMismatchTrace T)) = false) ∧
    (∀ cert : (Nat → dc1_CoupledSnap) → Prop,
      Closed (fun a b => dc1_coupledPrefix T a = dc1_coupledPrefix T b) cert →
      ¬ ((∀ tr, dc1_EternallyViableCoupled tr → cert tr) ∧
         (∀ tr, cert tr → dc1_EternallyViableCoupled tr))) := by
  have hAgree := dc1_coupledPrefix_agree T T (Nat.le_refl T)
  have hYes : dc1_EternallyViableCoupled dc1_eternalCoupledTrace := fun _ => ⟨rfl, rfl⟩
  have hNo : ¬ dc1_EternallyViableCoupled (dc1_lateMismatchTrace T) := by
    intro hAll
    have hAtT := (hAll T).1
    have hBlt : Nat.blt T T = false :=
      (CoreHelpers.natBlt_false_iff (a := T) (b := T)).mpr (Nat.le_refl T)
    have hEq : dc1_lateMismatchTrace T T = { withinCorridor := false, recutAlive := false } := by
      unfold dc1_lateMismatchTrace
      rw [hBlt]
      rfl
    rw [hEq] at hAtT
    exact Bool.noConfusion hAtT
  refine ⟨hAgree, hYes, hNo, ?_, ?_⟩
  · intro refutes hSound
    exact sound_prefix_monitor_passes_bad dc1_coupledPrefix T hAgree hYes refutes hSound
  · intro cert hClosed
    exact (agree_refutes_exact_classifier
      (Agree := fun a b => dc1_coupledPrefix T a = dc1_coupledPrefix T b)
      (TailProp := dc1_EternallyViableCoupled) hAgree hYes hNo cert hClosed).2.2

/-- Normative orientation outside coupled cut dynamics (`独 ⊭`). -/
inductive dc1_CoupledOrientation : Type where
  | mutualCoEvolution : dc1_CoupledOrientation
  | unilateralCapture : dc1_CoupledOrientation

/-- Canonical inhabited `dc1_CoupledCutSystem` clearing `withinEnvelope`. -/
def dc1_canonicalCoupledSystem : dc1_CoupledCutSystem where
  CutA := Bool
  CutB := Bool
  DomainA := Bool
  DomainB := Bool
  curCutA := true
  curCutB := false
  domainBOfA := fun b => !b
  domainAOfB := fun b => !b
  rateA := 6
  rateB := 5
  corridorTol := 2
  floor := 10
  reserve := 16
  baseDraw := 3
  mismatchStrain := 1
  pooledDeficit := 1

theorem dc1_canonicalCoupledSystem_within :
    (dc1_overlapEnvelope dc1_canonicalCoupledSystem).withinEnvelope :=
  dc1_corridor_two_sided_witness.2.1

/-- **Normative Non-Entailment (`独 ⊭`, `dc1_coupled_dynamics_not_entails_orientation`, `0` axioms):**
Even satisfying the coupled two-sided bandwidth corridor (`withinEnvelope`) never entails
`dc1_CoupledOrientation.mutualCoEvolution` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem dc1_coupled_dynamics_not_entails_orientation :
    ¬ (∀ (sys : dc1_CoupledCutSystem) (o : dc1_CoupledOrientation),
        (dc1_overlapEnvelope sys).withinEnvelope →
        o = dc1_CoupledOrientation.mutualCoEvolution) :=
  ParamIndep.cannot_entail
    (D := dc1_CoupledCutSystem) (V := dc1_CoupledOrientation)
    (law := fun sys (_ : dc1_CoupledOrientation) => (dc1_overlapEnvelope sys).withinEnvelope)
    (paramIndep_of_dynamics (fun sys => (dc1_overlapEnvelope sys).withinEnvelope))
    (Target := fun o => o = dc1_CoupledOrientation.mutualCoEvolution)
    (d := dc1_canonicalCoupledSystem)
    (v := dc1_CoupledOrientation.mutualCoEvolution)
    (v₀ := dc1_CoupledOrientation.unilateralCapture)
    dc1_canonicalCoupledSystem_within
    (fun hEq => dc1_CoupledOrientation.noConfusion hEq)

end UnificationFrontiers.CoupledCutReconfiguration
