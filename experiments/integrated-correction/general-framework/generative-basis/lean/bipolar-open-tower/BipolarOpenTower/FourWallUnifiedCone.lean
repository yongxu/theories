import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.DeadlineCore

/-!
# Four-Wall Unified Viability Cone (`BipolarOpenTower.FourWall`)

AI-written (Row BOT1, 7 December 2026). Pure `0`-axiom, `Init`-only L1/L3 module
depending only on precompiled `0`-axiom `Becoming` modules (zero `Mathlib`, zero `propext`,
zero `Classical.choice`, zero `Quot.sound`, zero `sorry`).

Unifies the four viability walls over `Nat` in `FourWallEnvelope`:
1. Coarse-quotient worst draw `coarseDraw`;
2. Fine-interface upkeep draw `ifaceDraw`;
3. Cadence/turnaround lag draw `lagSteps * lagRate`, joined to `Becoming.CutAt` in
   `Becoming.DeadlineCore` (`lag_window_fits_cutAt`, `lag_turnaround_fits_cutAt`,
   `lag_late_turnaround_breaches_cutAt`);
4. Pooled net external draw `pooledDeficit`, joined to `Becoming.Kernel.DissipativeOpen.Network.pooled_le`
   (`network_pooled_step_bound`, `network_pooled_preserves_headroom`).

Proves the mother biconditional `unified_four_wall_headroom_iff`, eternal `Modal.Gfp` invariance
(`unified_four_wall_certifies_gfp`, `dissipative_four_wall_certifies_gfp`), and four surgical
single-wall breach witnesses (`breach_coarse_wall_only`, `breach_interface_wall_only`,
`breach_lag_wall_only`, `breach_pooled_wall_only`) where each concrete `Nat` configuration fits
the other three walls inside `reserve - floor` yet breaches the unified envelope due to the named
single wall.

Not proved and outside the scope of this formalism: empirical calibration of the four wall draws
on physical, biological, or AI substrates, or normative selection among feasible reserve envelopes.
-/

namespace BipolarOpenTower.FourWall

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen

universe u v w z q

/-! ## 1. Four-Wall Envelope and Unified Mother Inequality -/

/-- Unified four-wall viability envelope over `Nat` (coarse-quotient draw, fine-interface upkeep,
cadence/turnaround lag draw `lagSteps * lagRate`, and pooled net external draw `pooledDeficit`)
against `reserve` and viability `floor`. -/
structure FourWallEnvelope where
  floor : Nat
  reserve : Nat
  coarseDraw : Nat
  ifaceDraw : Nat
  lagSteps : Nat
  lagRate : Nat
  pooledDeficit : Nat

/-- Cadence/turnaround lag draw `lagSteps * lagRate`. -/
def FourWallEnvelope.lagDraw (E : FourWallEnvelope) : Nat :=
  E.lagSteps * E.lagRate

/-- Combined four-wall draw `coarseDraw + ifaceDraw + lagSteps * lagRate + pooledDeficit`. -/
def FourWallEnvelope.totalDraw (E : FourWallEnvelope) : Nat :=
  E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit

/-- Available reserve headroom above `floor`. -/
def FourWallEnvelope.headroom (E : FourWallEnvelope) : Nat :=
  E.reserve - E.floor

/-- Unified four-wall inequality: `floor + coarseDraw + ifaceDraw + lagSteps * lagRate + pooledDeficit ≤ reserve`. -/
def FourWallEnvelope.withinEnvelope (E : FourWallEnvelope) : Prop :=
  E.floor + E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit ≤ E.reserve

/-- Post-draw remaining reserve after all four walls act. -/
def FourWallEnvelope.remainingReserve (E : FourWallEnvelope) : Nat :=
  E.reserve - E.totalDraw

theorem FourWallEnvelope.floor_add_totalDraw_eq (E : FourWallEnvelope) :
    E.floor + E.totalDraw =
      E.floor + E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit :=
  (Nat.add_assoc E.floor (E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate) E.pooledDeficit).symm.trans
    (congrArg (· + E.pooledDeficit)
      ((Nat.add_assoc E.floor (E.coarseDraw + E.ifaceDraw) (E.lagSteps * E.lagRate)).symm.trans
        (congrArg (· + E.lagSteps * E.lagRate)
          (Nat.add_assoc E.floor E.coarseDraw E.ifaceDraw).symm)))

theorem FourWallEnvelope.remainingReserve_eq_seq_sub (E : FourWallEnvelope) :
    E.reserve - E.coarseDraw - E.ifaceDraw - E.lagSteps * E.lagRate - E.pooledDeficit =
      E.remainingReserve :=
  (congrArg (· - E.pooledDeficit)
    ((congrArg (· - E.lagSteps * E.lagRate)
      (Naturals.sub_sub E.reserve E.coarseDraw E.ifaceDraw)).trans
      (Naturals.sub_sub E.reserve (E.coarseDraw + E.ifaceDraw) (E.lagSteps * E.lagRate)))).trans
    (Naturals.sub_sub E.reserve (E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate) E.pooledDeficit)

/-- Headroom biconditional valid for every `E.floor ≤ E.reserve`: `E.withinEnvelope ↔ E.totalDraw ≤ E.headroom`. -/
theorem unified_four_wall_totalDraw_le_headroom_iff (E : FourWallEnvelope)
    (hInit : E.floor ≤ E.reserve) :
    E.withinEnvelope ↔ E.totalDraw ≤ E.headroom :=
  ⟨fun hEnv =>
     Naturals.le_sub_of_add_le
       (Eq.subst (motive := fun t => t ≤ E.reserve) E.floor_add_totalDraw_eq.symm hEnv),
   fun hHead =>
     Eq.subst (motive := fun t => t ≤ E.reserve) E.floor_add_totalDraw_eq
       (Naturals.add_le_of_le_sub hInit hHead)⟩

/-- **Unified Four-Wall Mother Inequality (`unified_four_wall_headroom_iff`, `0` axioms):**
Under `0 < E.floor ≤ E.reserve`, `floor + coarseDraw + ifaceDraw + lagSteps * lagRate + pooledDeficit ≤ reserve`
holds iff remaining reserve after worst-case coarse loss, interface upkeep, turnaround lag, and
pooled external draw stays at or above `floor`. -/
theorem unified_four_wall_headroom_iff (E : FourWallEnvelope)
    (hPosFloor : 0 < E.floor) (hInit : E.floor ≤ E.reserve) :
    E.floor + E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit ≤ E.reserve ↔
      E.floor ≤ E.reserve - E.coarseDraw - E.ifaceDraw - E.lagSteps * E.lagRate - E.pooledDeficit :=
  ⟨fun hEnv =>
     Eq.subst (motive := fun r => E.floor ≤ r) E.remainingReserve_eq_seq_sub.symm
       ((reserve_margin_viable_iff hPosFloor hInit).mpr
         ((unified_four_wall_totalDraw_le_headroom_iff E hInit).mp hEnv)),
   fun hPost =>
     (unified_four_wall_totalDraw_le_headroom_iff E hInit).mpr
       ((reserve_margin_viable_iff hPosFloor hInit).mp
         (Eq.subst (motive := fun r => E.floor ≤ r) E.remainingReserve_eq_seq_sub hPost))⟩

/-! ## 2. Deadline `CutAt` Link for Turnaround Lag -/

/-- Lag-indexed reserve viability at `k` turnaround steps. -/
def lagReserveViable (E : FourWallEnvelope) (k : Nat) : Prop :=
  E.floor ≤ E.reserve - E.coarseDraw - E.ifaceDraw - k * E.lagRate - E.pooledDeficit

theorem lagReserveViable_antitone (E : FourWallEnvelope) :
    AntitoneNat (lagReserveViable E) := by
  intro m n hLe hViable
  have hMul : m * E.lagRate ≤ n * E.lagRate := Nat.mul_le_mul_right E.lagRate hLe
  have hSubLag :
      E.reserve - E.coarseDraw - E.ifaceDraw - n * E.lagRate ≤
        E.reserve - E.coarseDraw - E.ifaceDraw - m * E.lagRate :=
    Naturals.sub_antitone (E.reserve - E.coarseDraw - E.ifaceDraw) hMul
  have hSubDiff :
      E.reserve - E.coarseDraw - E.ifaceDraw - n * E.lagRate - E.pooledDeficit ≤
        E.reserve - E.coarseDraw - E.ifaceDraw - m * E.lagRate - E.pooledDeficit :=
    Naturals.sub_le_of_le_add
      (Nat.le_trans hSubLag (CoreHelpers.le_add_sub_self_nat _ E.pooledDeficit))
  exact Nat.le_trans hViable hSubDiff

/-- **Lag Window Fits `CutAt` (`lag_window_fits_cutAt`, `0` axioms):**
For any deadline cut `cut : CutAt (lagReserveViable E) N`, the unified four-wall envelope holds
iff `E.lagSteps < N`. -/
theorem lag_window_fits_cutAt (E : FourWallEnvelope)
    (hPosFloor : 0 < E.floor) (hInit : E.floor ≤ E.reserve)
    {N : Nat} (cut : CutAt (lagReserveViable E) N) :
    E.withinEnvelope ↔ E.lagSteps < N :=
  (unified_four_wall_headroom_iff E hPosFloor hInit).trans
    (cut.iff_lt (lagReserveViable_antitone E))

/-- Turnaround delay decomposition `E.lagSteps = t + δ`: the envelope holds iff `t + δ < N`. -/
theorem lag_turnaround_fits_cutAt (E : FourWallEnvelope)
    (hPosFloor : 0 < E.floor) (hInit : E.floor ≤ E.reserve)
    {N t δ : Nat} (cut : CutAt (lagReserveViable E) N) (hSteps : E.lagSteps = t + δ) :
    E.withinEnvelope ↔ t + δ < N :=
  have hLag : lagReserveViable E E.lagSteps ↔ lagReserveViable E (t + δ) :=
    Eq.subst (motive := fun k => lagReserveViable E E.lagSteps ↔ lagReserveViable E k) hSteps Iff.rfl
  (unified_four_wall_headroom_iff E hPosFloor hInit).trans
    (hLag.trans (cut.turn_in_time_iff (lagReserveViable_antitone E) t δ))

/-- Late turnaround (`N ≤ t + δ`) breaks the unified four-wall envelope via `CutAt.late_turn_fails`. -/
theorem lag_late_turnaround_breaches_cutAt (E : FourWallEnvelope)
    (hPosFloor : 0 < E.floor) (hInit : E.floor ≤ E.reserve)
    {N t δ : Nat} (cut : CutAt (lagReserveViable E) N)
    (hSteps : E.lagSteps = t + δ) (hLate : N ≤ t + δ) :
    ¬ E.withinEnvelope :=
  fun hEnv =>
    cut.late_turn_fails (lagReserveViable_antitone E) hLate
      (Eq.subst (motive := fun k => lagReserveViable E k) hSteps
        ((unified_four_wall_headroom_iff E hPosFloor hInit).mp hEnv))

/-! ## 3. Pooled External Draw Link to `Network.pooled_le` -/

/-- **Network Pooled Step Bound (`network_pooled_step_bound`, `0` axioms):**
Directly joins `Becoming.Kernel.DissipativeOpen.Network.pooled_le`: when a joint step's pooled
`inRate` exceeds its pooled `outRate` by at most `deficitCap`, post-step pooled storage increases
by at most `deficitCap`. -/
theorem network_pooled_step_bound {ι : Type q} {X : Type v} {U : Type w}
    (net : Network Nat natOrderedScale ι X U)
    {x x' : X} {u : U} (hStep : net.step x u x') (deficitCap : Nat)
    (hDeficit : natOrderedScale.sum net.nodes (fun j => net.inRate j x u) ≤
      natOrderedScale.sum net.nodes (fun j => net.outRate j x u) + deficitCap) :
    natOrderedScale.sum net.nodes (fun j => net.storage j x') ≤
      natOrderedScale.sum net.nodes (fun j => net.storage j x) + deficitCap := by
  have hPool := net.pooled_le natOrderedScale_interchange hStep
  have hRhs :
      natOrderedScale.sum net.nodes (fun j => net.storage j x) +
          natOrderedScale.sum net.nodes (fun j => net.inRate j x u) ≤
        natOrderedScale.sum net.nodes (fun j => net.storage j x) + deficitCap +
          natOrderedScale.sum net.nodes (fun j => net.outRate j x u) :=
    Nat.le_trans (Nat.add_le_add_left hDeficit _)
      (Nat.le_of_eq ((Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm _ _ _)))
  exact le_of_add_le_add_right _ (Nat.le_trans hPool hRhs)

/-- When prior pooled storage plus all four walls fits inside `E.headroom` and the network step's
net external deficit is bounded by `E.pooledDeficit`, post-step pooled storage plus the remaining
three walls still fits inside `E.headroom`. -/
theorem network_pooled_preserves_headroom {ι : Type q} {X : Type v} {U : Type w}
    (net : Network Nat natOrderedScale ι X U) (E : FourWallEnvelope)
    {x x' : X} {u : U} (hStep : net.step x u x')
    (hDeficit : natOrderedScale.sum net.nodes (fun j => net.inRate j x u) ≤
      natOrderedScale.sum net.nodes (fun j => net.outRate j x u) + E.pooledDeficit)
    (hBefore :
      natOrderedScale.sum net.nodes (fun j => net.storage j x) +
        (E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate) + E.pooledDeficit ≤ E.headroom) :
    natOrderedScale.sum net.nodes (fun j => net.storage j x') +
      (E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate) ≤ E.headroom := by
  have hBound := network_pooled_step_bound net hStep E.pooledDeficit hDeficit
  have hAssoc :
      natOrderedScale.sum net.nodes (fun j => net.storage j x) + E.pooledDeficit +
          (E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate) =
        natOrderedScale.sum net.nodes (fun j => net.storage j x) +
          (E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate) + E.pooledDeficit :=
    Nat.add_right_comm _ _ _
  exact Nat.le_trans (Nat.add_le_add_right hBound _)
    (Nat.le_trans (Nat.le_of_eq hAssoc) hBefore)

/-! ## 4. Eternal `Modal.Gfp` Viability Certification -/

/-- **Unified Four-Wall `Modal.Gfp` Certificate (`unified_four_wall_certifies_gfp`, `0` axioms):**
Whenever stationary transitions preserve `withinEnvelope`, the sublevel `{x | (env x).withinEnvelope}`
is `Modal.Closed`, lies inside `Modal.Gfp`, and guarantees `(env x').floor ≤ (env x').remainingReserve`
along every finite `Generative.Trace`. -/
theorem unified_four_wall_certifies_gfp {X : Type v} {U : Type w}
    (P : Process X U) (env : X → FourWallEnvelope)
    (hPos : ∀ x, 0 < (env x).floor)
    (hInit : ∀ x, (env x).floor ≤ (env x).reserve)
    (hStationary : ∀ x u x', P.step x u x' → (env x).withinEnvelope → (env x').withinEnvelope) :
    Closed (procStepRel P) (fun x => (env x).withinEnvelope) ∧
    (∀ x, (env x).withinEnvelope →
      Gfp (guardBoxOp (procStepRel P) (fun z => (env z).floor ≤ (env z).remainingReserve)) x) ∧
    (∀ x x' as, (env x).withinEnvelope → Trace P x as x' →
      (env x').floor ≤ (env x').remainingReserve) := by
  have hClosed : Closed (procStepRel P) (fun x => (env x).withinEnvelope) :=
    fun x hx x' ⟨u, hStep⟩ => hStationary x u x' hStep hx
  have hSound : ∀ x, (env x).withinEnvelope → (env x).floor ≤ (env x).remainingReserve :=
    fun x hx =>
      Eq.subst
        (motive := fun r => (env x).floor ≤ r)
        (env x).remainingReserve_eq_seq_sub
        ((unified_four_wall_headroom_iff (env x) (hPos x) (hInit x)).mp hx)
  have hPost : PostFixed
      (guardBoxOp (procStepRel P) (fun z => (env z).floor ≤ (env z).remainingReserve))
      (fun x => (env x).withinEnvelope) :=
    (postFixed_guardBoxOp_iff (procStepRel P) _ _).mpr ⟨hSound, hClosed⟩
  exact ⟨hClosed,
    fun x hx => gfp_greatest hPost x hx,
    fun x x' as hx hTr =>
      (gfp_step_viability P (fun z => (env z).floor ≤ (env z).remainingReserve) x).mp
        (gfp_greatest hPost x hx) x' ⟨as, hTr⟩⟩

/-- Specialization deriving stationarity directly from a neutral `DiscreteDissipative` component
whose `storage` tracks `(env x).totalDraw` at fixed `floor` and `reserve`. -/
theorem dissipative_four_wall_certifies_gfp {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    (Allowed : X → U → Prop) (floor reserve : Nat) (env : X → FourWallEnvelope)
    (hPos : 0 < floor) (hInit : floor ≤ reserve)
    (hFloor : ∀ x, (env x).floor = floor)
    (hReserve : ∀ x, (env x).reserve = reserve)
    (hStorage : ∀ x, D.storage x = (env x).totalDraw)
    (hNeutral : ∀ x u, Allowed x u → D.inRate u (D.out x u) ≤ D.outRate u (D.out x u)) :
    Closed (D.allowedStepRel Allowed) (fun x => (env x).withinEnvelope) ∧
    (∀ x, (env x).withinEnvelope →
      Gfp (guardBoxOp (D.allowedStepRel Allowed)
        (fun z => (env z).floor ≤ (env z).remainingReserve)) x) ∧
    (∀ x x' us, (env x).withinEnvelope → Trace (D.toProcess Allowed) x us x' →
      (env x').floor ≤ (env x').remainingReserve) := by
  have hPosX : ∀ x, 0 < (env x).floor := fun x =>
    Eq.subst (motive := fun k => 0 < k) (hFloor x).symm hPos
  have hInitX : ∀ x, (env x).floor ≤ (env x).reserve := fun x =>
    Eq.subst (motive := fun r => (env x).floor ≤ r) (hReserve x).symm
      (Eq.subst (motive := fun f => f ≤ reserve) (hFloor x).symm hInit)
  have hHeadX : ∀ x, (env x).headroom = reserve - floor := fun x =>
    (congrArg (· - (env x).floor) (hReserve x)).trans (congrArg (reserve - ·) (hFloor x))
  have hStat : ∀ x u x', (D.toProcess Allowed).step x u x' →
      (env x).withinEnvelope → (env x').withinEnvelope := by
    intro x u x' hStep hEnv
    have hDrawLe : (env x).totalDraw ≤ reserve - floor :=
      Eq.subst (motive := fun h => (env x).totalDraw ≤ h) (hHeadX x)
        ((unified_four_wall_totalDraw_le_headroom_iff (env x) (hInitX x)).mp hEnv)
    have hDrop : D.storage x' ≤ D.storage x :=
      D.storage_step_le natOrderedScale_rightCancellative hNeutral hStep
    have hDrawLe' : (env x').totalDraw ≤ (env x').headroom :=
      Eq.subst (motive := fun h => (env x').totalDraw ≤ h) (hHeadX x').symm
        (Nat.le_trans
          (Eq.subst (motive := fun d => d ≤ D.storage x) (hStorage x') hDrop)
          (Nat.le_trans (Nat.le_of_eq (hStorage x)) hDrawLe))
    exact (unified_four_wall_totalDraw_le_headroom_iff (env x') (hInitX x')).mpr hDrawLe'
  exact unified_four_wall_certifies_gfp (D.toProcess Allowed) env hPosX hInitX hStat

/-! ## 5. Four Surgical Single-Wall Breach Witnesses -/

/-- Remaining three walls (interface, lag, pooled) together fit inside `E.headroom`. -/
def FourWallEnvelope.otherThanCoarseFits (E : FourWallEnvelope) : Prop :=
  E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit ≤ E.headroom

/-- Remaining three walls (coarse, lag, pooled) together fit inside `E.headroom`. -/
def FourWallEnvelope.otherThanIfaceFits (E : FourWallEnvelope) : Prop :=
  E.coarseDraw + E.lagSteps * E.lagRate + E.pooledDeficit ≤ E.headroom

/-- Remaining three walls (coarse, interface, pooled) together fit inside `E.headroom`. -/
def FourWallEnvelope.otherThanLagFits (E : FourWallEnvelope) : Prop :=
  E.coarseDraw + E.ifaceDraw + E.pooledDeficit ≤ E.headroom

/-- Remaining three walls (coarse, interface, lag) together fit inside `E.headroom`. -/
def FourWallEnvelope.otherThanPooledFits (E : FourWallEnvelope) : Prop :=
  E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate ≤ E.headroom

theorem otherThanCoarseFits_each_le {E : FourWallEnvelope} (h : E.otherThanCoarseFits) :
    E.ifaceDraw ≤ E.headroom ∧ E.lagDraw ≤ E.headroom ∧ E.pooledDeficit ≤ E.headroom :=
  ⟨Naturals.le_of_add_le_right (Naturals.le_of_add_le_right h),
   Naturals.le_of_add_le_left (Naturals.le_of_add_le_right h),
   Naturals.le_of_add_le_left h⟩

theorem otherThanIfaceFits_each_le {E : FourWallEnvelope} (h : E.otherThanIfaceFits) :
    E.coarseDraw ≤ E.headroom ∧ E.lagDraw ≤ E.headroom ∧ E.pooledDeficit ≤ E.headroom :=
  ⟨Naturals.le_of_add_le_right (Naturals.le_of_add_le_right h),
   Naturals.le_of_add_le_left (Naturals.le_of_add_le_right h),
   Naturals.le_of_add_le_left h⟩

theorem otherThanLagFits_each_le {E : FourWallEnvelope} (h : E.otherThanLagFits) :
    E.coarseDraw ≤ E.headroom ∧ E.ifaceDraw ≤ E.headroom ∧ E.pooledDeficit ≤ E.headroom :=
  ⟨Naturals.le_of_add_le_right (Naturals.le_of_add_le_right h),
   Naturals.le_of_add_le_left (Naturals.le_of_add_le_right h),
   Naturals.le_of_add_le_left h⟩

theorem otherThanPooledFits_each_le {E : FourWallEnvelope} (h : E.otherThanPooledFits) :
    E.coarseDraw ≤ E.headroom ∧ E.ifaceDraw ≤ E.headroom ∧ E.lagDraw ≤ E.headroom :=
  ⟨Naturals.le_of_add_le_right (Naturals.le_of_add_le_right h),
   Naturals.le_of_add_le_left (Naturals.le_of_add_le_right h),
   Naturals.le_of_add_le_left h⟩

theorem breach_from_headroom_exceeded (E : FourWallEnvelope)
    (hPos : 0 < E.floor) (hInit : E.floor ≤ E.reserve) (hExceed : E.headroom < E.totalDraw) :
    ¬ E.withinEnvelope ∧ E.remainingReserve < E.floor :=
  ⟨fun hEnv =>
     Nat.not_lt_of_ge ((unified_four_wall_totalDraw_le_headroom_iff E hInit).mp hEnv) hExceed,
   late_margin_breach hPos hInit hExceed⟩

/-- **Surgical Breach Witness 1 (`breach_coarse_wall_only`, `0` axioms):**
Concrete `Nat` envelope where interface + lag + pooled walls combined (and each individually) fit
inside `reserve - floor = 10`, yet adding `coarseDraw = 4` breaks the unified inequality. -/
theorem breach_coarse_wall_only :
    ∃ E : FourWallEnvelope,
      E.otherThanCoarseFits ∧ ¬ E.withinEnvelope ∧ E.remainingReserve < E.floor := by
  let E : FourWallEnvelope :=
    { floor := 10
      reserve := 20
      coarseDraw := 4
      ifaceDraw := 3
      lagSteps := 1
      lagRate := 2
      pooledDeficit := 2 }
  have hOther : E.otherThanCoarseFits := by
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))))))
  have hBr := breach_from_headroom_exceeded E
    (Nat.succ_pos 9) (Nat.le_add_right 10 10) (Nat.lt_succ_self 10)
  exact ⟨E, hOther, hBr.1, hBr.2⟩

/-- **Surgical Breach Witness 2 (`breach_interface_wall_only`, `0` axioms):**
Concrete `Nat` envelope where coarse + lag + pooled walls combined (and each individually) fit
inside `reserve - floor = 10`, yet adding `ifaceDraw = 4` breaks the unified inequality. -/
theorem breach_interface_wall_only :
    ∃ E : FourWallEnvelope,
      E.otherThanIfaceFits ∧ ¬ E.withinEnvelope ∧ E.remainingReserve < E.floor := by
  let E : FourWallEnvelope :=
    { floor := 10
      reserve := 20
      coarseDraw := 3
      ifaceDraw := 4
      lagSteps := 1
      lagRate := 2
      pooledDeficit := 2 }
  have hOther : E.otherThanIfaceFits := by
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))))))
  have hBr := breach_from_headroom_exceeded E
    (Nat.succ_pos 9) (Nat.le_add_right 10 10) (Nat.lt_succ_self 10)
  exact ⟨E, hOther, hBr.1, hBr.2⟩

/-- **Surgical Breach Witness 3 (`breach_lag_wall_only`, `0` axioms):**
Concrete `Nat` envelope where coarse + interface + pooled walls combined (and each individually) fit
inside `reserve - floor = 10`, yet adding `lagSteps * lagRate = 2 * 2 = 4` breaks the unified inequality. -/
theorem breach_lag_wall_only :
    ∃ E : FourWallEnvelope,
      E.otherThanLagFits ∧ ¬ E.withinEnvelope ∧ E.remainingReserve < E.floor := by
  let E : FourWallEnvelope :=
    { floor := 10
      reserve := 20
      coarseDraw := 3
      ifaceDraw := 2
      lagSteps := 2
      lagRate := 2
      pooledDeficit := 2 }
  have hOther : E.otherThanLagFits := by
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))))))
  have hBr := breach_from_headroom_exceeded E
    (Nat.succ_pos 9) (Nat.le_add_right 10 10) (Nat.lt_succ_self 10)
  exact ⟨E, hOther, hBr.1, hBr.2⟩

/-- **Surgical Breach Witness 4 (`breach_pooled_wall_only`, `0` axioms):**
Concrete `Nat` envelope where coarse + interface + lag walls combined (and each individually) fit
inside `reserve - floor = 10`, yet adding `pooledDeficit = 4` breaks the unified inequality. -/
theorem breach_pooled_wall_only :
    ∃ E : FourWallEnvelope,
      E.otherThanPooledFits ∧ ¬ E.withinEnvelope ∧ E.remainingReserve < E.floor := by
  let E : FourWallEnvelope :=
    { floor := 10
      reserve := 20
      coarseDraw := 3
      ifaceDraw := 2
      lagSteps := 1
      lagRate := 2
      pooledDeficit := 4 }
  have hOther : E.otherThanPooledFits := by
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))))))
  have hBr := breach_from_headroom_exceeded E
    (Nat.succ_pos 9) (Nat.le_add_right 10 10) (Nat.lt_succ_self 10)
  exact ⟨E, hOther, hBr.1, hBr.2⟩

end BipolarOpenTower.FourWall
