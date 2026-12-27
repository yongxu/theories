import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Handoff
import Dao.Core.Communication.AsyncInterleaving
import Dao.Alignment.Theory.DecentralizedCompat

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Asynchronous Decentralized Compatibility and Epoch-Fenced Local Contracts

**Main theorem.** `asyncCompatImpliesSyncDynamicRect`: when a barrier-synchronized plant is
embedded into the clock-free asynchronous carrier without stale in-flight races, asynchronous
rectangular compatibility recovers synchronous decentralized rectangular compatibility.
**Main theorem.** `syncRectCollapsesUnderAsyncRace`: on a concrete two-agent leased-load plant
with capacity three, synchronous lockstep rounds preserve non-trivial interior freedom rights
for both agents forever, while clock-free asynchronous interleaving with the same local load
permission family breaches the hard floor from a single-lease empty-buffer start.
**Main theorem.** `localEpochContractRestoresAsyncCompat`: equipping each agent with a purely
local epoch-fenced lease contract restores both hard-floor viability and non-trivial interior
freedom rights under arbitrary asynchronous delays, reorderings, and duplicate retries.
**Main theorem.** `staleEpochBreaksAsyncCompat`: dropping only the local epoch fence on the
same leased-load plant breaks the hard floor after a delayed duplicate grant arrives.
**Main theorem.** `staticPartitionVsAsyncEpochContract`: an optimal rigid static split needs no
messages or epoch checks and never races, yet permanently blocks a benign asymmetric burst that
the epoch-fenced contract safely permits after a two-step handoff overhead.
**Main theorem.** `asyncCrashObstructionForCoordinatedRights`: combines the three-agent
one-crash synchronous flood-set viability witness with deterministic asynchronous FLP
impossibility to separate delay/reordering restoration from the crash-fault coordination wall.

## Source -> Transformation -> Cost Ledger

- **Source (external / microscopic degrees of freedom):** per-agent local observation logs,
  asynchronous network scheduling (message delays, reorderings, duplicate retries), a monotone
  local epoch register paired with a local release-load guard, and the explicit crash-fault
  model imported from `AsyncInterleaving`.
- **Transformation:** `AsyncDynamicRectCompat` lifts local-log-indexed permission families
  (`AsyncLocalPerm`) and witness policies over `AsyncMultiAgentPlant` to a coinductive
  greatest fixed point. `localEpochContractRestoresAsyncCompat` proves safety via an external
  proof-only invariant connecting the unique token epoch to all in-flight packets; no agent
  inspects global state or queries a central sovereign.
- **Cost:** restoring dynamic burst sharing under asynchrony requires (1) a monotone local
  epoch register and stale-packet drop check (`LocalLeaseContract.acceptPkt`), (2) dropping load
  before releasing the lease (`LocalLeaseContract.canRelease`), and (3) explicit handoff latency
  (at least two handoff steps and non-empty in-flight traffic before the quiet peer can execute
  `heavy`).
  Omitting the epoch fence collapses safety (`staleEpochBreaksAsyncCompat`); adding crash
  faults hits the deterministic asynchronous consensus wall
  (`asyncCrashObstructionForCoordinatedRights`).

## Honest Scope

All results are discrete and deterministic-local-rule inside the Lean models below:
1. `localEpochContractRestoresAsyncCompat` handles arbitrary message delays, reorderings, and
   duplicate retries among **live** agents who follow the local contract. It does NOT tolerate
   Byzantine equivocation, forged epochs, or unbounded crash-tolerant consensus.
2. In `asyncCrashObstructionForCoordinatedRights`, the general impossibility holds for all
   `n >= 2` with one crash fault, where `n = 2` lies in the partition regime (`n <= 2f`).
   The non-vacuous FLP bivalence separation against synchronous solvability uses `n = 3, f = 1`
   with the two-round synchronous flood-set protocol from `AsyncInterleaving`.
3. `AsyncDynamicRectCompat` quantifies over a fixed local-log permission family and witness
   policy supplied outside `Gfp`; it does not derive how agents originally discover the lease
   protocol or synchronize physical wall clocks.
-/

namespace Dao.Alignment.Theory.AsyncDecentralizedCompat

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Core.Communication.AsyncInterleaving
open Dao.Alignment.Theory.DecentralizedCompat

universe u v w x y z

/-! ## 1. Clock-Free Asynchronous Plant with Interior Freedom Rights -/

section AsyncCompat

/-- Per-agent local permission family depending strictly on agent `i`'s own local observation
log `List (LocObs i)` — never on global `AsyncPlantState`, peer registers, or `inFlight`. -/
abbrev AsyncLocalPerm (I : Type u) (LocObs : I → Type y) (LocAct : I → Type x) :=
  ∀ i : I, List (LocObs i) → LocAct i → Prop

/-- A clock-free asynchronous multi-agent plant equipped with a hard floor `floor` and
required local-log-indexed interior freedom rights `rights`. -/
structure AsyncCompatPlant (I : Type u) (LocS : I → Type v) (LocAct : I → Type x)
    (LocObs : I → Type y) (Msg : Type w) where
  plant : AsyncMultiAgentPlant I LocS LocAct LocObs Msg
  floor : AsyncPlantState I LocS LocObs Msg → Prop
  rights : AsyncLocalPerm I LocObs LocAct

/-- Asynchronous process whose local steps are gated purely by `Perm i (s.log i) a`.
Network `send` and `deliver` steps remain completely unconstrained by `Perm`. -/
def AsyncCompatPlant.gatedProcess {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y} {Msg : Type w}
    (AP : AsyncCompatPlant I LocS LocAct LocObs Msg)
    (Perm : AsyncLocalPerm I LocObs LocAct) :
    Process (AsyncPlantState I LocS LocObs Msg) (AsyncPlantAct I LocAct Msg) where
  step s act t :=
    match act with
    | .localStep i a =>
      Perm i (s.log i) a ∧ AP.plant.process.step s (.localStep i a) t
    | .send i j m =>
      AP.plant.process.step s (.send i j m) t
    | .deliver pkt =>
      AP.plant.process.step s (.deliver pkt) t

/-- Inclusion of required interior freedom rights inside the local permission family. -/
def AsyncPermAllowsRights {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y} {Msg : Type w}
    (AP : AsyncCompatPlant I LocS LocAct LocObs Msg)
    (Perm : AsyncLocalPerm I LocObs LocAct) : Prop :=
  ∀ i h a, AP.rights i h a → Perm i h a

/-- Constructive local policy living inside `Perm` (supplies nonblocking witness without choice). -/
def AsyncPolicyInPerm {I : Type u} {LocObs : I → Type y} {LocAct : I → Type x}
    (pi : LocalPolicy I LocObs LocAct) (Perm : AsyncLocalPerm I LocObs LocAct) : Prop :=
  ∀ i h, Perm i h (pi i h)

/-- Step operator for asynchronous dynamic rectangular compatibility:
holds when `AP.floor s`, every locally permitted action is locally executable from `s`,
and every permitted asynchronous transition (local step, send, or deliver) preserves `Z`. -/
def asyncRectOp {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y} {Msg : Type w}
    (AP : AsyncCompatPlant I LocS LocAct LocObs Msg)
    (Perm : AsyncLocalPerm I LocObs LocAct)
    (Z : AsyncPlantState I LocS LocObs Msg → Prop)
    (s : AsyncPlantState I LocS LocObs Msg) : Prop :=
  AP.floor s ∧
  (∀ i a, Perm i (s.log i) a → ∃ v, AP.plant.localRel i (s.loc i) a v) ∧
  (∀ act t, (AP.gatedProcess Perm).step s act t → Z t)

theorem asyncRectOpMono {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y} {Msg : Type w}
    (AP : AsyncCompatPlant I LocS LocAct LocObs Msg)
    (Perm : AsyncLocalPerm I LocObs LocAct) :
    MonotoneOp (asyncRectOp AP Perm) :=
  fun _ _ hSub _ ⟨hFl, hEn, hStep⟩ => ⟨hFl, hEn, fun act t ht => hSub t (hStep act t ht)⟩

/-- Clock-free asynchronous dynamic rectangular compatibility (`W_R^async`):
fixes a local-log permission family `Perm` and a constructive witness policy `pi` inside `Perm`
covering all required rights `AP.rights`, sustaining a `Gfp` invariant of `asyncRectOp`. -/
def AsyncDynamicRectCompat {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y} {Msg : Type w}
    (AP : AsyncCompatPlant I LocS LocAct LocObs Msg)
    (s₀ : AsyncPlantState I LocS LocObs Msg) : Prop :=
  ∃ (Perm : AsyncLocalPerm I LocObs LocAct) (pi : LocalPolicy I LocObs LocAct),
    AsyncPolicyInPerm pi Perm ∧
    AsyncPermAllowsRights AP Perm ∧
    Gfp (asyncRectOp AP Perm) s₀

/-- Every `AsyncDynamicRectCompat` witness yields a genuine `ViabilityKernel` for `AP.floor`
under all arbitrary asynchronous interleavings of `AP.gatedProcess Perm`. -/
theorem asyncDynamicRectImpliesViability {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y} {Msg : Type w}
    (AP : AsyncCompatPlant I LocS LocAct LocObs Msg)
    {s₀ : AsyncPlantState I LocS LocObs Msg}
    (hAsync : AsyncDynamicRectCompat AP s₀) :
    ∃ (Perm : AsyncLocalPerm I LocObs LocAct) (pi : LocalPolicy I LocObs LocAct),
      AsyncPolicyInPerm pi Perm ∧
      AsyncPermAllowsRights AP Perm ∧
      ViabilityKernel (AP.gatedProcess Perm) AP.floor s₀ := by
  obtain ⟨Perm, pi, hIn, hR, hGfp⟩ := hAsync
  refine ⟨Perm, pi, hIn, hR, fun t ⟨ws, hTr⟩ => ?_⟩
  have hStepGfp : ∀ {u v : AsyncPlantState I LocS LocObs Msg}
      {as : List (AsyncPlantAct I LocAct Msg)},
      Trace (AP.gatedProcess Perm) u as v →
      Gfp (asyncRectOp AP Perm) u →
      Gfp (asyncRectOp AP Perm) v := by
    intro u v as hT
    induction hT with
    | nil _ => exact id
    | cons hSt _ ih =>
      intro hGu
      exact ih ((gfpPostfixed (asyncRectOpMono AP Perm) _ hGu).2.2 _ _ hSt)
  exact (gfpPostfixed (asyncRectOpMono AP Perm) t (hStepGfp hTr hGfp)).1

/-- Convert a `SyncBarrierPlant` (over `agents` with no duplicate entries) into a synchronous
`MultiAgentPlant` with joint state `∀ i, LocS i` and full public observation. -/
def syncBarrierToMultiAgent {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y}
    (S : SyncBarrierPlant I LocS LocAct LocObs)
    (i₀ : I) (act₀ : ∀ i, LocAct i)
    (fl : (∀ i, LocS i) → Prop) :
    MultiAgentPlant (∀ i, LocS i) I LocAct LocObs (∀ i, LocObs i) where
  agentWitness := i₀
  actWitness := act₀
  floor := fl
  on s a := ∃ t : ∀ i, LocS i, ∀ i, S.step i (s i) (a i) (t i)
  step s a t := ∀ i, S.step i (s i) (a i) (t i)
  onSerial _ _ h := h
  onExt _ _ _ hExt := fun ⟨t, ht⟩ => ⟨t, fun i => (hExt i) ▸ ht i⟩
  stepExt _ _ _ _ hExt hSt i := (hExt i) ▸ hSt i
  obs i s := S.obs i (s i)
  pubObs s i := S.obs i (s i)

/-- Convert a synchronous `TrackedState` into an empty-buffer `AsyncPlantState`. -/
def syncTrackedToAsync {I : Type u} {LocS : I → Type v} {LocObs : I → Type y} {PubObs : Type z}
    (ts : TrackedState (∀ i, LocS i) I LocObs PubObs) :
    AsyncPlantState I LocS LocObs PEmpty.{1} where
  loc := ts.cur
  log := ts.hist
  inFlight := []

/-- Lift an `AsyncCompatPlant` floor back to a synchronous `∀ i, LocS i` floor via empty buffer
and arbitrary logs (used when floor depends only on local states). -/
def barrierAsyncFloorLift {I : Type u} {LocS : I → Type v} {LocObs : I → Type y}
    (fl : (∀ i, LocS i) → Prop) :
    AsyncPlantState I LocS LocObs PEmpty.{1} → Prop :=
  fun s => fl s.loc

/-- Wrap a `SyncBarrierPlant` as an `AsyncCompatPlant` with state-only floor `fl` and rights `R`. -/
def syncBarrierToAsyncCompat {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y}
    (S : SyncBarrierPlant I LocS LocAct LocObs)
    (fl : (∀ i, LocS i) → Prop)
    (R : AsyncLocalPerm I LocObs LocAct) :
    AsyncCompatPlant I LocS LocAct LocObs PEmpty.{1} where
  plant := S.toAsyncPlant
  floor := barrierAsyncFloorLift fl
  rights := R

private def updDep {I : Type u} {F : I → Type v} [DecidableEq I]
    (f : ∀ i, F i) (i : I) (v : F i) : ∀ k, F k :=
  fun k => if h : k = i then h ▸ v else f k

private theorem updDepSelf {I : Type u} {F : I → Type v} [DecidableEq I]
    (f : ∀ i, F i) (i : I) (v : F i) : updDep f i v i = v := by
  unfold updDep; rw [dif_pos rfl]

private theorem updDepNe {I : Type u} {F : I → Type v} [DecidableEq I]
    (f : ∀ i, F i) {i k : I} (hNe : k ≠ i) (v : F i) : updDep f i v k = f k := by
  unfold updDep; rw [dif_neg hNe]

/-- Constructive finite choice over a `List I` with no classical axioms. -/
private theorem finiteListChoice {I : Type u} {F : I → Type v} [DecidableEq I]
    {P : ∀ i, F i → Prop} (base : ∀ i, F i) :
    ∀ (l : List I), (∀ i, i ∈ l → ∃ v, P i v) →
      ∃ g : ∀ i, F i, ∀ i, i ∈ l → P i (g i)
  | [], _ => ⟨base, fun _ h => nomatch h⟩
  | i :: rest, hAll => by
    obtain ⟨v, hv⟩ := hAll i (.head _)
    obtain ⟨g, hg⟩ := finiteListChoice base rest (fun j hj => hAll j (.tail _ hj))
    refine ⟨updDep g i v, fun j hj => ?_⟩
    cases hj with
    | head => rw [updDepSelf]; exact hv
    | tail _ hRest =>
      cases decEq j i with
      | isTrue hEq => subst hEq; rw [updDepSelf]; exact hv
      | isFalse hNe => rw [updDepNe g hNe]; exact hg j hRest

/-- Unanimous cell-level lifting of local-log interior freedom rights `R`. -/
def asyncRightsToCellRights {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y} {PubObs : Type z}
    (R : AsyncLocalPerm I LocObs LocAct) :
    Range (TrackedState (∀ i, LocS i) I LocObs PubObs) → (∀ i, LocAct i) → Prop :=
  fun X a => ∀ ts, X.mem ts → ∀ i, R i (ts.hist i) (a i)

/-- Every `AsyncStateEq` step preserves `Gfp (asyncRectOp AP Perm)` when `AP.floor` respects
`AsyncStateEq`. -/
private theorem asyncGfpOfStateEq {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y} {Msg : Type w} [DecidableEq I]
    (AP : AsyncCompatPlant I LocS LocAct LocObs Msg)
    (Perm : AsyncLocalPerm I LocObs LocAct)
    (hExt : ∀ u v, AsyncStateEq u v → AP.floor u → AP.floor v)
    {s₁ s₂ : AsyncPlantState I LocS LocObs Msg}
    (hEq : AsyncStateEq s₁ s₂)
    (hG : Gfp (asyncRectOp AP Perm) s₁) :
    Gfp (asyncRectOp AP Perm) s₂ := by
  let K : AsyncPlantState I LocS LocObs Msg → Prop :=
    fun v => ∃ u, AsyncStateEq u v ∧ Gfp (asyncRectOp AP Perm) u
  refine gfpGreatest (K := K) (fun v ⟨u, hUV, hGu⟩ => ?_) s₂ ⟨s₁, hEq, hG⟩
  have hUnf := gfpPostfixed (asyncRectOpMono AP Perm) u hGu
  refine ⟨hExt u v hUV hUnf.1, ?_, fun act t hSt => ?_⟩
  · intro i a hPerm
    have hPerm' : Perm i (u.log i) a := by rw [(hUV.1 i).2]; exact hPerm
    obtain ⟨w, hw⟩ := hUnf.2.1 i a hPerm'
    exact ⟨w, by rw [← (hUV.1 i).1]; exact hw⟩
  · cases act with
    | localStep i a =>
      obtain ⟨hPerm, hLoc, hLog, hInf, hOth⟩ := hSt
      have hPerm' : Perm i (u.log i) a := by rw [(hUV.1 i).2]; exact hPerm
      let tU : AsyncPlantState I LocS LocObs Msg :=
        { loc := updDep u.loc i (t.loc i)
          log := updDep u.log i (t.log i)
          inFlight := u.inFlight }
      have hStepU : (AP.gatedProcess Perm).step u (.localStep i a) tU := by
        refine ⟨hPerm', ?_, ?_, rfl, ?_⟩
        · dsimp only [tU]; rw [updDepSelf, (hUV.1 i).1]; exact hLoc
        · dsimp only [tU]; rw [updDepSelf, updDepSelf, (hUV.1 i).2]; exact hLog
        · intro k hNe; dsimp only [tU]; exact ⟨updDepNe _ hNe _, updDepNe _ hNe _⟩
      have hEqT : AsyncStateEq tU t := by
        refine ⟨fun k => ?_, hUV.2.trans hInf.symm⟩
        cases decEq k i with
        | isTrue hk => subst hk; dsimp only [tU]; exact ⟨updDepSelf _ _ _, updDepSelf _ _ _⟩
        | isFalse hNe =>
          dsimp only [tU]; rw [updDepNe _ hNe _, updDepNe _ hNe _]
          exact ⟨(hUV.1 k).1.trans (hOth k hNe).1.symm, (hUV.1 k).2.trans (hOth k hNe).2.symm⟩
      exact ⟨tU, hEqT, hUnf.2.2 (.localStep i a) tU hStepU⟩
    | send i j m =>
      obtain ⟨hCan, hInf, hAll⟩ := hSt
      let tU : AsyncPlantState I LocS LocObs Msg :=
        { loc := u.loc, log := u.log, inFlight := ⟨i, j, m⟩ :: u.inFlight }
      have hStepU : (AP.gatedProcess Perm).step u (.send i j m) tU :=
        ⟨by rw [(hUV.1 i).1]; exact hCan, rfl, fun _ => ⟨rfl, rfl⟩⟩
      have hEqT : AsyncStateEq tU t :=
        ⟨fun k => ⟨(hUV.1 k).1.trans (hAll k).1.symm, (hUV.1 k).2.trans (hAll k).2.symm⟩,
         congrArg (⟨i, j, m⟩ :: ·) hUV.2 |>.trans hInf.symm⟩
      exact ⟨tU, hEqT, hUnf.2.2 (.send i j m) tU hStepU⟩
    | deliver pkt =>
      obtain ⟨hRem, hDel, hLog, hOth⟩ := hSt
      have hRemU : ListRemove pkt u.inFlight t.inFlight := by rw [hUV.2]; exact hRem
      let tU : AsyncPlantState I LocS LocObs Msg :=
        { loc := updDep u.loc pkt.dst (t.loc pkt.dst)
          log := updDep u.log pkt.dst (t.log pkt.dst)
          inFlight := t.inFlight }
      have hStepU : (AP.gatedProcess Perm).step u (.deliver pkt) tU := by
        refine ⟨hRemU, ?_, ?_, ?_⟩
        · dsimp only [tU]; rw [updDepSelf, (hUV.1 pkt.dst).1]; exact hDel
        · dsimp only [tU]; rw [updDepSelf, updDepSelf, (hUV.1 pkt.dst).2]; exact hLog
        · intro k hNe; dsimp only [tU]; exact ⟨updDepNe _ hNe _, updDepNe _ hNe _⟩
      have hEqT : AsyncStateEq tU t := by
        refine ⟨fun k => ?_, rfl⟩
        cases decEq k pkt.dst with
        | isTrue hk => subst hk; dsimp only [tU]; exact ⟨updDepSelf _ _ _, updDepSelf _ _ _⟩
        | isFalse hNe =>
          dsimp only [tU]; rw [updDepNe _ hNe _, updDepNe _ hNe _]
          exact ⟨(hUV.1 k).1.trans (hOth k hNe).1.symm, (hUV.1 k).2.trans (hOth k hNe).2.symm⟩
      exact ⟨tU, hEqT, hUnf.2.2 (.deliver pkt) tU hStepU⟩

/-- Serialized barrier macro-step preserves `Gfp (asyncRectOp AP Perm)` whenever every agent `i`
in `todo` holds `Perm i (cur.log i) (a i)` (since `todo.Nodup` leaves untouched logs unchanged
until agent `i` executes). -/
private theorem gatedBarrierStepGfp {I : Type u} {LocS : I → Type v} {LocAct : I → Type x}
    {LocObs : I → Type y} [DecidableEq I]
    (S : SyncBarrierPlant I LocS LocAct LocObs)
    (fl : (∀ i, LocS i) → Prop)
    (hFlExt : ∀ u v, (∀ i, u i = v i) → fl u → fl v)
    (R : AsyncLocalPerm I LocObs LocAct)
    (Perm : AsyncLocalPerm I LocObs LocAct)
    (a : ∀ i, LocAct i) (target : AsyncPlantState I LocS LocObs PEmpty.{1}) :
    ∀ (todo : List I) (cur : AsyncPlantState I LocS LocObs PEmpty.{1}),
      todo.Nodup →
      Gfp (asyncRectOp (syncBarrierToAsyncCompat S fl R) Perm) cur →
      cur.inFlight = target.inFlight →
      (∀ i, i ∈ todo →
        Perm i (cur.log i) (a i) ∧
        S.step i (cur.loc i) (a i) (target.loc i) ∧
        target.log i = S.obs i (target.loc i) :: cur.log i) →
      (∀ i, i ∉ todo → cur.loc i = target.loc i ∧ cur.log i = target.log i) →
      Gfp (asyncRectOp (syncBarrierToAsyncCompat S fl R) Perm) target
  | [], cur, _, hGcur, hInf, _, hOut =>
    asyncGfpOfStateEq (syncBarrierToAsyncCompat S fl R) Perm
      (fun u v hEq hF => hFlExt u.loc v.loc (fun i => (hEq.1 i).1) hF)
      ⟨fun i => hOut i (fun h => nomatch h), hInf⟩ hGcur
  | i :: rest, cur, hNd, hGcur, hInf, hIn, hOut => by
    cases hNd with
    | cons hNotIn hNdRest =>
      let mid : AsyncPlantState I LocS LocObs PEmpty.{1} :=
        { loc := updDep cur.loc i (target.loc i)
          log := updDep cur.log i (target.log i)
          inFlight := cur.inFlight }
      have hHead := hIn i (.head _)
      have hStepI : ((syncBarrierToAsyncCompat S fl R).gatedProcess Perm).step
          cur (.localStep i (a i)) mid := by
        refine ⟨hHead.1, ?_, ?_, rfl, ?_⟩
        · dsimp only [mid]; rw [updDepSelf]; exact hHead.2.1
        · dsimp only [mid]; rw [updDepSelf, updDepSelf]; exact hHead.2.2
        · intro k hNe; dsimp only [mid]; exact ⟨updDepNe _ hNe _, updDepNe _ hNe _⟩
      have hGmid := (gfpPostfixed (asyncRectOpMono _ Perm) cur hGcur).2.2 _ mid hStepI
      have hInRest : ∀ j, j ∈ rest →
          Perm j (mid.log j) (a j) ∧
          S.step j (mid.loc j) (a j) (target.loc j) ∧
          target.log j = S.obs j (target.loc j) :: mid.log j := by
        intro j hj
        have hNe : j ≠ i := fun hEq => hNotIn j hj hEq.symm
        dsimp only [mid]
        rw [updDepNe cur.loc hNe, updDepNe cur.log hNe]
        exact hIn j (.tail _ hj)
      have hOutRest : ∀ j, j ∉ rest → mid.loc j = target.loc j ∧ mid.log j = target.log j := by
        intro j hj
        cases decEq j i with
        | isTrue hEq =>
          subst hEq; dsimp only [mid]; exact ⟨updDepSelf _ _ _, updDepSelf _ _ _⟩
        | isFalse hNe =>
          dsimp only [mid]
          rw [updDepNe cur.loc hNe, updDepNe cur.log hNe]
          exact hOut j (fun hMem => by
            cases hMem with
            | head => exact hNe rfl
            | tail _ hr => exact hj hr)
      exact gatedBarrierStepGfp S fl hFlExt R Perm a target rest mid hNdRest hGmid hInf hInRest hOutRest

/-- **Barrier-Synchronous Recovery (`asyncCompatImpliesSyncDynamicRect`):**
Whenever a `SyncBarrierPlant` embedded into `AsyncCompatPlant` satisfies `AsyncDynamicRectCompat`
on `syncTrackedToAsync ts₀` (for a pointwise-extensional floor `fl`), the synchronous
`MultiAgentPlant` satisfies `DecentralizedCompat.DynamicRectCompat` on the singleton tracked cell
`{ts₀}`, preserving the exact same local permission family and interior freedom rights `R`. -/
theorem asyncCompatImpliesSyncDynamicRect
    {I : Type u} {LocS : I → Type v} {LocAct : I → Type x} {LocObs : I → Type y}
    [DecidableEq I]
    (S : SyncBarrierPlant I LocS LocAct LocObs)
    (i₀ : I) (act₀ : ∀ i, LocAct i)
    (fl : (∀ i, LocS i) → Prop)
    (hFlExt : ∀ u v, (∀ i, u i = v i) → fl u → fl v)
    (R : AsyncLocalPerm I LocObs LocAct)
    (ts₀ : TrackedState (∀ i, LocS i) I LocObs (∀ i, LocObs i))
    (hAsync : AsyncDynamicRectCompat (syncBarrierToAsyncCompat S fl R) (syncTrackedToAsync ts₀)) :
    DynamicRectCompat (syncBarrierToMultiAgent S i₀ act₀ fl) (asyncRightsToCellRights R)
      ⟨fun ts => ts = ts₀, ⟨ts₀, rfl⟩⟩ := by
  let plant := syncBarrierToMultiAgent S i₀ act₀ fl
  let AP := syncBarrierToAsyncCompat S fl R
  obtain ⟨Perm, pi, hInPerm, hAllowsR, hGfp0⟩ := hAsync
  let K : Range (TrackedState (∀ i, LocS i) I LocObs (∀ i, LocObs i)) → Prop :=
    fun X => ∀ ts, X.mem ts → Gfp (asyncRectOp AP Perm) (syncTrackedToAsync ts)
  have hStepPres : ∀ ts a t,
      Gfp (asyncRectOp AP Perm) (syncTrackedToAsync ts) →
      ProdLocalPerm Perm ts a →
      (∀ i, S.step i (ts.cur i) (a i) (t i)) →
      Gfp (asyncRectOp AP Perm) (syncTrackedToAsync (stepTracked plant ts t)) := by
    intro ts a t hGts hProd hSt
    exact gatedBarrierStepGfp S fl hFlExt R Perm a (syncTrackedToAsync (stepTracked plant ts t))
      S.agents (syncTrackedToAsync ts) S.agentsNodup hGts rfl
      (fun i _ => ⟨hProd i, hSt i, by
        change S.obs i (t i) :: ts.hist i = S.obs i (t i) :: ts.hist i
        rfl⟩)
      (fun i hNot => False.elim (hNot (S.agentsCover i)))
  have hOnOfProd : ∀ (ts : TrackedState (∀ i, LocS i) I LocObs (∀ i, LocObs i)) a,
      Gfp (asyncRectOp AP Perm) (syncTrackedToAsync ts) →
      ProdLocalPerm Perm ts a →
      plant.on ts.cur a := by
    intro ts a hGts hProd
    have hEn := (gfpPostfixed (asyncRectOpMono AP Perm) _ hGts).2.1
    exact finiteListChoice ts.cur S.agents (fun i _ => hEn i (a i) (hProd i)) |> fun ⟨g, hg⟩ =>
      ⟨g, fun i => hg i (S.agentsCover i)⟩
  refine ⟨Perm, pi, hInPerm, gfpGreatest (K := K) (fun X hKX => ?_) _ (fun ts h => h ▸ hGfp0)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ts hMem
    exact (gfpPostfixed (asyncRectOpMono AP Perm) _ (hKX ts hMem)).1
  · intro ts a hMem hProd
    exact hOnOfProd ts a (hKX ts hMem) hProd
  · intro a hRa ts hMem i
    exact hAllowsR i (ts.hist i) (a i) (hRa ts hMem i)
  · intro Y ⟨_, _, hYObs⟩ ts' hMem'
    obtain ⟨ts, a, hMem, hProd, hSt, hEq, _⟩ := (hYObs ts').mp hMem'
    rw [hEq]
    exact hStepPres ts a ts'.cur (hKX ts hMem) hProd hSt
  · intro σ hSig
    refine ⟨fun ts hMem => hOnOfProd ts (evalPolicy σ ts) (hKX ts hMem)
        (evalPolicyInProdPerm hSig ts),
      fun Y ⟨_, _, hYDN⟩ ts' hMem' => ?_⟩
    obtain ⟨ts, hMem, hSt, hEq, _⟩ := (hYDN ts').mp hMem'
    rw [hEq]
    exact hStepPres ts (evalPolicy σ ts) ts'.cur (hKX ts hMem) (evalPolicyInProdPerm hSig ts) hSt
  · intro a hAllProd
    refine ⟨fun ts hMem => hOnOfProd ts a (hKX ts hMem) (hAllProd ts hMem),
      fun Y ⟨_, _, hYObs⟩ ts' hMem' => ?_⟩
    obtain ⟨ts, hMem, ⟨hSt, hEq⟩, _⟩ := (hYObs ts').mp hMem'
    rw [hEq]
    exact hStepPres ts a ts'.cur (hKX ts hMem) (hAllProd ts hMem) hSt

/-- Direct reuse of `AsyncInterleaving.syncPlantEmbedsAsBarrierAsync`: asynchronous viability
on `S.toAsyncPlant` transfers backward to synchronous lockstep `ViabilityKernel`. -/
theorem asyncCompatImpliesSyncBarrierViable
    {I : Type u} {LocS : I → Type v} {LocAct : I → Type x} {LocObs : I → Type y}
    [DecidableEq I]
    (S : SyncBarrierPlant I LocS LocAct LocObs)
    (G : AsyncPlantState I LocS LocObs PEmpty.{1} → Prop)
    (hExt : ∀ u v, AsyncStateEq u v → G u → G v)
    (s₀ : AsyncPlantState I LocS LocObs PEmpty.{1})
    (hAsyncViab : ViabilityKernel S.toAsyncPlant.process G s₀) :
    ViabilityKernel S.syncProcess G s₀ :=
  (syncPlantEmbedsAsBarrierAsync S).2.2 G hExt s₀ hAsyncViab

end AsyncCompat

/-! ## 2. Two-Agent Leased-Load Plant: Sync Lockstep vs. Async Race Collapse -/

section LeasedLoad

/-- Three load levels for each agent sharing a capacity-3 resource: `idle` (0), `light` (1),
`heavy` (2). -/
inductive LoadLevel where
  | idle
  | light
  | heavy

def LoadLevel.val : LoadLevel → Nat
  | .idle => 0
  | .light => 1
  | .heavy => 2

theorem loadLevelNeIdleLight : LoadLevel.idle ≠ LoadLevel.light :=
  fun h => nomatch h

theorem loadLevelNeLightHeavy : LoadLevel.light ≠ LoadLevel.heavy :=
  fun h => nomatch h

/-- The exact shared local permission family: without the lease, an agent may choose `idle` (0)
or `light` (1); with the lease, it may choose `idle` (0), `light` (1), or `heavy` (2).
Notice every agent ALWAYS has at least two distinct admissible actions. -/
def leaseLoadPerm (hasLease : Bool) (d : LoadLevel) : Prop :=
  d.val ≤ if hasLease then 2 else 1

/-- Non-trivial interior freedom witness: `leaseLoadPerm false` admits both `idle` and `light`,
and `leaseLoadPerm true` additionally admits `heavy`. -/
theorem leaseLoadPermNontrivial :
    (leaseLoadPerm false .idle ∧ leaseLoadPerm false .light ∧ ¬ leaseLoadPerm false .heavy) ∧
    (leaseLoadPerm true .idle ∧ leaseLoadPerm true .light ∧ leaseLoadPerm true .heavy) :=
  ⟨⟨Nat.zero_le 1, Nat.le_refl 1, Nat.not_succ_le_self 1⟩,
   ⟨Nat.zero_le 2, Nat.le_succ 1, Nat.le_refl 2⟩⟩

/-! ### 2a. Synchronous Lockstep Plant (`DecentralizedCompat.DynamicRectCompat`) -/

/-- Synchronous state: `owner` uniquely holds the `heavy` lease (`false` = Agent 0,
`true` = Agent 1), and `(drawn0, drawn1)` records both agents' current load levels. -/
structure SyncLeaseState where
  owner : Bool
  drawn0 : Nat
  drawn1 : Nat

/-- Synchronous floor: joint load never exceeds the shared capacity `3`. -/
def SyncLeaseState.floor (s : SyncLeaseState) : Prop :=
  s.drawn0 + s.drawn1 ≤ 3

/-- Synchronous lockstep action for one agent: pick a load level, and optionally request a
round-boundary lease flip (safe only when picking `≤ 1`, i.e., `idle` or `light`). -/
structure SyncLeaseAct where
  load : LoadLevel
  yield : Bool

/-- Synchronous lockstep product plant: at each round, both agents execute simultaneously,
seeing the exact same atomic `owner` bit (`obs i s = (s.owner == i)`). If the current owner
requests `yield = true` (and chooses load `≤ 1`), `owner` flips atomically at round end. -/
def syncLeasePlant : MultiAgentPlant SyncLeaseState Bool (fun _ => SyncLeaseAct) (fun _ => Bool) Bool where
  agentWitness := false
  actWitness _ := ⟨.idle, false⟩
  floor := SyncLeaseState.floor
  on _ _ := True
  step s a t :=
    let nextOwner := if (a s.owner).yield && Nat.ble (a s.owner).load.val 1 then !s.owner else s.owner
    t = ⟨nextOwner, (a false).load.val, (a true).load.val⟩
  onSerial s a _ := ⟨⟨if (a s.owner).yield && Nat.ble (a s.owner).load.val 1 then !s.owner else s.owner,
    (a false).load.val, (a true).load.val⟩, rfl⟩
  onExt _ _ _ _ h := h
  stepExt s a b t hExt hSt := by
    have h0 := hExt false
    have h1 := hExt true
    have hOwn := hExt s.owner
    rw [h0, h1, hOwn] at hSt
    exact hSt
  obs i s := s.owner == i
  pubObs s := s.owner

/-- Local-history permission family for the synchronous lockstep plant: reads ONLY the head
of agent `i`'s own local observation history (`holdsLease : Bool`) and applies `leaseLoadPerm`. -/
def syncLeaseLocalPerm : LocalPerm Bool (fun _ => Bool) (fun _ => SyncLeaseAct)
  | _, [], act => leaseLoadPerm false act.load
  | _, hasLease :: _, act => leaseLoadPerm hasLease act.load

/-- Required interior freedom rights for the synchronous lockstep plant:
at EVERY state in the cell, both agents retain `idle` and `light` (at least 2 distinct actions!),
and the current leaseholder additionally retains `heavy` (3 distinct actions!). -/
def syncLeaseRights :
    Range (TrackedState SyncLeaseState Bool (fun _ => Bool) Bool) → (∀ _ : Bool, SyncLeaseAct) → Prop :=
  fun X a => ∀ ts, X.mem ts → ∀ i, leaseLoadPerm (ts.cur.owner == i) (a i).load

/-- Synchronous lockstep initial cell: Agent 0 holds the unique lease, zero load. -/
def syncLeaseInitCell : Range (TrackedState SyncLeaseState Bool (fun _ => Bool) Bool) where
  mem ts := ts = initTracked syncLeasePlant ⟨false, 0, 0⟩
  witness := ⟨initTracked syncLeasePlant ⟨false, 0, 0⟩, rfl⟩

/-- Every valid `SyncLeaseState` with `owner`-consistent `leaseLoadPerm` satisfies `drawn0 + drawn1 ≤ 3`. -/
private theorem syncLeasePermSumLeThree (owner : Bool) (a : ∀ _ : Bool, SyncLeaseAct)
    (h0 : leaseLoadPerm (owner == false) (a false).load)
    (h1 : leaseLoadPerm (owner == true) (a true).load) :
    (a false).load.val + (a true).load.val ≤ 3 := by
  cases owner with
  | false => exact Nat.add_le_add h0 h1
  | true => exact Nat.add_le_add h0 h1

/-- Synchronous lockstep rounds satisfy `DecentralizedCompat.DynamicRectCompat` forever with
non-trivial interior freedom rights (`idle`, `light` for both agents and `heavy` for the owner). -/
theorem syncLeaseDynamicRectCompat :
    DynamicRectCompat syncLeasePlant syncLeaseRights syncLeaseInitCell ∧
    (∀ i, ∃ a₁ a₂ : SyncLeaseAct, a₁.load ≠ a₂.load ∧
      leaseLoadPerm (false == i) a₁.load ∧ leaseLoadPerm (false == i) a₂.load) := by
  let pi : LocalPolicy Bool (fun _ => Bool) (fun _ => SyncLeaseAct) := fun _ _ => ⟨.idle, false⟩
  have hInPi : PolicyInPerm pi syncLeaseLocalPerm := by
    intro _ h
    cases h with
    | nil => exact Nat.zero_le 1
    | cons b _ => cases b <;> exact Nat.zero_le _
  let K : Range (TrackedState SyncLeaseState Bool (fun _ => Bool) Bool) → Prop :=
    fun X =>
      (∀ ts, X.mem ts → ts.cur.floor) ∧
      (∀ ts i, X.mem ts → ∃ rest, ts.hist i = (ts.cur.owner == i) :: rest)
  have hProdOk : ∀ (ts : TrackedState SyncLeaseState Bool (fun _ => Bool) Bool) a,
      (∀ i, ∃ rest, ts.hist i = (ts.cur.owner == i) :: rest) →
      ProdLocalPerm syncLeaseLocalPerm ts a →
      (a false).load.val + (a true).load.val ≤ 3 := by
    intro ts a hHist hProd
    obtain ⟨r0, hr0⟩ := hHist false
    obtain ⟨r1, hr1⟩ := hHist true
    have h0 := hProd false
    have h1 := hProd true
    dsimp only [syncLeaseLocalPerm] at h0 h1
    rw [hr0] at h0
    rw [hr1] at h1
    exact syncLeasePermSumLeThree ts.cur.owner a h0 h1
  have hRightsToProd : ∀ X a, syncLeaseRights X a →
      (∀ (ts : TrackedState SyncLeaseState Bool (fun _ => Bool) Bool) (i : Bool),
        X.mem ts → ∃ rest, ts.hist i = (ts.cur.owner == i) :: rest) →
      ∀ ts, X.mem ts → ProdLocalPerm syncLeaseLocalPerm ts a := by
    intro X a hR hHist ts hMem i
    obtain ⟨r, hr⟩ := hHist ts i hMem
    dsimp only [syncLeaseLocalPerm]
    rw [hr]
    exact hR ts hMem i
  have hStepK : ∀ ts a ts',
      (∀ i, ∃ rest, ts.hist i = (ts.cur.owner == i) :: rest) →
      ProdLocalPerm syncLeaseLocalPerm ts a →
      syncLeasePlant.step ts.cur a ts'.cur →
      ts' = stepTracked syncLeasePlant ts ts'.cur →
      ts'.cur.floor ∧ ∀ i, ∃ rest, ts'.hist i = (ts'.cur.owner == i) :: rest := by
    intro ts a ts' hHist hProd hSt hEq
    have hFl : ts'.cur.floor := by
      dsimp only [syncLeasePlant] at hSt
      rw [hSt]
      exact hProdOk ts a hHist hProd
    refine ⟨hFl, fun i => ⟨ts.hist i, ?_⟩⟩
    rw [hEq]
    rfl
  have hK0 : K syncLeaseInitCell := by
    refine ⟨fun ts h => ?_, fun ts i h => ⟨[], ?_⟩⟩
    · subst h; exact Nat.zero_le 3
    · subst h; rfl
  have hPost : PostFixed (rectPermOp syncLeasePlant syncLeaseRights syncLeaseLocalPerm) K := by
    intro X ⟨hFl, hHist⟩
    refine ⟨hFl, fun _ _ _ _ => trivial,
      fun a hRa => hRightsToProd X a hRa (fun ts i h => hHist ts i h), ?_, ?_, ?_⟩
    · intro Y ⟨_, _, hYObs⟩
      refine ⟨fun ts' hMem' => ?_, fun ts' i hMem' => ?_⟩
      · obtain ⟨ts, a, hMem, hProd, hSt, hEq, _⟩ := (hYObs ts').mp hMem'
        exact (hStepK ts a ts' (fun i => hHist ts i hMem) hProd hSt hEq).1
      · obtain ⟨ts, a, hMem, hProd, hSt, hEq, _⟩ := (hYObs ts').mp hMem'
        exact (hStepK ts a ts' (fun i => hHist ts i hMem) hProd hSt hEq).2 i
    · intro σ hSig
      refine ⟨fun _ _ => trivial, fun Y ⟨_, _, hYDN⟩ => ⟨fun ts' hMem' => ?_, fun ts' i hMem' => ?_⟩⟩
      · obtain ⟨ts, hMem, hSt, hEq, _⟩ := (hYDN ts').mp hMem'
        exact (hStepK ts (evalPolicy σ ts) ts' (fun i => hHist ts i hMem)
          (evalPolicyInProdPerm hSig ts) hSt hEq).1
      · obtain ⟨ts, hMem, hSt, hEq, _⟩ := (hYDN ts').mp hMem'
        exact (hStepK ts (evalPolicy σ ts) ts' (fun i => hHist ts i hMem)
          (evalPolicyInProdPerm hSig ts) hSt hEq).2 i
    · intro a hAllProd
      refine ⟨fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ => ⟨fun ts' hMem' => ?_, fun ts' i hMem' => ?_⟩⟩
      · obtain ⟨ts, hMem, ⟨hSt, hEq⟩, _⟩ := (hYObs ts').mp hMem'
        exact (hStepK ts a ts' (fun i => hHist ts i hMem) (hAllProd ts hMem) hSt hEq).1
      · obtain ⟨ts, hMem, ⟨hSt, hEq⟩, _⟩ := (hYObs ts').mp hMem'
        exact (hStepK ts a ts' (fun i => hHist ts i hMem) (hAllProd ts hMem) hSt hEq).2 i
  refine ⟨⟨syncLeaseLocalPerm, pi, hInPi, gfpGreatest hPost _ hK0⟩, fun i => ?_⟩
  refine ⟨⟨.idle, false⟩, ⟨.light, false⟩, loadLevelNeIdleLight, ?_, ?_⟩
  · cases i <;> exact Nat.zero_le _
  · cases i with
    | false => exact Nat.le_succ 1
    | true => exact Nat.le_refl 1

/-! ### 2b. Clock-Free Asynchronous Leased-Load Network (Unfenced vs. Epoch-Fenced) -/

/-- Local state of one agent in the clock-free asynchronous leased-load network. -/
structure AgentLeaseState where
  epoch : Nat
  hasLease : Bool
  drawn : Nat
  lastSentEpoch : Nat

/-- Asynchronous grant packet addressed to `dst`, carrying the sender's grant epoch. -/
structure LeasePacket where
  dst : Bool
  epoch : Nat

/-- Global state of the two-agent clock-free asynchronous leased-load network.
Each agent reads and mutates ONLY its own `AgentLeaseState`; `inFlight` buffers pending
grant packets and may delay, reorder, or retain duplicate copies indefinitely. -/
structure AsyncLeaseState where
  a0 : AgentLeaseState
  a1 : AgentLeaseState
  inFlight : List LeasePacket

def AsyncLeaseState.get (s : AsyncLeaseState) : Bool → AgentLeaseState
  | false => s.a0
  | true => s.a1

def AsyncLeaseState.set (s : AsyncLeaseState) : Bool → AgentLeaseState → AsyncLeaseState
  | false, st => { s with a0 := st }
  | true, st => { s with a1 := st }

/-- Hard global capacity floor: simultaneous load of both agents never exceeds `3`. -/
def AsyncLeaseState.floor (s : AsyncLeaseState) : Prop :=
  s.a0.drawn + s.a1.drawn ≤ 3

/-- Asynchronous actions for the leased-load network:
- `setLoad who d`: agent `who` selects load level `d` if allowed by `leaseLoadPerm` on its own `hasLease`;
- `sendGrant who`: current leaseholder drops load to `<= 1`, bumps its local epoch, clears `hasLease`,
  records `lastSentEpoch`, and enqueues a grant packet for `!who`;
- `retryGrant who`: non-leaseholder waiting on an earlier grant re-enqueues a duplicate copy of its
  own `lastSentEpoch` packet (modeling clock-free retry on silence without knowing whether the first
  copy arrived or was delayed);
- `deliver pkt`: delivers one pending packet `pkt ∈ inFlight` to `pkt.dst`. -/
inductive AsyncLeaseAct where
  | setLoad (who : Bool) (d : LoadLevel)
  | sendGrant (who : Bool)
  | retryGrant (who : Bool)
  | deliver (pkt : LeasePacket)

/-- Shared honest initial state: single lease at Agent 0, zero load, empty in-flight buffer. -/
def asyncLeaseInit : AsyncLeaseState :=
  { a0 := ⟨0, true, 0, 0⟩
    a1 := ⟨0, false, 0, 0⟩
    inFlight := [] }

/-- Unfenced asynchronous leased-load process: applies `leaseLoadPerm` identically to the
synchronous plant and enforces `canRelease` (`drawn <= 1`), but OMITS the local epoch
fence `acceptPkt` on packet delivery (accepting stale/duplicate grant packets). Delivery
retains `pkt` in `inFlight` (at-least-once delivery); `staleRaceTrace` additionally executes
`retryGrant false` so a genuine second copy exists in flight regardless. -/
def unfencedLeaseProcess : Process AsyncLeaseState AsyncLeaseAct where
  step s act t :=
    match act with
    | .setLoad who d =>
      let cur := s.get who
      leaseLoadPerm cur.hasLease d ∧
      t = s.set who { cur with drawn := d.val }
    | .sendGrant who =>
      let cur := s.get who
      cur.hasLease = true ∧ cur.drawn ≤ 1 ∧
      let nextEp := cur.epoch + 1
      let cur' : AgentLeaseState := ⟨nextEp, false, cur.drawn, nextEp⟩
      t = { (s.set who cur') with inFlight := ⟨!who, nextEp⟩ :: s.inFlight }
    | .retryGrant who =>
      let cur := s.get who
      cur.hasLease = false ∧ 0 < cur.lastSentEpoch ∧
      t = { s with inFlight := ⟨!who, cur.lastSentEpoch⟩ :: s.inFlight }
    | .deliver pkt =>
      pkt ∈ s.inFlight ∧
      let dstSt := s.get pkt.dst
      t = s.set pkt.dst { dstSt with epoch := pkt.epoch, hasLease := true }

/-- Explicit **Local Checkable Interface Contract** for the clock-free leased-load network.
Every field is inspectable purely from agent `i`'s own `AgentLeaseState` (and, on delivery,
the single incoming `LeasePacket`) — zero access to peer state, `inFlight`, or a central sovereign. -/
structure LocalLeaseContract where
  /-- Local load cap: `d.val <= (if st.hasLease then 2 else 1)`. -/
  loadPerm : AgentLeaseState → LoadLevel → Prop := fun st d => leaseLoadPerm st.hasLease d
  /-- Local release guard: drop load to `<= 1` before transferring the lease. -/
  canRelease : AgentLeaseState → Prop := fun st => st.hasLease = true ∧ st.drawn ≤ 1
  /-- Monotone local epoch fence: accept a grant packet iff `st.epoch < pkt.epoch`. -/
  acceptPkt : AgentLeaseState → LeasePacket → Prop := fun st pkt => st.epoch < pkt.epoch

/-- Default epoch-fenced local contract. -/
abbrev epochFencedContract : LocalLeaseContract := {}

/-- Epoch-fenced asynchronous leased-load process enforcing `epochFencedContract` locally.
Stale packets (`pkt.epoch <= dst.epoch`) are silently dropped as no-ops. As in
`unfencedLeaseProcess`, `deliver` retains `pkt` in `inFlight` (at-least-once delivery). -/
def fencedLeaseProcess : Process AsyncLeaseState AsyncLeaseAct where
  step s act t :=
    match act with
    | .setLoad who d =>
      let cur := s.get who
      epochFencedContract.loadPerm cur d ∧
      t = s.set who { cur with drawn := d.val }
    | .sendGrant who =>
      let cur := s.get who
      epochFencedContract.canRelease cur ∧
      let nextEp := cur.epoch + 1
      let cur' : AgentLeaseState := ⟨nextEp, false, cur.drawn, nextEp⟩
      t = { (s.set who cur') with inFlight := ⟨!who, nextEp⟩ :: s.inFlight }
    | .retryGrant who =>
      let cur := s.get who
      cur.hasLease = false ∧ 0 < cur.lastSentEpoch ∧
      t = { s with inFlight := ⟨!who, cur.lastSentEpoch⟩ :: s.inFlight }
    | .deliver pkt =>
      pkt ∈ s.inFlight ∧
      let dstSt := s.get pkt.dst
      if epochFencedContract.acceptPkt dstSt pkt then
        t = s.set pkt.dst { dstSt with epoch := pkt.epoch, hasLease := true }
      else
        t = s

/-- Exact 8-step race trace from the honest empty-buffer single-lease state `asyncLeaseInit`:
1. Agent 0 grants epoch 1 to Agent 1;
2. Agent 0 sees no reply yet and retries the epoch-1 grant (creating a genuine duplicate in flight);
3. Agent 1 receives the first epoch-1 grant (`a1.epoch = 1, a1.hasLease = true`);
4. Agent 1 grants epoch 2 back to Agent 0;
5. Agent 0 receives epoch 2 (`a0.epoch = 2, a0.hasLease = true`, while duplicate epoch-1 packet remains in flight);
6. Delayed duplicate epoch-1 grant is delivered to Agent 1 without epoch fencing (`a1.hasLease = true` too!);
7. Agent 0 takes `heavy` (2);
8. Agent 1 takes `heavy` (2) -> total load `4 > 3`, breaching `floor`! -/
def staleRaceTrace : List AsyncLeaseAct :=
  [ .sendGrant false
  , .retryGrant false
  , .deliver ⟨true, 1⟩
  , .sendGrant true
  , .deliver ⟨false, 2⟩
  , .deliver ⟨true, 1⟩
  , .setLoad false .heavy
  , .setLoad true .heavy
  ]

private theorem staleRaceBreachWitness :
    ∃ sBad : AsyncLeaseState,
      Trace unfencedLeaseProcess asyncLeaseInit staleRaceTrace sBad ∧
      ¬ sBad.floor := by
  let pkt1 : LeasePacket := ⟨true, 1⟩
  let pkt2 : LeasePacket := ⟨false, 2⟩
  let s1 : AsyncLeaseState := ⟨⟨1, false, 0, 1⟩, ⟨0, false, 0, 0⟩, [pkt1]⟩
  let s2 : AsyncLeaseState := ⟨⟨1, false, 0, 1⟩, ⟨0, false, 0, 0⟩, [pkt1, pkt1]⟩
  let s3 : AsyncLeaseState := ⟨⟨1, false, 0, 1⟩, ⟨1, true, 0, 0⟩, [pkt1, pkt1]⟩
  let s4 : AsyncLeaseState := ⟨⟨1, false, 0, 1⟩, ⟨2, false, 0, 2⟩, [pkt2, pkt1, pkt1]⟩
  let s5 : AsyncLeaseState := ⟨⟨2, true, 0, 1⟩, ⟨2, false, 0, 2⟩, [pkt2, pkt1, pkt1]⟩
  let s6 : AsyncLeaseState := ⟨⟨2, true, 0, 1⟩, ⟨1, true, 0, 2⟩, [pkt2, pkt1, pkt1]⟩
  let s7 : AsyncLeaseState := ⟨⟨2, true, 2, 1⟩, ⟨1, true, 0, 2⟩, [pkt2, pkt1, pkt1]⟩
  let s8 : AsyncLeaseState := ⟨⟨2, true, 2, 1⟩, ⟨1, true, 2, 2⟩, [pkt2, pkt1, pkt1]⟩
  refine ⟨s8, ?_, Nat.not_succ_le_self 3⟩
  refine .cons (m := s1) ⟨rfl, Nat.zero_le 1, rfl⟩ ?_
  refine .cons (m := s2) ⟨rfl, Nat.succ_pos 0, rfl⟩ ?_
  refine .cons (m := s3) ⟨.head _, rfl⟩ ?_
  refine .cons (m := s4) ⟨rfl, Nat.zero_le 1, rfl⟩ ?_
  refine .cons (m := s5) ⟨.head _, rfl⟩ ?_
  refine .cons (m := s6) ⟨.tail _ (.head _), rfl⟩ ?_
  refine .cons (m := s7) ⟨Nat.le_refl 2, rfl⟩ ?_
  exact .cons (m := s8) ⟨Nat.le_refl 2, rfl⟩ (.nil s8)

/-- **Sharp Separation Counterexample (`syncRectCollapsesUnderAsyncRace`):**
1. Under synchronous lockstep rounds (`syncLeasePlant`), `DecentralizedCompat.DynamicRectCompat`
   holds forever with BOTH agents retaining non-trivial interior freedom rights (`idle`, `light`,
   and `heavy` for the leaseholder);
2. Under clock-free asynchronous interleaving from the honest empty-buffer single-lease start
   `asyncLeaseInit`, the exact same local load permission family `leaseLoadPerm` (without epoch
   fencing) admits a finite trace reaching `a0.drawn + a1.drawn = 4 > 3`, refuting
   `ViabilityKernel unfencedLeaseProcess AsyncLeaseState.floor asyncLeaseInit`. -/
theorem syncRectCollapsesUnderAsyncRace :
    DynamicRectCompat syncLeasePlant syncLeaseRights syncLeaseInitCell ∧
    (∀ i, ∃ a₁ a₂ : SyncLeaseAct, a₁.load ≠ a₂.load ∧
      leaseLoadPerm (false == i) a₁.load ∧ leaseLoadPerm (false == i) a₂.load) ∧
    (∃ sBad, Trace unfencedLeaseProcess asyncLeaseInit staleRaceTrace sBad ∧ ¬ sBad.floor) ∧
    ¬ ViabilityKernel unfencedLeaseProcess AsyncLeaseState.floor asyncLeaseInit := by
  obtain ⟨hSync, hNontriv⟩ := syncLeaseDynamicRectCompat
  obtain ⟨sBad, hTr, hBad⟩ := staleRaceBreachWitness
  exact ⟨hSync, hNontriv, ⟨sBad, hTr, hBad⟩, fun hViab => hBad (hViab sBad ⟨staleRaceTrace, hTr⟩)⟩

/-! ## 3. Non-Sovereign Local Epoch Contract Restoration & Drop-Premise Witness -/

/-- Proof-only global token-epoch invariant (NEVER inspected by agents; derived strictly from
each agent enforcing `epochFencedContract` locally). -/
def FencedLeaseInv (s : AsyncLeaseState) : Prop :=
  -- Local load caps & local last-sent epoch bound
  (s.a0.drawn ≤ if s.a0.hasLease then 2 else 1) ∧
  (s.a1.drawn ≤ if s.a1.hasLease then 2 else 1) ∧
  s.a0.lastSentEpoch ≤ s.a0.epoch ∧
  s.a1.lastSentEpoch ≤ s.a1.epoch ∧
  -- Token conservation: either uniquely held with all packets stale, or uniquely in transit at epoch e
  ( (∃ w : Bool,
      (s.get w).hasLease = true ∧
      (s.get (!w)).hasLease = false ∧
      (s.get (!w)).epoch ≤ (s.get w).epoch ∧
      ∀ pkt, pkt ∈ s.inFlight → pkt.epoch ≤ (s.get pkt.dst).epoch)
    ∨
    (∃ (d : Bool) (e : Nat),
      s.a0.hasLease = false ∧
      s.a1.hasLease = false ∧
      (s.get (!d)).epoch = e ∧
      (s.get (!d)).lastSentEpoch = e ∧
      (s.get d).epoch < e ∧
      ∀ pkt, pkt ∈ s.inFlight →
        pkt.epoch ≤ (s.get pkt.dst).epoch ∨ (pkt.dst = d ∧ pkt.epoch = e)) )

/-- Every state satisfying `FencedLeaseInv` satisfies the hard floor `a0.drawn + a1.drawn <= 3`. -/
theorem fencedLeaseInvImpliesFloor {s : AsyncLeaseState} (hInv : FencedLeaseInv s) :
    s.floor := by
  obtain ⟨hD0, hD1, _, _, hTok⟩ := hInv
  rcases hTok with ⟨w, hHw, hHn, _, _⟩ | ⟨_, _, hH0, hH1, _, _, _, _⟩
  · cases w with
    | false =>
      dsimp only [AsyncLeaseState.get, Bool.not] at hHw hHn
      rw [hHw] at hD0; rw [hHn] at hD1
      exact Nat.add_le_add hD0 hD1
    | true =>
      dsimp only [AsyncLeaseState.get, Bool.not] at hHw hHn
      rw [hHn] at hD0; rw [hHw] at hD1
      exact Nat.add_le_add hD0 hD1
  · rw [hH0] at hD0; rw [hH1] at hD1
    exact Nat.le_trans (Nat.add_le_add hD0 hD1) (Nat.le_succ 2)

/-- `FencedLeaseInv` is an inductive invariant of `fencedLeaseProcess` under ALL arbitrary
asynchronous interleavings (arbitrary delays, reorderings, retries, duplicate deliveries). -/
theorem fencedLeaseInvInvariant : Invariant fencedLeaseProcess FencedLeaseInv := by
  intro s act t hStep ⟨hD0, hD1, hL0, hL1, hTok⟩
  cases act with
  | setLoad who d =>
    obtain ⟨hPerm, hEq⟩ := hStep
    subst hEq
    cases who with
    | false =>
      refine ⟨hPerm, hD1, hL0, hL1, ?_⟩
      rcases hTok with ⟨w, hHw, hHn, hEp, hBuf⟩ | ⟨dst, e, hH0, hH1, hEs, hLs, hEd, hBuf⟩
      · exact Or.inl ⟨w, by cases w <;> exact hHw, by cases w <;> exact hHn,
          by cases w <;> exact hEp, fun pkt hM => by
            have hp := hBuf pkt hM
            cases hP : pkt.dst with
            | false => rw [hP] at hp; exact hp
            | true => rw [hP] at hp; exact hp⟩
      · exact Or.inr ⟨dst, e, hH0, hH1, by cases dst <;> exact hEs,
          by cases dst <;> exact hLs, by cases dst <;> exact hEd,
          fun pkt hM => by
            have hp := hBuf pkt hM
            cases hP : pkt.dst with
            | false => rw [hP] at hp; exact hp
            | true => rw [hP] at hp; exact hp⟩
    | true =>
      refine ⟨hD0, hPerm, hL0, hL1, ?_⟩
      rcases hTok with ⟨w, hHw, hHn, hEp, hBuf⟩ | ⟨dst, e, hH0, hH1, hEs, hLs, hEd, hBuf⟩
      · exact Or.inl ⟨w, by cases w <;> exact hHw, by cases w <;> exact hHn,
          by cases w <;> exact hEp, fun pkt hM => by
            have hp := hBuf pkt hM
            cases hP : pkt.dst with
            | false => rw [hP] at hp; exact hp
            | true => rw [hP] at hp; exact hp⟩
      · exact Or.inr ⟨dst, e, hH0, hH1, by cases dst <;> exact hEs,
          by cases dst <;> exact hLs, by cases dst <;> exact hEd,
          fun pkt hM => by
            have hp := hBuf pkt hM
            cases hP : pkt.dst with
            | false => rw [hP] at hp; exact hp
            | true => rw [hP] at hp; exact hp⟩
  | sendGrant who =>
    obtain ⟨⟨hHas, hDrLe⟩, hEq⟩ := hStep
    subst hEq
    rcases hTok with ⟨w, hHw, hHn, hEp, hBuf⟩ | ⟨_, _, hH0, hH1, _, _, _, _⟩
    · have hWhoEq : who = w := by
        cases who <;> cases w
        · rfl
        · exact False.elim (Bool.noConfusion (hHas.symm.trans hHn))
        · exact False.elim (Bool.noConfusion (hHas.symm.trans hHn))
        · rfl
      subst hWhoEq
      cases who with
      | false =>
        refine ⟨hDrLe, hD1, Nat.le_refl _,
          Nat.le_trans hL1 (Nat.le_refl _), Or.inr ⟨true, s.a0.epoch + 1, rfl, hHn, rfl, rfl,
            Nat.lt_succ_of_le hEp, fun pkt hM => ?_⟩⟩
        cases hM with
        | head => exact Or.inr ⟨rfl, rfl⟩
        | tail _ hOld =>
          have hp := hBuf pkt hOld
          cases hP : pkt.dst with
          | false =>
            rw [hP] at hp
            exact Or.inl (Nat.le_trans hp (Nat.le_succ _))
          | true =>
            rw [hP] at hp
            exact Or.inl hp
      | true =>
        refine ⟨hD0, hDrLe, Nat.le_trans hL0 (Nat.le_refl _),
          Nat.le_refl _, Or.inr ⟨false, s.a1.epoch + 1, hHn, rfl, rfl, rfl,
            Nat.lt_succ_of_le hEp, fun pkt hM => ?_⟩⟩
        cases hM with
        | head => exact Or.inr ⟨rfl, rfl⟩
        | tail _ hOld =>
          have hp := hBuf pkt hOld
          cases hP : pkt.dst with
          | false =>
            rw [hP] at hp
            exact Or.inl hp
          | true =>
            rw [hP] at hp
            exact Or.inl (Nat.le_trans hp (Nat.le_succ _))
    · cases who with
      | false => exact False.elim (Bool.noConfusion (hHas.symm.trans hH0))
      | true => exact False.elim (Bool.noConfusion (hHas.symm.trans hH1))
  | retryGrant who =>
    obtain ⟨hNotHas, _, hEq⟩ := hStep
    subst hEq
    refine ⟨hD0, hD1, hL0, hL1, ?_⟩
    rcases hTok with ⟨w, hHw, hHn, hEp, hBuf⟩ | ⟨dst, e, hH0, hH1, hEs, hLs, hEd, hBuf⟩
    · have hWhoEq : who = !w := by
        cases who <;> cases w
        · exact False.elim (Bool.noConfusion (hNotHas.symm.trans hHw))
        · rfl
        · rfl
        · exact False.elim (Bool.noConfusion (hNotHas.symm.trans hHw))
      subst hWhoEq
      refine Or.inl ⟨w, hHw, hHn, hEp, fun pkt hM => ?_⟩
      cases hM with
      | head =>
        cases w with
        | false => exact Nat.le_trans hL1 hEp
        | true => exact Nat.le_trans hL0 hEp
      | tail _ hOld => exact hBuf pkt hOld
    · refine Or.inr ⟨dst, e, hH0, hH1, hEs, hLs, hEd, fun pkt hM => ?_⟩
      cases hM with
      | head =>
        cases who <;> cases dst
        · -- who = false, dst = false: pkt.dst = true = !dst, pkt.epoch = a0.lastSentEpoch <= a0.epoch < e = a1.epoch
          exact Or.inl (Nat.le_trans hL0 (Nat.le_of_lt (hEs ▸ hEd)))
        · -- who = false, dst = true: pkt.dst = true = dst, pkt.epoch = a0.lastSentEpoch = e
          exact Or.inr ⟨rfl, hLs⟩
        · -- who = true, dst = false: pkt.dst = false = dst, pkt.epoch = a1.lastSentEpoch = e
          exact Or.inr ⟨rfl, hLs⟩
        · -- who = true, dst = true: pkt.dst = false = !dst, pkt.epoch = a1.lastSentEpoch <= a1.epoch < e = a0.epoch
          exact Or.inl (Nat.le_trans hL1 (Nat.le_of_lt (hEs ▸ hEd)))
      | tail _ hOld => exact hBuf pkt hOld
  | deliver pkt =>
    obtain ⟨hMem, hDel⟩ := hStep
    cases hAcc : Nat.decLt (s.get pkt.dst).epoch pkt.epoch with
    | isFalse hNotLt =>
      have hEq : t = s := by
        dsimp only [epochFencedContract] at hDel
        rw [if_neg hNotLt] at hDel
        exact hDel
      subst hEq
      exact ⟨hD0, hD1, hL0, hL1, hTok⟩
    | isTrue hLt =>
      have hEq : t = s.set pkt.dst { s.get pkt.dst with epoch := pkt.epoch, hasLease := true } := by
        dsimp only [epochFencedContract] at hDel
        rw [if_pos hLt] at hDel
        exact hDel
      subst hEq
      rcases hTok with ⟨_, _, _, _, hBuf⟩ | ⟨dst, e, hH0, hH1, hEs, hLs, hEd, hBuf⟩
      · exact False.elim (Nat.not_lt_of_ge (hBuf pkt hMem) hLt)
      · cases hBuf pkt hMem with
        | inl hStale => exact False.elim (Nat.not_lt_of_ge hStale hLt)
        | inr hFresh =>
          obtain ⟨hDstEq, hEpEq⟩ := hFresh
          subst hDstEq
          cases hD : pkt.dst with
          | false =>
            rw [hD] at hEs hLs hEd hLt
            dsimp only [AsyncLeaseState.get, Bool.not] at hEs hLs hEd hLt ⊢
            subst hEpEq
            refine ⟨Nat.le_trans hD0 (by rw [hH0]; exact Nat.le_succ 1), hD1,
              Nat.le_trans hL0 (Nat.le_of_lt hEd), hL1,
              Or.inl ⟨false, rfl, hH1, Nat.le_of_eq hEs, fun p hM => ?_⟩⟩
            cases hBuf p hM with
            | inl hSt =>
              cases hP : p.dst with
              | false => rw [hP] at hSt; exact Nat.le_trans hSt (Nat.le_of_lt hEd)
              | true => rw [hP] at hSt; exact hSt
            | inr hFr =>
              rw [hFr.1, hFr.2, hD]
              exact Nat.le_refl _
          | true =>
            rw [hD] at hEs hLs hEd hLt
            dsimp only [AsyncLeaseState.get, Bool.not] at hEs hLs hEd hLt ⊢
            subst hEpEq
            refine ⟨hD0, Nat.le_trans hD1 (by rw [hH1]; exact Nat.le_succ 1),
              hL0, Nat.le_trans hL1 (Nat.le_of_lt hEd),
              Or.inl ⟨true, rfl, hH0, Nat.le_of_eq hEs, fun p hM => ?_⟩⟩
            cases hBuf p hM with
            | inl hSt =>
              cases hP : p.dst with
              | false => rw [hP] at hSt; exact hSt
              | true => rw [hP] at hSt; exact Nat.le_trans hSt (Nat.le_of_lt hEd)
            | inr hFr =>
              rw [hFr.1, hFr.2, hD]
              exact Nat.le_refl _

/-- Initial honest state `asyncLeaseInit` satisfies `FencedLeaseInv`. -/
theorem fencedLeaseInvInit : FencedLeaseInv asyncLeaseInit :=
  ⟨Nat.zero_le 2, Nat.zero_le 1, Nat.le_refl 0, Nat.le_refl 0,
   Or.inl ⟨false, rfl, rfl, Nat.le_refl 0, fun _ h => nomatch h⟩⟩

/-- **Non-Sovereign Local Epoch Contract Restoration (`localEpochContractRestoresAsyncCompat`):**
Whenever every agent enforces the purely local `epochFencedContract` (without reading global
state, `inFlight`, or peer registers):
1. `ViabilityKernel fencedLeaseProcess AsyncLeaseState.floor asyncLeaseInit` holds under ALL
   arbitrary asynchronous interleavings (arbitrary delays, reorderings, and duplicate retries);
2. `FencedLeaseInv` holds as a `Gfp` invariant at `asyncLeaseInit`;
3. At EVERY reachable state, BOTH agents retain non-trivial interior freedom rights (`idle` and
   `light` are both permitted by `epochFencedContract.loadPerm`, and `heavy` is permitted whenever
   the agent holds the lease). -/
theorem localEpochContractRestoresAsyncCompat :
    ViabilityKernel fencedLeaseProcess AsyncLeaseState.floor asyncLeaseInit ∧
    Gfp (fun Z s => FencedLeaseInv s ∧ ∀ a t, fencedLeaseProcess.step s a t → Z t) asyncLeaseInit ∧
    (∀ s, Reach fencedLeaseProcess asyncLeaseInit s →
      ∀ who,
        epochFencedContract.loadPerm (s.get who) .idle ∧
        epochFencedContract.loadPerm (s.get who) .light ∧
        ((s.get who).hasLease = true → epochFencedContract.loadPerm (s.get who) .heavy)) := by
  have hViab : ViabilityKernel fencedLeaseProcess AsyncLeaseState.floor asyncLeaseInit :=
    fun s hR => fencedLeaseInvImpliesFloor (fencedLeaseInvInvariant.reach hR fencedLeaseInvInit)
  have hGfp : Gfp (fun Z s => FencedLeaseInv s ∧ ∀ a t, fencedLeaseProcess.step s a t → Z t)
      asyncLeaseInit :=
    gfpGreatest (K := FencedLeaseInv)
      (fun s hS => ⟨hS, fun a t hSt => fencedLeaseInvInvariant s a t hSt hS⟩)
      asyncLeaseInit fencedLeaseInvInit
  refine ⟨hViab, hGfp, fun s _ who => ?_⟩
  change leaseLoadPerm (s.get who).hasLease .idle ∧
    leaseLoadPerm (s.get who).hasLease .light ∧
    ((s.get who).hasLease = true → leaseLoadPerm (s.get who).hasLease .heavy)
  cases (s.get who).hasLease with
  | false => exact ⟨Nat.zero_le 1, Nat.le_refl 1, fun h => Bool.noConfusion h⟩
  | true => exact ⟨Nat.zero_le 2, Nat.le_succ 1, fun _ => Nat.le_refl 2⟩

/-- **Sharp Drop-Premise Witness (`staleEpochBreaksAsyncCompat`):**
On the exact same plant and initial state `asyncLeaseInit`, dropping only
`epochFencedContract.acceptPkt` (while keeping `loadPerm` and `canRelease` identical) breaks
the hard floor along `staleRaceTrace`, whereas the epoch-fenced contract remains safe on every
reachable state. -/
theorem staleEpochBreaksAsyncCompat :
    ViabilityKernel fencedLeaseProcess AsyncLeaseState.floor asyncLeaseInit ∧
    (∃ sBad, Trace unfencedLeaseProcess asyncLeaseInit staleRaceTrace sBad ∧ ¬ sBad.floor) ∧
    ¬ ViabilityKernel unfencedLeaseProcess AsyncLeaseState.floor asyncLeaseInit := by
  obtain ⟨sBad, hTr, hBad⟩ := staleRaceBreachWitness
  exact ⟨localEpochContractRestoresAsyncCompat.1, ⟨sBad, hTr, hBad⟩,
    fun hViab => hBad (hViab sBad ⟨staleRaceTrace, hTr⟩)⟩

end LeasedLoad

/-! ## 4. Fair Dumb-Baseline Comparison: Rigid Static Partition vs. Epoch Contract -/

section StaticBaseline

/-- Optimal rigid static `(2, 1)` partition baseline on the exact same `AsyncLeaseState` carrier:
Agent 0 has permanent cap `2`, Agent 1 has permanent cap `1`, zero messaging, zero epoch checks. -/
def staticPartitionProcess : Process AsyncLeaseState AsyncLeaseAct where
  step s act t :=
    match act with
    | .setLoad false d =>
      d.val ≤ 2 ∧ t = { s with a0 := { s.a0 with drawn := d.val } }
    | .setLoad true d =>
      d.val ≤ 1 ∧ t = { s with a1 := { s.a1 with drawn := d.val } }
    | .sendGrant _ => False
    | .retryGrant _ => False
    | .deliver _ => False

/-- Safe invariant for the rigid static `(2, 1)` partition baseline: no epoch or buffer needed. -/
def StaticPartitionInv (s : AsyncLeaseState) : Prop :=
  s.a0.drawn ≤ 2 ∧ s.a1.drawn ≤ 1 ∧ s.inFlight = []

/-- **Fair Dumb-Baseline Comparison (`staticPartitionVsAsyncEpochContract`):**
1. **Honest baseline strength:** The optimal rigid static `(2, 1)` partition keeps `floor`
   (`ViabilityKernel`), preserves `inFlight = []` (zero message/epoch overhead), and permits
   Agent 0's `heavy` action in 1 step with zero vulnerability to stale-packet races;
2. **Asymmetric benign burst separation:** On the quiet demand (`a0.drawn = 0`, `a1` requests
   `heavy`), the static `(2, 1)` baseline permanently blocks `setLoad true .heavy` at EVERY
   reachable state, whereas `fencedLeaseProcess` safely reaches a state where `a1.drawn = 2`
   and `a0.drawn + a1.drawn = 2 <= 3`;
3. **Honest dynamic contract cost:** From `asyncLeaseInit`, `fencedLeaseProcess` cannot permit
   `setLoad true .heavy` in 0 or 1 steps — it requires at least 2 handoff steps (`sendGrant` +
   `deliver`) and strictly non-empty `inFlight` traffic, and omitting its epoch fence breaks
   safety (`staleEpochBreaksAsyncCompat`). -/
theorem staticPartitionVsAsyncEpochContract :
    -- (1) Static (2, 1) baseline is always safe with zero messaging and 1-step Agent 0 burst
    (ViabilityKernel staticPartitionProcess AsyncLeaseState.floor asyncLeaseInit ∧
      (∀ s, Reach staticPartitionProcess asyncLeaseInit s → s.inFlight = []) ∧
      (∃ s₀', staticPartitionProcess.step asyncLeaseInit (.setLoad false .heavy) s₀')) ∧
    -- (2) Static (2, 1) blocks benign asymmetric burst at every reachable state
    (∀ s t, Reach staticPartitionProcess asyncLeaseInit s →
      ¬ staticPartitionProcess.step s (.setLoad true .heavy) t) ∧
    -- (3) Dynamic epoch-fenced contract safely executes Agent 1's benign burst (0 + 2 = 2 <= 3)
    (∃ sBurst,
      Trace fencedLeaseProcess asyncLeaseInit
        [.sendGrant false, .deliver ⟨true, 1⟩, .setLoad true .heavy] sBurst ∧
      sBurst.a0.drawn = 0 ∧ sBurst.a1.drawn = 2 ∧ sBurst.floor ∧ sBurst.inFlight ≠ []) ∧
    -- (4) Honest handoff latency & message cost: Agent 1 cannot burst after 0 or 1 prior step,
    --     and any reachable state holding Agent 1's lease has non-empty in-flight traffic
    ((∀ s₁, ¬ fencedLeaseProcess.step asyncLeaseInit (.setLoad true .heavy) s₁) ∧
      (∀ a s₁ s₂, fencedLeaseProcess.step asyncLeaseInit a s₁ →
        ¬ fencedLeaseProcess.step s₁ (.setLoad true .heavy) s₂) ∧
      (∀ s, Reach fencedLeaseProcess asyncLeaseInit s →
        s.a1.hasLease = true → s.inFlight ≠ [])) ∧
    -- (5) Honest fencing cost: omitting epoch fence breaks floor
    ¬ ViabilityKernel unfencedLeaseProcess AsyncLeaseState.floor asyncLeaseInit := by
  have hStatInv : Invariant staticPartitionProcess StaticPartitionInv := by
    intro s act t hSt ⟨h0, h1, hInf⟩
    cases act with
    | setLoad who d =>
      cases who with
      | false =>
        obtain ⟨hd, hEq⟩ := hSt; subst hEq
        exact ⟨hd, h1, hInf⟩
      | true =>
        obtain ⟨hd, hEq⟩ := hSt; subst hEq
        exact ⟨h0, hd, hInf⟩
    | sendGrant _ => exact False.elim hSt
    | retryGrant _ => exact False.elim hSt
    | deliver _ => exact False.elim hSt
  have hStat0 : StaticPartitionInv asyncLeaseInit := ⟨Nat.zero_le 2, Nat.zero_le 1, rfl⟩
  have hStatViab : ViabilityKernel staticPartitionProcess AsyncLeaseState.floor asyncLeaseInit :=
    fun s hR =>
      let hS := hStatInv.reach hR hStat0
      Nat.add_le_add hS.1 hS.2.1
  have hStatNoMsg : ∀ s, Reach staticPartitionProcess asyncLeaseInit s → s.inFlight = [] :=
    fun s hR => (hStatInv.reach hR hStat0).2.2
  have hStatA0Burst : ∃ s₀', staticPartitionProcess.step asyncLeaseInit (.setLoad false .heavy) s₀' :=
    ⟨⟨⟨0, true, 2, 0⟩, ⟨0, false, 0, 0⟩, []⟩, Nat.le_refl 2, rfl⟩
  have hStatBlocks : ∀ s t, Reach staticPartitionProcess asyncLeaseInit s →
      ¬ staticPartitionProcess.step s (.setLoad true .heavy) t :=
    fun _ _ _ ⟨hd, _⟩ => Nat.not_succ_le_self 1 hd
  let pkt1 : LeasePacket := ⟨true, 1⟩
  let s1 : AsyncLeaseState := ⟨⟨1, false, 0, 1⟩, ⟨0, false, 0, 0⟩, [pkt1]⟩
  let s2 : AsyncLeaseState := ⟨⟨1, false, 0, 1⟩, ⟨1, true, 0, 0⟩, [pkt1]⟩
  let s3 : AsyncLeaseState := ⟨⟨1, false, 0, 1⟩, ⟨1, true, 2, 0⟩, [pkt1]⟩
  have hBurstTr : Trace fencedLeaseProcess asyncLeaseInit
      [.sendGrant false, .deliver ⟨true, 1⟩, .setLoad true .heavy] s3 := by
    refine .cons (m := s1) ⟨⟨rfl, Nat.zero_le 1⟩, rfl⟩ ?_
    refine .cons (m := s2) ⟨.head _, by
      change s2 = if (0 : Nat) < 1 then s2 else s1
      rw [if_pos (Nat.succ_pos 0)]⟩ ?_
    exact .cons (m := s3) ⟨Nat.le_refl 2, rfl⟩ (.nil s3)
  have hNo1Step : ∀ s₁, ¬ fencedLeaseProcess.step asyncLeaseInit (.setLoad true .heavy) s₁ :=
    fun _ ⟨hd, _⟩ => Nat.not_succ_le_self 1 hd
  have hNo2Step : ∀ a s₁ s₂, fencedLeaseProcess.step asyncLeaseInit a s₁ →
      ¬ fencedLeaseProcess.step s₁ (.setLoad true .heavy) s₂ := by
    intro a s₁ s₂ hStep1 hStep2
    have hNotLease : s₁.a1.hasLease = false := by
      cases a with
      | setLoad who d =>
        obtain ⟨_, hEq⟩ := hStep1; subst hEq
        cases who <;> rfl
      | sendGrant who =>
        obtain ⟨⟨hHas, _⟩, hEq⟩ := hStep1; subst hEq
        cases who with
        | false => rfl
        | true => exact Bool.noConfusion hHas
      | retryGrant who =>
        obtain ⟨_, hPos, _⟩ := hStep1
        cases who <;> exact False.elim (Nat.lt_irrefl 0 hPos)
      | deliver pkt =>
        exact nomatch hStep1.1
    obtain ⟨hd, _⟩ := hStep2
    change (2 : Nat) ≤ (if s₁.a1.hasLease = true then 2 else 1) at hd
    rw [hNotLease] at hd
    exact Nat.not_succ_le_self 1 hd
  have hMsgReqInv : Invariant fencedLeaseProcess (fun s => s.a1.hasLease = true → s.inFlight ≠ []) := by
    intro s a t hSt hInv hHas1 hEmpty
    cases a with
    | setLoad who d =>
      obtain ⟨_, hEq⟩ := hSt; subst hEq
      cases who with
      | false => exact hInv hHas1 hEmpty
      | true => exact hInv hHas1 hEmpty
    | sendGrant who =>
      obtain ⟨_, hEq⟩ := hSt; subst hEq
      exact nomatch hEmpty
    | retryGrant who =>
      obtain ⟨_, _, hEq⟩ := hSt; subst hEq
      exact nomatch hEmpty
    | deliver pkt =>
      obtain ⟨hMem, hDel⟩ := hSt
      cases Nat.decLt (s.get pkt.dst).epoch pkt.epoch with
      | isTrue hLt =>
        rw [if_pos hLt] at hDel; subst hDel
        have hInf : s.inFlight = [] := by cases hD : pkt.dst <;> (rw [hD] at hEmpty; exact hEmpty)
        rw [hInf] at hMem
        exact nomatch hMem
      | isFalse hNotLt =>
        rw [if_neg hNotLt] at hDel; subst hDel
        exact hInv hHas1 hEmpty
  have hMsgReq : ∀ s, Reach fencedLeaseProcess asyncLeaseInit s →
      s.a1.hasLease = true → s.inFlight ≠ [] :=
    fun s hR => hMsgReqInv.reach hR (fun h => Bool.noConfusion h)
  refine ⟨⟨hStatViab, hStatNoMsg, hStatA0Burst⟩, hStatBlocks,
    ⟨s3, hBurstTr, rfl, rfl, Nat.le_succ 2, fun h => nomatch h⟩,
    ⟨hNo1Step, hNo2Step, hMsgReq⟩, staleEpochBreaksAsyncCompat.2.2⟩

end StaticBaseline

/-! ## 5. Asynchronous Crash / FLP Obstruction Boundary -/

section CrashBoundary

/-- **Asynchronous Crash Obstruction for Coordinated Freedom Rights
(`asyncCrashObstructionForCoordinatedRights`):**
Separates the live-agent delay/reordering regime (restored by `localEpochContractRestoresAsyncCompat`)
from the crash-fault coordination wall, directly reusing `AsyncInterleaving`:
1. In the non-vacuous `n = 3, f = 1` regime (`n > 2f`), synchronous two-round flood-set consensus
   preserves agreement and non-trivial validity (`ViabilityKernel`) and decides unanimously under
   every one-crash schedule;
2. In the exact same `n = 3, f = 1` regime, no deterministic asynchronous protocol satisfies
   `DecisionMonotone`, `AsyncAgreement`, `AsyncValidity`, `OneCrashLive`, and fair-round
   termination `FairMustDecide` across all binary initial inputs;
3. More generally, for every `n >= 2` (with `n = 2` lying in the `n <= 2f` partition regime),
   no deterministic asynchronous protocol satisfies all five properties simultaneously. -/
theorem asyncCrashObstructionForCoordinatedRights :
    (∀ init : Fin 3 → Bool,
      let s₀ := sync3Init init
      ViabilityKernel sync3FloodProcess (sync3Safe init) s₀ ∧
      ∀ a₀ a₁ : Sync3AdvAct,
        let s₁ := sync3StepFn s₀ a₀
        let s₂ := sync3StepFn s₁ a₁
        sync3FloodProcess.step s₀ a₀ s₁ ∧
        sync3FloodProcess.step s₁ a₁ s₂ ∧
        sync3Safe init s₂ ∧
        ∃ b : Bool, ∀ p : Fin 3, sync3Alive s₂.crashed p = true → (s₂.loc p).dec = some b) ∧
    (∀ {St Msg : Type} [DecidableEq Msg] (P : FlpProto 3 St Msg),
      DecisionMonotone P → AsyncAgreement P → AsyncValidity P → OneCrashLive P →
      ¬ ∀ init : Fin 3 → Bool, FairMustDecide P (initCfg P init)) ∧
    (∀ {n : Nat} {St : Type u} {Msg : Type v} [DecidableEq Msg],
      2 ≤ n → ∀ (P : FlpProto n St Msg),
      DecisionMonotone P → AsyncAgreement P → AsyncValidity P → OneCrashLive P →
      ¬ ∀ init : Fin n → Bool, FairMustDecide P (initCfg P init)) :=
  ⟨class7AsyncEscapesSyncViabilityWitness.1,
   class7AsyncEscapesSyncViabilityWitness.2,
   fun hn P hM hA hV hC => flpAsyncConsensusImpossibility hn P hM hA hV hC⟩

end CrashBoundary

end Dao.Alignment.Theory.AsyncDecentralizedCompat
