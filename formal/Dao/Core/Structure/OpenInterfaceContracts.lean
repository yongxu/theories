import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.OneOperator

set_option genInjectivity false
set_option autoImplicit false

/-!
# Open Interface Contracts, Composition, and Live Component Replacement

**Main theorem.** `closeContractKernel`: closing any `OpenComponent` carrying an
`InterfaceContract` onto a monotone coupled boundary substrate certifies permanent
`ViabilityKernel` above the floor `x_crit` whenever environment draw is bounded, observation
detects drops below warning level, the alarm channel fires reliably within the silence bound, the
post-adaptation budget keeps `x_crit` viable, and both warning and initial margins hold. Because
`ViabilityKernel` is universal reachable-state safety without progress, admissibility permits
deadlock or disturbance narrowing (for example, `closedAdm` requires tolerance for every
observation/alarm pair, so narrowing `tol` can remove ordinary steps while preserving safety).

**Main theorem.** `replaceContractViable`: replacing any `(C, cC, obs)` with a structurally
different `(C', cC', obs')` satisfying `ContractRefines` preserves `closeContractKernel`
(sufficient only; contract refinement is not claimed to be necessary, and imposes no tolerance
preservation, so a replacement may narrow `tol` to empty ordinary transitions while remaining safe).

**Main theorem.** `rewriteStepViable`: along `ReconfigProcess`, which permits at most one
admissible mid-run swap from `A` to a heterogeneous `A'` (requiring a target state `s'` with
`cA'.K s'` and `cA'.eta s' ≤ cA.eta st₁.2`, without proving such a state exists) while preserving
the substrate state verbatim, the active phase's `closedGuard` and `ViabilityKernel` hold
throughout.

**Main theorem.** `widenInterfaceHealsBlindness`: pairs two contrasting witnesses with different
draw permissions — under a narrow `Unit` interface, any pair of rules forced to draw at least `1`
each drives the substrate from `6` to `0` in `6` steps; under the widened interface exposing drops
below `8` (already triggered at start `6 < 8`), components permitted to drop their draw to `0`
maintain permanent `ViabilityKernel` (with universal tolerance and admissibility, avoiding deadlock
vacuity). Because draw permissions differ across the two witnesses, this theorem does not isolate
the causal benefit of observation widening on its own.

**Main theorem.** `closeContractLive`, `replaceContractLive`, and `rewriteStepLive`: pair
`ViabilityKernel` safety with perpetual reachability-progress (`CanStep` at every reachable state)
under explicit non-blocking admissibility (`NonBlockingAdm`), tolerance-preserving refinement
(`ContractRefinesLive`), and (for `rewriteStepLive`) an explicit target-existence witness ensuring
that a live mid-run swap is always enabled from every reachable phase-1 state.
`replaceContractDropsTolDeadlocks` is a sharpness counterexample showing that bare
`ContractRefines` without tolerance preservation allows replacing a live contract with one whose
`closedProcess` has zero enabled steps while `replaceContractViable` still succeeds.

**Main theorem.** `widenInterfacePureObsSeparation`: isolates pure observation widening using an
identical `coupledStep` process (`PureObsWitness.pureObsProc`), identical action set `Bool`
(`false` = draw `0`, `true` = draw `1`), monotone regeneration (`PureObsWitness.gSub`,
`PureObsWitness.gSubRises`), and guard `4 ≤ x ∧ x ≤ 7` across all observers. Both the blind `Unit`
observer and the guard-aware observer (`PureObsWitness.obsNarrowWithGuard`) fail
`Dao.Core.Kernel.OneOperator.CanKeep` at `4` and `7`, whereas adding the single threshold bit
`Nat.blt x 6` (`PureObsWitness.obsWide`) achieves `CanKeep` at `4` and `7` (in fact across all of
`4 ≤ x ∧ x ≤ 7`). Because `OneOperator.CanKeep` requires every state in an accepted observation
fiber to satisfy the guard, both `obsNarrowWithGuard` and `obsWide` carry the same guard bit;
`PureObsWitness.pureObsPlainBltFails` records that bare `Nat.blt x 6` on `Nat` fails `CanKeep`
since out-of-guard states `0` and `8` share its fibers.

Restores core open-interface contract, horizontal composition, contract refinement, live
reconfiguration, and interface-widening results from the archived Becoming/OpenComposition.lean
module in `archive/v1-final`, building on `Arithmetic.natMax`, `Arithmetic.subAntitone`,
`Arithmetic.leSubOfAddLe`, `Arithmetic.addMulSplit`, `Unfolding.Process`, `Unfolding.Invariant`,
`Fixpoint.ViabilityCert`, `Fixpoint.ViabilityKernel`, `JointKernel.CanStep`, and
`OneOperator.CanKeep`.

1. **Coupled indexed substrate and countdown margin step** (§1): `coupledStep`, `Rises`,
   `coupledStepMono`, `coupledStepAntitoneDraw`, `coupledStepGeSub`, `effFloor`,
   `effFloorOfTrue`, `effFloorOfFalse`, `effFloorLeOfMargin`, `scopedSubstrateMarginStep`,
   `substrateMarginStep`, and `closedMarginCert`.
2. **Open components, loops, and interface contracts** (§2): `disturbed`,
   `certificateDisturbedIff`, `OpenComponent`, `OpenLoop`, `LoopCertificate`,
   `OpenComponent.ofOpenLoop`, `OpenComponent.toOpenLoop`, `InterfaceContract`, and
   `InterfaceContract.ofLoopCertificate`.
3. **Composition and closed-loop viability** (§3): `OpenComponent.compose`, `composeContract`,
   `closedStepWith`, `closedStep`, `closedAdm`, `closedProcess`, `closedGuard`, `closedInv`,
   `closeContractWithViable`, `closeContractViable`, `closeContractKernel`, and
   `composeCloseInterchange`.
4. **Contract refinement, heterogeneous replacement, and live rewrite** (§4): `ContractRefines`,
   `replaceContractViable`, `contractRefinesComposeLeft`, `contractRefinesComposeRight`,
   `replaceLeftViable`, `ReconfigAct`, `ReconfigProcess`, `rewriteStepViable`,
   `ReversibleReconfigAct`, `ReversibleReconfigProcess`, and `reversibleReconfigViable`.
5. **Interface widening witness** (§5): `orbit`, `WideningWitness` (`gShared`, `gSharedRises`,
   `narrowBlindCrashes`, `widenedAgent`, `widenedContract`, `widenedHealsKernel`), and
   `widenInterfaceHealsBlindness`.
6. **Non-blocking live progress and sharpness counterexample** (§6): `NonBlockingAdm`,
   `nonBlockingImpliesCanStep`, `ContractRefinesLive`, `closeContractLive`, `replaceContractLive`,
   `replaceContractDropsTolDeadlocks`, and `rewriteStepLive`.
7. **Pure observation widening separation** (§7): `PureObsWitness` (`gSub`, `gSubRises`,
   `pureObsDraw`, `pureObsGuard`, `pureObsProc`, `inGuardBool`, `obsNarrow`,
   `obsNarrowWithGuard`, `obsWide`, `obsPlainBlt`, `pureObsTriple`, `pureObsPlainBltFails`), and
   `widenInterfacePureObsSeparation`.

What was intentionally omitted from the archive (illustrative, not exhaustive): the general
signal-polymorphic open-port wrapper, boundary hiding and structural/contract equivalences, right-slot
replacement helper, multi-agent list folds, the zero-silence channel, constant-drawer and countdown
examples, the hidden-coupling interchange counter-model, and Part 5 lax multi-scale simulation
composition.
-/

namespace Dao.Core.Structure.OpenInterfaceContracts

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator

/-! ## 0. Small constructive helpers -/

private theorem eqZeroOfLeZero : ∀ {n : Nat}, n ≤ 0 → n = 0
  | 0, _ => rfl
  | _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)

private theorem boolOrTrueRight : ∀ b : Bool, (b || true) = true
  | false => rfl
  | true => rfl

private theorem natBltTrueOfLt {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  unfold Nat.blt
  show Nat.ble (a + 1) b = true
  exact Nat.ble_eq_true_of_le h

private theorem natMaxEqRight {a b : Nat} (h : a ≤ b) : natMax a b = b :=
  if_pos h

private theorem natMaxEqLeft {a b : Nat} (h : ¬ a ≤ b) : natMax a b = a :=
  if_neg h

private theorem addCommLe {a b c : Nat} (h : a + b ≤ c) : b + a ≤ c :=
  Nat.le_trans (Nat.le_of_eq (Nat.add_comm b a)) h

private theorem leAddAssoc {a b c d : Nat} (h : a + (b + c) ≤ d) : (a + b) + c ≤ d :=
  Nat.le_trans (Nat.le_of_eq (Nat.add_assoc a b c)) h

private theorem zeroLeAny (n : Nat) : 0 ≤ n := Nat.zero_le n

/-! ## 1. Coupled indexed substrate and countdown margin step -/

/-- A coupled indexed substrate step after whole-state draw `H` and regeneration `G`. -/
def coupledStep {ι : Type} (G : ι → (ι → Nat) → Nat) (H x : ι → Nat) (j : ι) : Nat :=
  (x j - H j) + G j (fun k => x k - H k)

/-- Monotonicity of a regeneration rule with respect to the pointwise order on post-draw states. -/
def Rises {ι : Type} (g : (ι → Nat) → Nat) : Prop :=
  ∀ e₁ e₂ : ι → Nat, (∀ k, e₁ k ≤ e₂ k) → g e₁ ≤ g e₂

/-- Monotonicity of the coupled indexed substrate step in the state `x`. -/
theorem coupledStepMono {ι : Type} {G : ι → (ι → Nat) → Nat}
    (rises : ∀ i, Rises (G i)) (H : ι → Nat) {x y : ι → Nat}
    (below : ∀ i, x i ≤ y i) (j : ι) :
    coupledStep G H x j ≤ coupledStep G H y j := by
  have leftBelow : ∀ k, x k - H k ≤ y k - H k := fun k => Nat.sub_le_sub_right (below k) (H k)
  exact Nat.add_le_add (leftBelow j) (rises j _ _ leftBelow)

/-- Antitonicity of the coupled indexed substrate step in the draw `H`. -/
theorem coupledStepAntitoneDraw {ι : Type} {G : ι → (ι → Nat) → Nat}
    (rises : ∀ i, Rises (G i)) {H H' : ι → Nat}
    (hle : ∀ j, H j ≤ H' j) (x : ι → Nat) (j : ι) :
    coupledStep G H' x j ≤ coupledStep G H x j := by
  have leftBelow : ∀ k, x k - H' k ≤ x k - H k := fun k => subAntitone (x k) (hle k)
  exact Nat.add_le_add (leftBelow j) (rises j _ _ leftBelow)

/-- Each coupled indexed substrate step is at least what remains after the draw `H`. -/
theorem coupledStepGeSub {ι : Type} (G : ι → (ι → Nat) → Nat) (H x : ι → Nat) (j : ι) :
    x j - H j ≤ coupledStep G H x j :=
  Nat.le_add_right _ _

/-- Effective floor: `x_crit j` on in-scope sites, `0` elsewhere. -/
def effFloor {ι : Type} (inScope : ι → Bool) (x_crit : ι → Nat) (j : ι) : Nat :=
  cond (inScope j) (x_crit j) 0

theorem effFloorOfTrue {ι : Type} {inScope : ι → Bool} {x_crit : ι → Nat} {j : ι}
    (hj : inScope j = true) : effFloor inScope x_crit j = x_crit j :=
  congrArg (fun b => cond b (x_crit j) 0) hj

theorem effFloorOfFalse {ι : Type} {inScope : ι → Bool} {x_crit : ι → Nat} {j : ι}
    (hj : inScope j = false) : effFloor inScope x_crit j = 0 :=
  congrArg (fun b => cond b (x_crit j) 0) hj

theorem effFloorLeOfMargin {ι : Type} {inScope : ι → Bool} {x_crit extra x : ι → Nat}
    (margin : ∀ j, inScope j = true → x_crit j + extra j ≤ x j) (j : ι) :
    effFloor inScope x_crit j ≤ x j := by
  cases hj : inScope j with
  | false => exact Nat.le_trans (Nat.le_of_eq (effFloorOfFalse hj)) (zeroLeAny _)
  | true =>
    exact Nat.le_trans (Nat.le_of_eq (effFloorOfTrue hj))
      (Nat.le_trans (Nat.le_add_right _ _) (margin j hj))

/-- Scoped countdown-margin step: pre-draw bounds, warning margin, and lag margin are required only
on in-scope sites, while the zero-lag safe-draw bound remains global and post-countdown recovery is
read on the effective floor. -/
theorem scopedSubstrateMarginStep {ι : Type}
    {G : ι → (ι → Nat) → Nat}
    (G_rises : ∀ j, Rises (G j))
    (inScope : ι → Bool)
    {H preTotal H_safe x_crit warnLevel x : ι → Nat}
    {curLag nextEta maxLag : Nat}
    (H_le_pre : ∀ j, inScope j = true → H j ≤ preTotal j)
    (nextEta_le_max : nextEta ≤ maxLag)
    (post_viable : ∀ j, effFloor inScope x_crit j ≤
      coupledStep G H_safe (effFloor inScope x_crit) j)
    (warn_margin : ∀ j, inScope j = true → x_crit j + (maxLag + 1) * preTotal j ≤ warnLevel j)
    (margin : ∀ j, inScope j = true → x_crit j + curLag * preTotal j ≤ x j)
    (j : ι) (hj : inScope j = true)
    (onWarn : x j < warnLevel j →
      (curLag = 0 → nextEta = 0 ∧ ∀ k, H k ≤ H_safe k) ∧
      (0 < curLag → nextEta + 1 ≤ curLag)) :
    x_crit j + nextEta * preTotal j ≤ coupledStep G H x j := by
  cases Nat.lt_or_ge (x j) (warnLevel j) with
  | inr aboveWarn =>
    have expandMax : (maxLag + 1) * preTotal j = maxLag * preTotal j + preTotal j := by
      rw [addMulSplit maxLag 1 (preTotal j), Nat.one_mul]
    have lagMul : nextEta * preTotal j + preTotal j ≤ (maxLag + 1) * preTotal j :=
      Nat.le_trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right (preTotal j) nextEta_le_max) (preTotal j))
        (Nat.le_of_eq expandMax.symm)
    have enough : x_crit j + nextEta * preTotal j + preTotal j ≤ x j :=
      Nat.le_trans
        (leAddAssoc (Nat.add_le_add_left lagMul (x_crit j)))
        (Nat.le_trans (warn_margin j hj) aboveWarn)
    exact Nat.le_trans (leSubOfAddLe (addCommLe enough))
      (Nat.le_trans (subAntitone (x j) (H_le_pre j hj))
        (coupledStepGeSub G H x j))
  | inl belowWarn =>
    have hWarn := onWarn belowWarn
    cases hCur : curLag with
    | zero =>
      match hWarn.1 hCur with
      | ⟨hNext0, H_le_safe⟩ =>
        have effAll : ∀ k, effFloor inScope x_crit k ≤ x k :=
          effFloorLeOfMargin (extra := fun k => curLag * preTotal k) margin
        have stepSafe : effFloor inScope x_crit j ≤ coupledStep G H x j :=
          Nat.le_trans (post_viable j)
            (Nat.le_trans
              (coupledStepMono G_rises H_safe effAll j)
              (coupledStepAntitoneDraw G_rises H_le_safe x j))
        have lhs : x_crit j + nextEta * preTotal j = x_crit j := by
          rw [hNext0, Nat.zero_mul, Nat.add_zero]
        exact Nat.le_trans (Nat.le_of_eq lhs)
          (Nat.le_trans (Nat.le_of_eq (effFloorOfTrue hj).symm) stepSafe)
    | succ pred =>
      have nextDown : nextEta + 1 ≤ curLag :=
        hWarn.2 (hCur ▸ Nat.succ_pos pred)
      have expand : (nextEta + 1) * preTotal j = nextEta * preTotal j + preTotal j := by
        rw [addMulSplit nextEta 1 (preTotal j), Nat.one_mul]
      have mulDown : nextEta * preTotal j + preTotal j ≤ curLag * preTotal j :=
        Nat.le_trans (Nat.le_of_eq expand.symm) (Nat.mul_le_mul_right (preTotal j) nextDown)
      have enough : x_crit j + nextEta * preTotal j + preTotal j ≤ x j :=
        Nat.le_trans
          (leAddAssoc (Nat.add_le_add_left mulDown (x_crit j)))
          (hCur ▸ margin j hj)
      exact Nat.le_trans (leSubOfAddLe (addCommLe enough))
        (Nat.le_trans (subAntitone (x j) (H_le_pre j hj))
          (coupledStepGeSub G H x j))

/-- Unscoped countdown-margin step across every site `j : ι`. -/
theorem substrateMarginStep {ι : Type}
    {G : ι → (ι → Nat) → Nat}
    (G_rises : ∀ j, Rises (G j))
    {H preTotal H_safe x_crit warnLevel x : ι → Nat}
    {curLag nextEta maxLag : Nat}
    (H_le_pre : ∀ j, H j ≤ preTotal j)
    (nextEta_le_max : nextEta ≤ maxLag)
    (post_viable : ∀ j, x_crit j ≤ coupledStep G H_safe x_crit j)
    (warn_margin : ∀ j, x_crit j + (maxLag + 1) * preTotal j ≤ warnLevel j)
    (margin : ∀ j, x_crit j + curLag * preTotal j ≤ x j)
    (j : ι)
    (onWarn : x j < warnLevel j →
      (curLag = 0 → nextEta = 0 ∧ ∀ k, H k ≤ H_safe k) ∧
      (0 < curLag → nextEta + 1 ≤ curLag)) :
    x_crit j + nextEta * preTotal j ≤ coupledStep G H x j :=
  scopedSubstrateMarginStep G_rises (fun _ => true) (fun k _ => H_le_pre k) nextEta_le_max
    post_viable (fun k _ => warn_margin k) (fun k _ => margin k) j rfl onWarn

/-- General countdown-margin closure certificate yielding `ViabilityCert` over a coupled
indexed substrate. -/
theorem closedMarginCert {σ Act ι : Type}
    {P : Process σ Act} {G : ι → (ι → Nat) → Nat}
    (G_rises : ∀ k, Rises (G k))
    {stock : σ → ι → Nat} {eta : σ → Nat} {Side Guard : σ → Prop}
    {preTotal H_safe x_crit warnLevel : ι → Nat} {maxLag : Nat}
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (warn_margin : ∀ k, x_crit k + (maxLag + 1) * preTotal k ≤ warnLevel k)
    (within : ∀ st, Side st → (∀ k, x_crit k ≤ stock st k) → Guard st)
    (step_ok : ∀ st act st', P.step st act st' →
      Side st → (∀ k, x_crit k + eta st * preTotal k ≤ stock st k) →
      Side st' ∧ eta st' ≤ maxLag ∧
      ∃ H : ι → Nat,
        (∀ k, stock st' k = coupledStep G H (stock st) k) ∧
        (∀ k, H k ≤ preTotal k) ∧
        (∀ k, stock st k < warnLevel k →
          (eta st = 0 → eta st' = 0 ∧ ∀ j, H j ≤ H_safe j) ∧
          (0 < eta st → eta st' + 1 ≤ eta st))) :
    ViabilityCert P Guard
      (fun st => Side st ∧ ∀ k, x_crit k + eta st * preTotal k ≤ stock st k) :=
  ⟨fun st ⟨hS, hM⟩ => within st hS (fun k => Nat.le_trans (Nat.le_add_right _ _) (hM k)),
   fun st act st' hstep ⟨hS, hM⟩ =>
     match step_ok st act st' hstep hS hM with
     | ⟨hS', hEta, _, hEq, hPre, hWarn⟩ =>
       ⟨hS', fun k =>
         Nat.le_trans
           (substrateMarginStep G_rises hPre hEta post_viable warn_margin hM k (hWarn k))
           (Nat.le_of_eq (hEq k).symm)⟩⟩

/-! ## 2. Open components, open loops, and interface contracts -/

/-- A deterministic step function restricted to admissible disturbances `adm`. -/
def disturbed {S M : Type} (stepFn : S → M → S) (adm : M → Prop) : Process S M where
  step s m s' := adm m ∧ s' = stepFn s m

/-- Characterization of `ViabilityCert` for a `disturbed` transition process. -/
theorem certificateDisturbedIff {S M : Type} {stepFn : S → M → S} {adm : M → Prop}
    {guard K : S → Prop} :
    ViabilityCert (disturbed stepFn adm) guard K ↔
      (∀ s, K s → guard s) ∧ (∀ s m, adm m → K s → K (stepFn s m)) :=
  ⟨fun c => ⟨c.within, fun s m hm hs => c.closed s m (stepFn s m) ⟨hm, rfl⟩ hs⟩,
   fun ⟨w, cl⟩ => ⟨w, fun s m _ ⟨hm, heq⟩ hs => heq ▸ cl s m hm hs⟩⟩

/-- An open adaptive component separating private substrate ports `Int` from exposed boundary
ports `Ext` along which components compose. -/
structure OpenComponent (S Obs Dist Int Ext : Type) where
  next : S → Obs × Bool → Dist → S
  drawInt : S → Int → Nat
  drawExt : S → Ext → Nat
  emitAlarm : S → Obs → Bool
  silenceLoad : S → Nat
  favours : S → Prop

/-- The disturbed transition process of an `OpenComponent`. -/
def OpenComponent.process {S Obs Dist Int Ext : Type}
    (C : OpenComponent S Obs Dist Int Ext) (tol : Obs × Bool → Dist → Prop) :
    Process S ((Obs × Bool) × Dist) :=
  disturbed (fun s m => C.next s m.1 m.2) (fun m => tol m.1 m.2)

/-- An open adaptive loop interacting with a substrate via observations `Obs`, an external alarm
`Bool`, and disturbances `Dist`. -/
structure OpenLoop (S Obs Dist ι : Type) where
  next : S → Obs × Bool → Dist → S
  draw : S → ι → Nat
  emitAlarm : S → Obs → Bool
  silenceLoad : S → Nat
  favours : S → Prop

/-- The disturbed transition process of an `OpenLoop`. -/
def OpenLoop.process {S Obs Dist ι : Type} (L : OpenLoop S Obs Dist ι)
    (tol : Obs × Bool → Dist → Prop) : Process S ((Obs × Bool) × Dist) :=
  disturbed (fun s m => L.next s m.1 m.2) (fun m => tol m.1 m.2)

/-- An assume-guarantee certificate for an `OpenLoop` from `init`, certifying pre-adaptation draw
bounds, silence bounds, warning-driven alarm emission, and bounded countdown `eta`. -/
structure LoopCertificate {S Obs Dist ι : Type}
    (L : OpenLoop S Obs Dist ι) (init : S) where
  tol : Obs × Bool → Dist → Prop
  warnObs : Obs → Prop
  preCap : ι → Nat
  postBudget : ι → Nat
  maxSilence : Nat
  maxLag : Nat
  K : S → Prop
  eta : S → Nat
  init_in : K init
  cert : ViabilityCert (L.process tol)
    (fun s => (∀ j, L.draw s j ≤ preCap j) ∧
              L.silenceLoad s ≤ maxSilence ∧
              (eta s = 0 → ¬ L.favours s ∧ ∀ j, L.draw s j ≤ postBudget j)) K
  eta_bound : ∀ s, K s → eta s ≤ maxLag
  emits_on_warn : ∀ s obs, K s → warnObs obs → L.emitAlarm s obs = true
  eta_alarm_step : ∀ s obs dist, tol (obs, true) dist → K s → 0 < eta s →
    eta (L.next s (obs, true) dist) < eta s
  eta_alarm_zero : ∀ s obs dist, tol (obs, true) dist → K s → eta s = 0 →
    eta (L.next s (obs, true) dist) = 0

/-- Lift an `OpenLoop` into an `OpenComponent` with no private ports (`Empty`). -/
def OpenComponent.ofOpenLoop {S Obs Dist ι : Type}
    (L : OpenLoop S Obs Dist ι) :
    OpenComponent S Obs Dist Empty ι where
  next := L.next
  drawInt _ e := Empty.elim e
  drawExt := L.draw
  emitAlarm := L.emitAlarm
  silenceLoad := L.silenceLoad
  favours := L.favours

/-- Forget the internal/external port split of an `OpenComponent` back to an `OpenLoop`
over `Sum Int Ext`. -/
def OpenComponent.toOpenLoop {S Obs Dist Int Ext : Type}
    (C : OpenComponent S Obs Dist Int Ext) :
    OpenLoop S Obs Dist (Sum Int Ext) where
  next := C.next
  draw s
    | .inl j => C.drawInt s j
    | .inr k => C.drawExt s k
  emitAlarm := C.emitAlarm
  silenceLoad := C.silenceLoad
  favours := C.favours

/-- Opaque assume-guarantee contract over an `OpenComponent` starting from `init`. -/
structure InterfaceContract {S Obs Dist Int Ext : Type}
    (C : OpenComponent S Obs Dist Int Ext) (init : S) where
  tol : Obs × Bool → Dist → Prop
  warnObs : Obs → Prop
  preCapInt : Int → Nat
  preCapExt : Ext → Nat
  postBudgetInt : Int → Nat
  postBudgetExt : Ext → Nat
  maxSilence : Nat
  maxLag : Nat
  K : S → Prop
  eta : S → Nat
  init_in : K init
  cert : ViabilityCert (C.process tol)
    (fun s => (∀ j, C.drawInt s j ≤ preCapInt j) ∧
              (∀ k, C.drawExt s k ≤ preCapExt k) ∧
              C.silenceLoad s ≤ maxSilence ∧
              (eta s = 0 → ¬ C.favours s ∧
                (∀ j, C.drawInt s j ≤ postBudgetInt j) ∧
                (∀ k, C.drawExt s k ≤ postBudgetExt k))) K
  eta_bound : ∀ s, K s → eta s ≤ maxLag
  emits_on_warn : ∀ s obs, K s → warnObs obs → C.emitAlarm s obs = true
  eta_alarm_step : ∀ s obs dist, tol (obs, true) dist → K s → 0 < eta s →
    eta (C.next s (obs, true) dist) < eta s
  eta_alarm_zero : ∀ s obs dist, tol (obs, true) dist → K s → eta s = 0 →
    eta (C.next s (obs, true) dist) = 0

/-- Lift a `LoopCertificate` onto `OpenComponent.ofOpenLoop`. -/
def InterfaceContract.ofLoopCertificate {S Obs Dist ι : Type}
    {L : OpenLoop S Obs Dist ι} {init : S}
    (cert : LoopCertificate L init) :
    InterfaceContract (OpenComponent.ofOpenLoop L) init where
  tol := cert.tol
  warnObs := cert.warnObs
  preCapInt e := Empty.elim e
  preCapExt := cert.preCap
  postBudgetInt e := Empty.elim e
  postBudgetExt := cert.postBudget
  maxSilence := cert.maxSilence
  maxLag := cert.maxLag
  K := cert.K
  eta := cert.eta
  init_in := cert.init_in
  cert := certificateDisturbedIff.mpr
    ⟨fun s hs =>
      let w := cert.cert.within s hs
      ⟨fun e => Empty.elim e, w.1, w.2.1, fun h0 =>
        let p := w.2.2 h0
        ⟨p.1, fun e => Empty.elim e, p.2⟩⟩,
     fun s m adm hs => cert.cert.closed s m _ ⟨adm, rfl⟩ hs⟩
  eta_bound := cert.eta_bound
  emits_on_warn := cert.emits_on_warn
  eta_alarm_step := cert.eta_alarm_step
  eta_alarm_zero := cert.eta_alarm_zero

/-! ## 3. Horizontal composition and closed-loop viability -/

/-- Horizontal gluing of two `OpenComponent`s along a shared exposed interface `Ext`, keeping
distinct internal states `S₁ × S₂` and separated private ports `Sum Int₁ Int₂`. -/
def OpenComponent.compose {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext : Type}
    (A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (B : OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext) :
    OpenComponent (S₁ × S₂) (Obs₁ × Obs₂) (Dist₁ × Dist₂) (Sum Int₁ Int₂) Ext where
  next s oa d := (A.next s.1 (oa.1.1, oa.2) d.1, B.next s.2 (oa.1.2, oa.2) d.2)
  drawInt s
    | .inl j₁ => A.drawInt s.1 j₁
    | .inr j₂ => B.drawInt s.2 j₂
  drawExt s k := A.drawExt s.1 k + B.drawExt s.2 k
  emitAlarm s oa := A.emitAlarm s.1 oa.1 || B.emitAlarm s.2 oa.2
  silenceLoad s := A.silenceLoad s.1 + B.silenceLoad s.2
  favours s := A.favours s.1 ∨ B.favours s.2

/-- Horizontal composition of `InterfaceContract`s along `OpenComponent.compose`. -/
def composeContract {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext : Type}
    {A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext}
    {B : OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext}
    {init₁ : S₁} {init₂ : S₂}
    (cA : InterfaceContract A init₁)
    (cB : InterfaceContract B init₂) :
    InterfaceContract (OpenComponent.compose A B) (init₁, init₂) where
  tol oa d := cA.tol (oa.1.1, oa.2) d.1 ∧ cB.tol (oa.1.2, oa.2) d.2
  warnObs oa := cA.warnObs oa.1 ∨ cB.warnObs oa.2
  preCapInt
    | .inl j₁ => cA.preCapInt j₁
    | .inr j₂ => cB.preCapInt j₂
  preCapExt k := cA.preCapExt k + cB.preCapExt k
  postBudgetInt
    | .inl j₁ => cA.postBudgetInt j₁
    | .inr j₂ => cB.postBudgetInt j₂
  postBudgetExt k := cA.postBudgetExt k + cB.postBudgetExt k
  maxSilence := cA.maxSilence + cB.maxSilence
  maxLag := natMax cA.maxLag cB.maxLag
  K s := cA.K s.1 ∧ cB.K s.2
  eta s := natMax (cA.eta s.1) (cB.eta s.2)
  init_in := ⟨cA.init_in, cB.init_in⟩
  cert := certificateDisturbedIff.mpr
    ⟨fun s ⟨hA, hB⟩ =>
      let wA := cA.cert.within s.1 hA
      let wB := cB.cert.within s.2 hB
      ⟨fun j => match j with
         | .inl j₁ => wA.1 j₁
         | .inr j₂ => wB.1 j₂,
       fun k => Nat.add_le_add (wA.2.1 k) (wB.2.1 k),
       Nat.add_le_add wA.2.2.1 wB.2.2.1,
       fun hEta =>
         have hEtaA : cA.eta s.1 = 0 :=
           eqZeroOfLeZero (Nat.le_trans (leNatMaxLeft _ _) (Nat.le_of_eq hEta))
         have hEtaB : cB.eta s.2 = 0 :=
           eqZeroOfLeZero (Nat.le_trans (leNatMaxRight _ _) (Nat.le_of_eq hEta))
         let pA := wA.2.2.2 hEtaA
         let pB := wB.2.2.2 hEtaB
         ⟨fun fav => match fav with
            | .inl fA => pA.1 fA
            | .inr fB => pB.1 fB,
          fun j => match j with
            | .inl j₁ => pA.2.1 j₁
            | .inr j₂ => pB.2.1 j₂,
          fun k => Nat.add_le_add (pA.2.2 k) (pB.2.2 k)⟩⟩,
     fun s m adm ⟨hA, hB⟩ =>
       ⟨cA.cert.closed s.1 ((m.1.1.1, m.1.2), m.2.1) _ ⟨adm.1, rfl⟩ hA,
        cB.cert.closed s.2 ((m.1.1.2, m.1.2), m.2.2) _ ⟨adm.2, rfl⟩ hB⟩⟩
  eta_bound := fun s ⟨hA, hB⟩ =>
    natMaxLe
      (Nat.le_trans (cA.eta_bound s.1 hA) (leNatMaxLeft _ _))
      (Nat.le_trans (cB.eta_bound s.2 hB) (leNatMaxRight _ _))
  emits_on_warn := fun s oa ⟨hA, hB⟩ warn => by
    change (A.emitAlarm s.1 oa.1 || B.emitAlarm s.2 oa.2) = true
    cases warn with
    | inl wA =>
      rw [cA.emits_on_warn s.1 oa.1 hA wA]
      rfl
    | inr wB =>
      rw [cB.emits_on_warn s.2 oa.2 hB wB]
      exact boolOrTrueRight _
  eta_alarm_step := fun s oa d tol ⟨hA, hB⟩ pos => by
    have stepA : cA.eta (A.next s.1 (oa.1, true) d.1) <
        natMax (cA.eta s.1) (cB.eta s.2) := by
      cases hEA : cA.eta s.1 with
      | zero =>
        rw [hEA] at pos
        exact Nat.lt_of_le_of_lt (Nat.le_of_eq (cA.eta_alarm_zero s.1 oa.1 d.1 tol.1 hA hEA)) pos
      | succ pA =>
        rw [← hEA]
        exact Nat.lt_of_lt_of_le
          (cA.eta_alarm_step s.1 oa.1 d.1 tol.1 hA (by rw [hEA]; exact Nat.succ_pos pA))
          (leNatMaxLeft _ _)
    have stepB : cB.eta (B.next s.2 (oa.2, true) d.2) <
        natMax (cA.eta s.1) (cB.eta s.2) := by
      cases hEB : cB.eta s.2 with
      | zero =>
        rw [hEB] at pos
        exact Nat.lt_of_le_of_lt (Nat.le_of_eq (cB.eta_alarm_zero s.2 oa.2 d.2 tol.2 hB hEB)) pos
      | succ pB =>
        rw [← hEB]
        exact Nat.lt_of_lt_of_le
          (cB.eta_alarm_step s.2 oa.2 d.2 tol.2 hB (by rw [hEB]; exact Nat.succ_pos pB))
          (leNatMaxRight _ _)
    change natMax (cA.eta (A.next s.1 (oa.1, true) d.1))
        (cB.eta (B.next s.2 (oa.2, true) d.2)) <
      natMax (cA.eta s.1) (cB.eta s.2)
    cases Nat.decLe (cA.eta (A.next s.1 (oa.1, true) d.1))
        (cB.eta (B.next s.2 (oa.2, true) d.2)) with
    | isTrue le =>
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (natMaxEqRight le)) stepB
    | isFalse notLe =>
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (natMaxEqLeft notLe)) stepA
  eta_alarm_zero := fun s oa d tol ⟨hA, hB⟩ hEta => by
    have hEtaA : cA.eta s.1 = 0 :=
      eqZeroOfLeZero (Nat.le_trans (leNatMaxLeft _ _) (Nat.le_of_eq hEta))
    have hEtaB : cB.eta s.2 = 0 :=
      eqZeroOfLeZero (Nat.le_trans (leNatMaxRight _ _) (Nat.le_of_eq hEta))
    have zA := cA.eta_alarm_zero s.1 oa.1 d.1 tol.1 hA hEtaA
    have zB := cB.eta_alarm_zero s.2 oa.2 d.2 tol.2 hB hEtaB
    show natMax (cA.eta (A.next s.1 (oa.1, true) d.1))
        (cB.eta (B.next s.2 (oa.2, true) d.2)) = 0
    rw [zA, zB]
    rfl

/-- Closed step parameterized by an arbitrary alarm rule `alarmOf`. -/
def closedStepWith {S Obs Dist Int Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext)
    (obs : (Ext → Nat) → Obs)
    (alarmOf : S → Obs → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat)
    (st : (Ext → Nat) × S)
    (m : Env × Dist) :
    (Ext → Nat) × S :=
  let o := obs st.1
  let al := alarmOf st.2 o m.1
  let H := fun k => C.drawExt st.2 k + envDraw m.1 k
  (coupledStep G H st.1, C.next st.2 (o, al) m.2)

/-- Closed step of an `OpenComponent` coupled to a boundary substrate `G` through an observation
map `obs`, an alarm channel `channel`, and an environment draw `envDraw`. -/
def closedStep {S Obs Dist Int Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext)
    (obs : (Ext → Nat) → Obs)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat)
    (st : (Ext → Nat) × S)
    (m : Env × Dist) :
    (Ext → Nat) × S :=
  closedStepWith C obs (fun s o env => channel (C.emitAlarm s o) (C.silenceLoad s) env) G envDraw st m

/-- Admissible `(env, dist)` pairs under `jointAdm` and contract disturbance tolerance `c.tol`. -/
def closedAdm {S Obs Dist Int Ext Env : Type}
    {C : OpenComponent S Obs Dist Int Ext} {init : S}
    (c : InterfaceContract C init)
    (jointAdm : Env → Prop)
    (m : Env × Dist) : Prop :=
  jointAdm m.1 ∧ ∀ ob, c.tol ob m.2

/-- The closed-loop transition process coupling `C` and `c` onto substrate `G`. -/
def closedProcess {S Obs Dist Int Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext) {init : S}
    (c : InterfaceContract C init)
    (obs : (Ext → Nat) → Obs)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat)
    (jointAdm : Env → Prop) :
    Process ((Ext → Nat) × S) (Env × Dist) :=
  disturbed (closedStep C obs channel G envDraw) (closedAdm c jointAdm)

/-- Closed-loop guard: substrate remains at or above `x_crit` and all contract bounds hold. -/
def closedGuard {S Obs Dist Int Ext : Type}
    (C : OpenComponent S Obs Dist Int Ext) {init : S}
    (c : InterfaceContract C init)
    (x_crit : Ext → Nat)
    (st : (Ext → Nat) × S) : Prop :=
  (∀ k, x_crit k ≤ st.1 k) ∧
  (∀ j, C.drawInt st.2 j ≤ c.preCapInt j) ∧
  (∀ k, C.drawExt st.2 k ≤ c.preCapExt k) ∧
  C.silenceLoad st.2 ≤ c.maxSilence ∧
  (c.eta st.2 = 0 → ¬ C.favours st.2 ∧
    (∀ j, C.drawInt st.2 j ≤ c.postBudgetInt j) ∧
    (∀ k, C.drawExt st.2 k ≤ c.postBudgetExt k))

/-- Closed-loop inductive invariant carrying the countdown margin above `x_crit`. -/
def closedInv {S Obs Dist Int Ext : Type}
    {C : OpenComponent S Obs Dist Int Ext} {init : S}
    (c : InterfaceContract C init)
    (envCap x_crit : Ext → Nat)
    (st : (Ext → Nat) × S) : Prop :=
  c.K st.2 ∧ ∀ k, x_crit k + c.eta st.2 * (c.preCapExt k + envCap k) ≤ st.1 k

/-- Closing any `OpenComponent` carrying an `InterfaceContract` onto a monotone coupled boundary
substrate with an arbitrary alarm-firing rule `alarmOf` certifies permanent `ViabilityCert` under
bounded environment draw, warning detection, reliable alarm firing, viable post-adaptation budget,
and warning/initial margins. Because `ViabilityCert` is safety without progress, empty or narrowed
admissibility satisfies it vacuously. -/
theorem closeContractWithViable {S Obs Dist Int Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext) {init : S}
    (c : InterfaceContract C init)
    (obs : (Ext → Nat) → Obs)
    (alarmOf : S → Obs → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (obs_detects : ∀ x k, x k < warnLevel k → c.warnObs (obs x))
    (alarm_fires : ∀ s o env, jointAdm env → c.K s → c.warnObs o → alarmOf s o env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_budget : ∀ k, c.postBudgetExt k + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (c.maxLag + 1) * (c.preCapExt k + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k + c.eta init * (c.preCapExt k + envCap k) ≤ x₀ k) :
    closedInv c envCap x_crit (x₀, init) ∧
    ViabilityCert (disturbed (closedStepWith C obs alarmOf G envDraw) (closedAdm c jointAdm))
      (closedGuard C c x_crit) (closedInv c envCap x_crit) :=
  ⟨⟨c.init_in, init_margin⟩,
   closedMarginCert G_rises post_viable warn_margin
     (fun st hK hStock => ⟨hStock, c.cert.within st.2 hK⟩)
     (fun ⟨x, s⟩ ⟨env, dist⟩ st' ⟨⟨envOk, tolOk⟩, heq⟩ hK _ => by
       subst heq
       let o := obs x
       let al := alarmOf s o env
       have wS := c.cert.within s hK
       have hK' := c.cert.closed s ((o, al), dist) _ ⟨tolOk (o, al), rfl⟩ hK
       exact ⟨hK', c.eta_bound _ hK', fun k => C.drawExt s k + envDraw env k,
         fun _ => rfl, fun k => Nat.add_le_add (wS.2.1 k) (env_within env envOk k),
         fun k below =>
           have alTrue : al = true := alarm_fires s o env envOk hK (obs_detects x k below)
           ⟨fun h0 =>
              ⟨by
                 show c.eta (C.next s (o, al) dist) = 0
                 rw [alTrue]
                 exact c.eta_alarm_zero s o dist (tolOk (o, true)) hK h0,
               fun k' =>
                 Nat.le_trans
                   (Nat.add_le_add ((wS.2.2.2 h0).2.2 k') (env_within env envOk k'))
                   (post_budget k')⟩,
            fun pos => by
              show c.eta (C.next s (o, al) dist) + 1 ≤ c.eta s
              rw [alTrue]
              exact c.eta_alarm_step s o dist (tolOk (o, true)) hK pos⟩⟩)⟩

/-- Closing any `OpenComponent` carrying an `InterfaceContract` onto a monotone coupled boundary
substrate certifies permanent `ViabilityCert` above `x_crit` under bounded environment draw, warning
detection, reliable channel firing, viable post-adaptation budget, and warning/initial margins.
Because `ViabilityCert` is safety without progress, empty or narrowed admissibility satisfies it
vacuously. -/
theorem closeContractViable {S Obs Dist Int Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext) {init : S}
    (c : InterfaceContract C init)
    (obs : (Ext → Nat) → Obs)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (obs_detects : ∀ x k, x k < warnLevel k → c.warnObs (obs x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ c.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_budget : ∀ k, c.postBudgetExt k + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (c.maxLag + 1) * (c.preCapExt k + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k + c.eta init * (c.preCapExt k + envCap k) ≤ x₀ k) :
    closedInv c envCap x_crit (x₀, init) ∧
    ViabilityCert (closedProcess C c obs channel G envDraw jointAdm)
      (closedGuard C c x_crit) (closedInv c envCap x_crit) :=
  closeContractWithViable C c obs
    (fun s o env => channel (C.emitAlarm s o) (C.silenceLoad s) env) G envDraw envCap jointAdm
    env_within x_crit warnLevel H_safe x₀ obs_detects
    (fun s o env envOk hK hWarn => by
      show channel (C.emitAlarm s o) (C.silenceLoad s) env = true
      rw [c.emits_on_warn s o hK hWarn]
      exact channel_fires (C.silenceLoad s) env envOk (c.cert.within s hK).2.2.1)
    G_rises post_viable post_budget warn_margin init_margin

/-- Closing any `OpenComponent` carrying an `InterfaceContract` onto a monotone coupled boundary
substrate yields permanent `ViabilityKernel` above `x_crit` under bounded environment draw, warning
detection, reliable channel firing, viable post-adaptation budget, and warning/initial margins.
Because `ViabilityKernel` is safety without progress, empty or narrowed admissibility satisfies it
vacuously. -/
theorem closeContractKernel {S Obs Dist Int Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext) {init : S}
    (c : InterfaceContract C init)
    (obs : (Ext → Nat) → Obs)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (obs_detects : ∀ x k, x k < warnLevel k → c.warnObs (obs x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ c.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_budget : ∀ k, c.postBudgetExt k + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (c.maxLag + 1) * (c.preCapExt k + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k + c.eta init * (c.preCapExt k + envCap k) ≤ x₀ k) :
    ViabilityKernel (closedProcess C c obs channel G envDraw jointAdm)
      (closedGuard C c x_crit) (x₀, init) :=
  let res := closeContractViable C c obs channel G envDraw envCap jointAdm env_within
    x_crit warnLevel H_safe x₀ obs_detects channel_fires G_rises post_viable post_budget
    warn_margin init_margin
  res.2.kernel res.1

/-- Horizontal composition preserves closed substrate `ViabilityKernel` whenever either component's
warning triggers the shared channel and the boundary buffers cover combined lag and draw. -/
theorem composeCloseInterchange
    {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext Env : Type}
    (A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (B : OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext)
    {init₁ : S₁} {init₂ : S₂}
    (cA : InterfaceContract A init₁)
    (cB : InterfaceContract B init₂)
    (obs₁ : (Ext → Nat) → Obs₁)
    (obs₂ : (Ext → Nat) → Obs₂)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (obs_detects : ∀ x k, x k < warnLevel k →
      cA.warnObs (obs₁ x) ∨ cB.warnObs (obs₂ x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ cA.maxSilence + cB.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_budget : ∀ k, (cA.postBudgetExt k + cB.postBudgetExt k) + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k +
      (natMax cA.maxLag cB.maxLag + 1) *
        ((cA.preCapExt k + cB.preCapExt k) + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k +
      natMax (cA.eta init₁) (cB.eta init₂) *
        ((cA.preCapExt k + cB.preCapExt k) + envCap k) ≤ x₀ k) :
    ViabilityKernel
      (closedProcess (OpenComponent.compose A B) (composeContract cA cB)
        (fun x => (obs₁ x, obs₂ x)) channel G envDraw jointAdm)
      (closedGuard (OpenComponent.compose A B) (composeContract cA cB) x_crit)
      (x₀, (init₁, init₂)) :=
  closeContractKernel (OpenComponent.compose A B) (composeContract cA cB)
    (fun x => (obs₁ x, obs₂ x)) channel G envDraw envCap jointAdm env_within
    x_crit warnLevel H_safe x₀ obs_detects channel_fires G_rises post_viable post_budget
    warn_margin init_margin

/-! ## 4. Contract refinement, heterogeneous replacement, and live rewrite -/

/-- Contract refinement across potentially heterogeneous state types `S₁ ≠ S₂` and private port
types `Int₁ ≠ Int₂`, preserving boundary resource and lag commitments on `Ext`. -/
structure ContractRefines
    {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext : Type}
    {A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext}
    {A' : OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext}
    {init₁ : S₁} {init₂ : S₂}
    (cA : InterfaceContract A init₁)
    (cA' : InterfaceContract A' init₂)
    (obs₁ : (Ext → Nat) → Obs₁)
    (obs₂ : (Ext → Nat) → Obs₂)
    (warnLevel : Ext → Nat) : Prop where
  preCapExt_le : ∀ k, cA'.preCapExt k ≤ cA.preCapExt k
  postBudgetExt_le : ∀ k, cA'.postBudgetExt k ≤ cA.postBudgetExt k
  maxSilence_le : cA'.maxSilence ≤ cA.maxSilence
  maxLag_le : cA'.maxLag ≤ cA.maxLag
  init_eta_le : cA'.eta init₂ ≤ cA.eta init₁
  warn_preserved : ∀ x, cA.warnObs (obs₁ x) →
    (∃ k, x k < warnLevel k) → cA'.warnObs (obs₂ x)

/-- Sufficient condition: replacing any `(C, cC, obs)` with a refining `(C', cC', obs')` preserves
`closeContractKernel`. `ContractRefines` does not require tolerance preservation, so a replacement
may satisfy it while narrowing `tol` and eliminating ordinary transitions. -/
theorem replaceContractViable
    {S S' Obs Obs' Dist Dist' Int Int' Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext)
    (C' : OpenComponent S' Obs' Dist' Int' Ext)
    {init : S} {init' : S'}
    (cC : InterfaceContract C init)
    (cC' : InterfaceContract C' init')
    (obs : (Ext → Nat) → Obs)
    (obs' : (Ext → Nat) → Obs')
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (refines : ContractRefines cC cC' obs obs' warnLevel)
    (obs_detects : ∀ x k, x k < warnLevel k → cC.warnObs (obs x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ cC.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_allow : ∀ k, cC.postBudgetExt k + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (cC.maxLag + 1) * (cC.preCapExt k + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k + cC.eta init * (cC.preCapExt k + envCap k) ≤ x₀ k) :
    ViabilityKernel (closedProcess C' cC' obs' channel G envDraw jointAdm)
      (closedGuard C' cC' x_crit) (x₀, init') :=
  closeContractKernel C' cC' obs' channel G envDraw envCap jointAdm env_within
    x_crit warnLevel H_safe x₀
    (fun x k lt => refines.warn_preserved x (obs_detects x k lt) ⟨k, lt⟩)
    (fun load env adm le => channel_fires load env adm (Nat.le_trans le refines.maxSilence_le))
    G_rises post_viable
    (fun k => Nat.le_trans (Nat.add_le_add_right (refines.postBudgetExt_le k) _) (post_allow k))
    (fun k => Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul
      (Nat.succ_le_succ refines.maxLag_le) (Nat.add_le_add_right (refines.preCapExt_le k) _)) _)
      (warn_margin k))
    (fun k => Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul
      refines.init_eta_le (Nat.add_le_add_right (refines.preCapExt_le k) _)) _)
      (init_margin k))

/-- Lift `ContractRefines` across the left slot of `composeContract`. -/
theorem contractRefinesComposeLeft
    {S₁ S₁' S₂ Obs₁ Obs₁' Obs₂ Dist₁ Dist₁' Dist₂ Int₁ Int₁' Int₂ Ext : Type}
    {A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext}
    {A' : OpenComponent S₁' Obs₁' Dist₁' Int₁' Ext}
    {B : OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext}
    {init₁ : S₁} {init₁' : S₁'} {init₂ : S₂}
    {cA : InterfaceContract A init₁}
    {cA' : InterfaceContract A' init₁'}
    (cB : InterfaceContract B init₂)
    {obs₁ : (Ext → Nat) → Obs₁} {obs₁' : (Ext → Nat) → Obs₁'}
    (obs₂ : (Ext → Nat) → Obs₂) {warnLevel : Ext → Nat}
    (ref : ContractRefines cA cA' obs₁ obs₁' warnLevel) :
    ContractRefines
      (composeContract cA cB)
      (composeContract cA' cB)
      (fun x => (obs₁ x, obs₂ x)) (fun x => (obs₁' x, obs₂ x)) warnLevel where
  preCapExt_le k := Nat.add_le_add_right (ref.preCapExt_le k) (cB.preCapExt k)
  postBudgetExt_le k := Nat.add_le_add_right (ref.postBudgetExt_le k) (cB.postBudgetExt k)
  maxSilence_le := Nat.add_le_add_right ref.maxSilence_le cB.maxSilence
  maxLag_le := natMaxLe
    (Nat.le_trans ref.maxLag_le (leNatMaxLeft _ _))
    (leNatMaxRight _ _)
  init_eta_le := natMaxLe
    (Nat.le_trans ref.init_eta_le (leNatMaxLeft _ _))
    (leNatMaxRight _ _)
  warn_preserved x hw hlt := match hw with
    | .inl w₁ => Or.inl (ref.warn_preserved x w₁ hlt)
    | .inr w₂ => Or.inr w₂

/-- Lift `ContractRefines` across the right slot of `composeContract`. -/
theorem contractRefinesComposeRight
    {S₁ S₂ S₂' Obs₁ Obs₂ Obs₂' Dist₁ Dist₂ Dist₂' Int₁ Int₂ Int₂' Ext : Type}
    {A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext}
    {B : OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext}
    {B' : OpenComponent S₂' Obs₂' Dist₂' Int₂' Ext}
    {init₁ : S₁} {init₂ : S₂} {init₂' : S₂'}
    (cA : InterfaceContract A init₁)
    {cB : InterfaceContract B init₂}
    {cB' : InterfaceContract B' init₂'}
    (obs₁ : (Ext → Nat) → Obs₁)
    {obs₂ : (Ext → Nat) → Obs₂} {obs₂' : (Ext → Nat) → Obs₂'} {warnLevel : Ext → Nat}
    (ref : ContractRefines cB cB' obs₂ obs₂' warnLevel) :
    ContractRefines
      (composeContract cA cB)
      (composeContract cA cB')
      (fun x => (obs₁ x, obs₂ x)) (fun x => (obs₁ x, obs₂' x)) warnLevel where
  preCapExt_le k := Nat.add_le_add_left (ref.preCapExt_le k) (cA.preCapExt k)
  postBudgetExt_le k := Nat.add_le_add_left (ref.postBudgetExt_le k) (cA.postBudgetExt k)
  maxSilence_le := Nat.add_le_add_left ref.maxSilence_le cA.maxSilence
  maxLag_le := natMaxLe
    (leNatMaxLeft _ _)
    (Nat.le_trans ref.maxLag_le (leNatMaxRight _ _))
  init_eta_le := natMaxLe
    (leNatMaxLeft _ _)
    (Nat.le_trans ref.init_eta_le (leNatMaxRight _ _))
  warn_preserved x hw hlt := match hw with
    | .inl w₁ => Or.inl w₁
    | .inr w₂ => Or.inr (ref.warn_preserved x w₂ hlt)

/-- Replacing the left component inside a composition with a heterogeneous refining component
preserves the composed closed-loop `ViabilityKernel` without re-checking the right component. -/
theorem replaceLeftViable
    {S₁ S₁' S₂ Obs₁ Obs₁' Obs₂ Dist₁ Dist₁' Dist₂ Int₁ Int₁' Int₂ Ext Env : Type}
    (A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (A' : OpenComponent S₁' Obs₁' Dist₁' Int₁' Ext)
    (B : OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext)
    {init₁ : S₁} {init₁' : S₁'} {init₂ : S₂}
    (cA : InterfaceContract A init₁)
    (cA' : InterfaceContract A' init₁')
    (cB : InterfaceContract B init₂)
    (obs₁ : (Ext → Nat) → Obs₁)
    (obs₁' : (Ext → Nat) → Obs₁')
    (obs₂ : (Ext → Nat) → Obs₂)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (ref : ContractRefines cA cA' obs₁ obs₁' warnLevel)
    (obs_detects : ∀ x k, x k < warnLevel k →
      cA.warnObs (obs₁ x) ∨ cB.warnObs (obs₂ x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ cA.maxSilence + cB.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_allow : ∀ k, (cA.postBudgetExt k + cB.postBudgetExt k) + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k +
      (natMax cA.maxLag cB.maxLag + 1) *
        ((cA.preCapExt k + cB.preCapExt k) + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k +
      natMax (cA.eta init₁) (cB.eta init₂) *
        ((cA.preCapExt k + cB.preCapExt k) + envCap k) ≤ x₀ k) :
    ViabilityKernel
      (closedProcess (OpenComponent.compose A' B) (composeContract cA' cB)
        (fun x => (obs₁' x, obs₂ x)) channel G envDraw jointAdm)
      (closedGuard (OpenComponent.compose A' B) (composeContract cA' cB) x_crit)
      (x₀, (init₁', init₂)) :=
  replaceContractViable
    (OpenComponent.compose A B) (OpenComponent.compose A' B)
    (composeContract cA cB) (composeContract cA' cB)
    (fun x => (obs₁ x, obs₂ x)) (fun x => (obs₁' x, obs₂ x))
    channel G envDraw envCap jointAdm env_within x_crit warnLevel H_safe x₀
    (contractRefinesComposeLeft cB obs₂ ref)
    obs_detects channel_fires G_rises post_viable post_allow warn_margin init_margin

/-- Actions of a two-phase live structural rewrite process. -/
inductive ReconfigAct (Env Dist₁ Dist₁' S₁' : Type) where
  | stepLeft : Env → Dist₁ → ReconfigAct Env Dist₁ Dist₁' S₁'
  | stepRight : Env → Dist₁' → ReconfigAct Env Dist₁ Dist₁' S₁'
  | reconfig : S₁' → ReconfigAct Env Dist₁ Dist₁' S₁'

/-- Dynamic mid-run structural rewrite process: runs `A` until at most one admissible `reconfig s'`
event (requiring `cA'.K s'` and `cA'.eta s' ≤ cA.eta st₁.2`, with no existence proof for `s'`) swaps
`A` out for heterogeneous `A'` while preserving substrate `x` verbatim. A second swap is not
permitted. -/
def ReconfigProcess
    {S₁ S₁' Obs₁ Obs₁' Dist₁ Dist₁' Int₁ Int₁' Ext Env : Type}
    (A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (A' : OpenComponent S₁' Obs₁' Dist₁' Int₁' Ext)
    {init₁ : S₁} {init₁' : S₁'}
    (cA : InterfaceContract A init₁)
    (cA' : InterfaceContract A' init₁')
    (obs₁ : (Ext → Nat) → Obs₁)
    (obs₁' : (Ext → Nat) → Obs₁')
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat)
    (jointAdm : Env → Prop) :
    Process (Sum ((Ext → Nat) × S₁) ((Ext → Nat) × S₁'))
      (ReconfigAct Env Dist₁ Dist₁' S₁') where
  step st act st' := match st with
    | .inl st₁ => match act with
      | .stepLeft env d =>
        jointAdm env ∧ (∀ ob, cA.tol ob d) ∧
        st' = .inl (closedStep A obs₁ channel G envDraw st₁ (env, d))
      | .stepRight _ _ => False
      | .reconfig s' =>
        cA'.K s' ∧ cA'.eta s' ≤ cA.eta st₁.2 ∧ st' = .inr (st₁.1, s')
    | .inr st₂ => match act with
      | .stepLeft _ _ => False
      | .stepRight env d' =>
        jointAdm env ∧ (∀ ob, cA'.tol ob d') ∧
        st' = .inr (closedStep A' obs₁' channel G envDraw st₂ (env, d'))
      | .reconfig _ => False

/-- Conditional one-way live rewrite safety: across at most one admissible swap from `A` to `A'`
at any time, `ReconfigProcess` preserves `ViabilityKernel` and the active phase's `closedGuard`
above `x_crit` (existence of an eligible target state `s'` is not assumed or proved). -/
theorem rewriteStepViable
    {S₁ S₁' Obs₁ Obs₁' Dist₁ Dist₁' Int₁ Int₁' Ext Env : Type}
    (A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (A' : OpenComponent S₁' Obs₁' Dist₁' Int₁' Ext)
    {init₁ : S₁} {init₁' : S₁'}
    (cA : InterfaceContract A init₁)
    (cA' : InterfaceContract A' init₁')
    (obs₁ : (Ext → Nat) → Obs₁)
    (obs₁' : (Ext → Nat) → Obs₁')
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (cap_le : ∀ k, cA'.preCapExt k ≤ cA.preCapExt k)
    (post_le : ∀ k, cA'.postBudgetExt k ≤ cA.postBudgetExt k)
    (sil_le : cA'.maxSilence ≤ cA.maxSilence)
    (lag_le : cA'.maxLag ≤ cA.maxLag)
    (obs_detects₁ : ∀ x k, x k < warnLevel k → cA.warnObs (obs₁ x))
    (obs_detects₂ : ∀ x k, x k < warnLevel k → cA'.warnObs (obs₁' x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ cA.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_budget : ∀ k, cA.postBudgetExt k + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (cA.maxLag + 1) * (cA.preCapExt k + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k + cA.eta init₁ * (cA.preCapExt k + envCap k) ≤ x₀ k) :
    ViabilityKernel
      (ReconfigProcess A A' cA cA' obs₁ obs₁' channel G envDraw jointAdm)
      (fun st => match st with
        | .inl st₁ => closedGuard A cA x_crit st₁
        | .inr st₂ => closedGuard A' cA' x_crit st₂)
      (.inl (x₀, init₁)) := by
  let Inv : Sum ((Ext → Nat) × S₁) ((Ext → Nat) × S₁') → Prop
    | .inl st₁ => closedInv cA envCap x_crit st₁
    | .inr st₂ => closedInv cA' envCap x_crit st₂
  have v₁ := closeContractViable A cA obs₁ channel G envDraw envCap jointAdm env_within
    x_crit warnLevel H_safe x₀ obs_detects₁ channel_fires G_rises post_viable post_budget
    warn_margin init_margin
  have cert₂ := (closeContractViable A' cA' obs₁' channel G envDraw envCap jointAdm env_within
    x_crit warnLevel H_safe
    (fun k => x_crit k + cA'.eta init₁' * (cA'.preCapExt k + envCap k))
    obs_detects₂
    (fun load env adm le => channel_fires load env adm (Nat.le_trans le sil_le))
    G_rises post_viable
    (fun k => Nat.le_trans (Nat.add_le_add_right (post_le k) _) (post_budget k))
    (fun k => Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_succ lag_le)
        (Nat.add_le_add_right (cap_le k) _)) _)
      (warn_margin k))
    (fun _ => Nat.le_refl _)).2
  have fullCert : ViabilityCert
      (ReconfigProcess A A' cA cA' obs₁ obs₁' channel G envDraw jointAdm)
      (fun st => match st with
        | .inl st₁ => closedGuard A cA x_crit st₁
        | .inr st₂ => closedGuard A' cA' x_crit st₂)
      Inv := by
    refine ⟨?_, ?_⟩
    · intro st hInv
      cases st with
      | inl st₁ => exact v₁.2.within st₁ hInv
      | inr st₂ => exact cert₂.within st₂ hInv
    · intro st act st' hstep hInv
      cases st with
      | inl st₁ =>
        cases act with
        | stepLeft env d =>
          match hstep with
          | ⟨envOk, tolOk, hEq⟩ =>
            subst hEq
            exact v₁.2.closed st₁ (env, d) _ ⟨⟨envOk, tolOk⟩, rfl⟩ hInv
        | stepRight _ _ => exact False.elim hstep
        | reconfig s' =>
          match hstep with
          | ⟨hK', hEta', hEq⟩ =>
            subst hEq
            refine ⟨hK', fun k => ?_⟩
            have etaMul : cA'.eta s' * (cA'.preCapExt k + envCap k) ≤
                cA.eta st₁.2 * (cA.preCapExt k + envCap k) :=
              Nat.mul_le_mul hEta' (Nat.add_le_add_right (cap_le k) _)
            exact Nat.le_trans (Nat.add_le_add_left etaMul (x_crit k)) (hInv.2 k)
      | inr st₂ =>
        cases act with
        | stepLeft _ _ => exact False.elim hstep
        | stepRight env d' =>
          match hstep with
          | ⟨envOk, tolOk, hEq⟩ =>
            subst hEq
            exact cert₂.closed st₂ (env, d') _ ⟨⟨envOk, tolOk⟩, rfl⟩ hInv
        | reconfig _ => exact False.elim hstep
  exact fullCert.kernel v₁.1

/-- Actions of a bidirectional live structural rewrite process permitting repeated swaps and
rollbacks between `A` and `A'`. -/
inductive ReversibleReconfigAct (Env Dist₁ Dist₁' S₁ S₁' : Type) where
  | stepLeft : Env → Dist₁ → ReversibleReconfigAct Env Dist₁ Dist₁' S₁ S₁'
  | stepRight : Env → Dist₁' → ReversibleReconfigAct Env Dist₁ Dist₁' S₁ S₁'
  | reconfigRight : S₁' → ReversibleReconfigAct Env Dist₁ Dist₁' S₁ S₁'
  | reconfigLeft : S₁ → ReversibleReconfigAct Env Dist₁ Dist₁' S₁ S₁'

/-- Bidirectional live rewrite process between `A` and `A'`. Both swap and rollback explicitly
re-verify the target contract's `closedInv` on the live substrate (preventing rollback into a higher
draw-cap contract without sufficient margin) and require a non-empty target disturbance tolerance
`tol` (preventing deadlock vacuity). -/
def ReversibleReconfigProcess
    {S₁ S₁' Obs₁ Obs₁' Dist₁ Dist₁' Int₁ Int₁' Ext Env : Type}
    (A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (A' : OpenComponent S₁' Obs₁' Dist₁' Int₁' Ext)
    {init₁ : S₁} {init₁' : S₁'}
    (cA : InterfaceContract A init₁)
    (cA' : InterfaceContract A' init₁')
    (obs₁ : (Ext → Nat) → Obs₁)
    (obs₁' : (Ext → Nat) → Obs₁')
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat)
    (envCap x_crit : Ext → Nat)
    (jointAdm : Env → Prop) :
    Process (Sum ((Ext → Nat) × S₁) ((Ext → Nat) × S₁'))
      (ReversibleReconfigAct Env Dist₁ Dist₁' S₁ S₁') where
  step st act st' := match st with
    | .inl st₁ => match act with
      | .stepLeft env d =>
        jointAdm env ∧ (∀ ob, cA.tol ob d) ∧
        st' = .inl (closedStep A obs₁ channel G envDraw st₁ (env, d))
      | .stepRight _ _ => False
      | .reconfigRight s' =>
        closedInv cA' envCap x_crit (st₁.1, s') ∧
        (∃ d', ∀ ob, cA'.tol ob d') ∧
        st' = .inr (st₁.1, s')
      | .reconfigLeft _ => False
    | .inr st₂ => match act with
      | .stepLeft _ _ => False
      | .stepRight env d' =>
        jointAdm env ∧ (∀ ob, cA'.tol ob d') ∧
        st' = .inr (closedStep A' obs₁' channel G envDraw st₂ (env, d'))
      | .reconfigRight _ => False
      | .reconfigLeft s =>
        closedInv cA envCap x_crit (st₂.1, s) ∧
        (∃ d, ∀ ob, cA.tol ob d) ∧
        st' = .inl (st₂.1, s)

/-- Bidirectional live rewrite safety and non-deadlock progress: across arbitrary admissible swaps
and rollbacks between `A` and `A'`, `ReversibleReconfigProcess` preserves the active `closedGuard`
above `x_crit` (`ViabilityKernel`) and retains an enabled ordinary step at every reachable state
whenever an admissible environment and initial disturbance exist (existence of an admissible swap or
rollback target state is not assumed or proved). -/
theorem reversibleReconfigViable
    {S₁ S₁' Obs₁ Obs₁' Dist₁ Dist₁' Int₁ Int₁' Ext Env : Type}
    (A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (A' : OpenComponent S₁' Obs₁' Dist₁' Int₁' Ext)
    {init₁ : S₁} {init₁' : S₁'}
    (cA : InterfaceContract A init₁)
    (cA' : InterfaceContract A' init₁')
    (obs₁ : (Ext → Nat) → Obs₁)
    (obs₁' : (Ext → Nat) → Obs₁')
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (cap_le : ∀ k, cA'.preCapExt k ≤ cA.preCapExt k)
    (post_le : ∀ k, cA'.postBudgetExt k ≤ cA.postBudgetExt k)
    (sil_le : cA'.maxSilence ≤ cA.maxSilence)
    (lag_le : cA'.maxLag ≤ cA.maxLag)
    (obs_detects₁ : ∀ x k, x k < warnLevel k → cA.warnObs (obs₁ x))
    (obs_detects₂ : ∀ x k, x k < warnLevel k → cA'.warnObs (obs₁' x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ cA.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_budget : ∀ k, cA.postBudgetExt k + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (cA.maxLag + 1) * (cA.preCapExt k + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k + cA.eta init₁ * (cA.preCapExt k + envCap k) ≤ x₀ k)
    (hasEnv : ∃ env, jointAdm env)
    (hasDist₁ : ∃ d, ∀ ob, cA.tol ob d) :
    let P := ReversibleReconfigProcess A A' cA cA' obs₁ obs₁' channel G envDraw envCap x_crit jointAdm
    ViabilityKernel P
      (fun st => match st with
        | .inl st₁ => closedGuard A cA x_crit st₁
        | .inr st₂ => closedGuard A' cA' x_crit st₂)
      (.inl (x₀, init₁)) ∧
    ∀ st, Reach P (.inl (x₀, init₁)) st → ∃ act st', P.step st act st' := by
  intro P
  let Inv : Sum ((Ext → Nat) × S₁) ((Ext → Nat) × S₁') → Prop
    | .inl st₁ => closedInv cA envCap x_crit st₁ ∧ ∃ d, ∀ ob, cA.tol ob d
    | .inr st₂ => closedInv cA' envCap x_crit st₂ ∧ ∃ d', ∀ ob, cA'.tol ob d'
  have v₁ := closeContractViable A cA obs₁ channel G envDraw envCap jointAdm env_within
    x_crit warnLevel H_safe x₀ obs_detects₁ channel_fires G_rises post_viable post_budget
    warn_margin init_margin
  have cert₂ := (closeContractViable A' cA' obs₁' channel G envDraw envCap jointAdm env_within
    x_crit warnLevel H_safe
    (fun k => x_crit k + cA'.eta init₁' * (cA'.preCapExt k + envCap k))
    obs_detects₂
    (fun load env adm le => channel_fires load env adm (Nat.le_trans le sil_le))
    G_rises post_viable
    (fun k => Nat.le_trans (Nat.add_le_add_right (post_le k) _) (post_budget k))
    (fun k => Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_succ lag_le)
        (Nat.add_le_add_right (cap_le k) _)) _)
      (warn_margin k))
    (fun _ => Nat.le_refl _)).2
  have fullCert : ViabilityCert P
      (fun st => match st with
        | .inl st₁ => closedGuard A cA x_crit st₁
        | .inr st₂ => closedGuard A' cA' x_crit st₂)
      Inv := by
    refine ⟨?_, ?_⟩
    · intro st hInv
      cases st with
      | inl st₁ => exact v₁.2.within st₁ hInv.1
      | inr st₂ => exact cert₂.within st₂ hInv.1
    · intro st act st' hstep hInv
      cases st with
      | inl st₁ =>
        cases act with
        | stepLeft env d =>
          match hstep with
          | ⟨envOk, tolOk, hEq⟩ =>
            subst hEq
            exact ⟨v₁.2.closed st₁ (env, d) _ ⟨⟨envOk, tolOk⟩, rfl⟩ hInv.1, hInv.2⟩
        | stepRight _ _ => exact False.elim hstep
        | reconfigRight s' =>
          match hstep with
          | ⟨hInv', hTol', hEq⟩ =>
            subst hEq
            exact ⟨hInv', hTol'⟩
        | reconfigLeft _ => exact False.elim hstep
      | inr st₂ =>
        cases act with
        | stepLeft _ _ => exact False.elim hstep
        | stepRight env d' =>
          match hstep with
          | ⟨envOk, tolOk, hEq⟩ =>
            subst hEq
            exact ⟨cert₂.closed st₂ (env, d') _ ⟨⟨envOk, tolOk⟩, rfl⟩ hInv.1, hInv.2⟩
        | reconfigRight _ => exact False.elim hstep
        | reconfigLeft s =>
          match hstep with
          | ⟨hInv₁, hTol₁, hEq⟩ =>
            subst hEq
            exact ⟨hInv₁, hTol₁⟩
  refine ⟨fullCert.kernel ⟨v₁.1, hasDist₁⟩, fun st hReach => ?_⟩
  have hInv : Inv st := fullCert.closed.reach hReach ⟨v₁.1, hasDist₁⟩
  obtain ⟨env, hEnv⟩ := hasEnv
  cases st with
  | inl st₁ =>
    obtain ⟨d, hTol⟩ := hInv.2
    exact ⟨.stepLeft env d, .inl (closedStep A obs₁ channel G envDraw st₁ (env, d)), hEnv, hTol, rfl⟩
  | inr st₂ =>
    obtain ⟨d', hTol'⟩ := hInv.2
    exact ⟨.stepRight env d', .inr (closedStep A' obs₁' channel G envDraw st₂ (env, d')), hEnv, hTol', rfl⟩

/-! ## 5. Interface widening escapes blindness -/

/-- Iterate a deterministic transition function `n` times from `s`. -/
def orbit {α : Type} (f : α → α) (s : α) : Nat → α
  | 0 => s
  | n + 1 => f (orbit f s n)

/-- Scalar step specialization of `coupledStep` for the widening counter-model. -/
def scalarStep (g : Nat → Nat) (d x : Nat) : Nat := (x - d) + g (x - d)

namespace WideningWitness

def gShared (_ : Unit) (e : Unit → Nat) : Nat := if 3 ≤ e () then 1 else 0

theorem gSharedRises : ∀ k : Unit, Rises (gShared k) :=
  fun _ e₁ _ below =>
    match Nat.decLe 3 (e₁ ()) with
    | isTrue h =>
      Nat.le_trans (Nat.le_of_eq (if_pos h))
        (Nat.le_of_eq (if_pos (Nat.le_trans h (below ()))).symm)
    | isFalse h =>
      Nat.le_trans (Nat.le_of_eq (if_neg h)) (zeroLeAny _)

private theorem gScalarMono {a b : Nat} (h : a ≤ b) :
    gShared () (fun _ => a) ≤ gShared () (fun _ => b) :=
  gSharedRises () (fun _ => a) (fun _ => b) (fun _ => h)

/-- Under a narrow interface `Unit` blind to the shared substrate `x ()`, any pair of rules
drawing at least `1` unit each drives `x` from `6` to `0` in `6` steps. -/
theorem narrowBlindCrashes
    (drawRuleA drawRuleB : Nat → Nat)
    (floorA : ∀ r, 1 ≤ drawRuleA r)
    (floorB : ∀ r, 1 ≤ drawRuleB r)
    (nextRuleA nextRuleB : Nat → Unit → Nat) :
    ∀ r₀A r₀B,
      let stepFn : Nat × (Nat × Nat) → Nat × (Nat × Nat) := fun st =>
        (scalarStep (fun z => gShared () (fun _ => z))
          (drawRuleA st.2.1 + drawRuleB st.2.2) st.1,
         (nextRuleA st.2.1 (), nextRuleB st.2.2 ()))
      (orbit stepFn (6, (r₀A, r₀B)) 6).1 = 0 := by
  intro r₀A r₀B
  let stepFn : Nat × (Nat × Nat) → Nat × (Nat × Nat) := fun st =>
    (scalarStep (fun z => gShared () (fun _ => z))
      (drawRuleA st.2.1 + drawRuleB st.2.2) st.1,
     (nextRuleA st.2.1 (), nextRuleB st.2.2 ()))
  have leTwo : ∀ t, (orbit stepFn (6, (r₀A, r₀B)) t).1 ≤
      orbit (scalarStep (fun z => gShared () (fun _ => z)) 2) 6 t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl 6
    | succ t ih =>
      have dGe : 2 ≤ drawRuleA (orbit stepFn (6, (r₀A, r₀B)) t).2.1 +
          drawRuleB (orbit stepFn (6, (r₀A, r₀B)) t).2.2 :=
        Nat.add_le_add (floorA _) (floorB _)
      have subAnti := subAntitone (orbit stepFn (6, (r₀A, r₀B)) t).1 dGe
      have stepDraw :
          scalarStep (fun z => gShared () (fun _ => z))
            (drawRuleA (orbit stepFn (6, (r₀A, r₀B)) t).2.1 +
              drawRuleB (orbit stepFn (6, (r₀A, r₀B)) t).2.2)
            (orbit stepFn (6, (r₀A, r₀B)) t).1 ≤
          scalarStep (fun z => gShared () (fun _ => z)) 2
            (orbit stepFn (6, (r₀A, r₀B)) t).1 :=
        Nat.add_le_add subAnti (gScalarMono subAnti)
      have subMono := Nat.sub_le_sub_right ih 2
      have stepState :
          scalarStep (fun z => gShared () (fun _ => z)) 2
            (orbit stepFn (6, (r₀A, r₀B)) t).1 ≤
          scalarStep (fun z => gShared () (fun _ => z)) 2
            (orbit (scalarStep (fun z => gShared () (fun _ => z)) 2) 6 t) :=
        Nat.add_le_add subMono (gScalarMono subMono)
      exact Nat.le_trans stepDraw stepState
  have run6zero : orbit (scalarStep (fun z => gShared () (fun _ => z)) 2) 6 6 = 0 := rfl
  exact eqZeroOfLeZero (Nat.le_trans (leTwo 6) (Nat.le_of_eq run6zero))

/-- Widened component exposing substrate drop below `8`: starts at `true` (`draw = 1`, `eta = 1`)
and drops to `false` (`draw = 0`) on alarm so the composed draw drops from `2` to `0 ≤ gShared`. -/
def widenedAgent : OpenComponent Bool Bool Unit Empty Unit where
  next r oa _ := if oa.2 then false else r
  drawInt _ e := Empty.elim e
  drawExt r _ := if r then 1 else 0
  emitAlarm _ obs := obs
  silenceLoad _ := 0
  favours r := r = true

/-- Contract for `widenedAgent` starting from state `init`. -/
def widenedContract (init : Bool) : InterfaceContract widenedAgent init where
  tol _ _ := True
  warnObs o := o = true
  preCapInt e := Empty.elim e
  preCapExt _ := 1
  postBudgetInt e := Empty.elim e
  postBudgetExt _ := 0
  maxSilence := 0
  maxLag := 1
  K _ := True
  eta r := if r then 1 else 0
  init_in := trivial
  cert := certificateDisturbedIff.mpr
    ⟨fun r _ =>
      ⟨fun e => Empty.elim e,
       fun _ => by
         cases r
         · exact zeroLeAny 1
         · exact Nat.le_refl 1,
       Nat.le_refl 0,
       fun h0 => by
         cases r
         · exact ⟨fun h => Bool.noConfusion h, fun e => Empty.elim e, fun _ => Nat.le_refl 0⟩
         · exact Nat.noConfusion h0⟩,
     fun _ _ _ _ => trivial⟩
  eta_bound r _ := by
    cases r
    · exact zeroLeAny 1
    · exact Nat.le_refl 1
  emits_on_warn _ _ _ h := h
  eta_alarm_step r _ _ _ _ pos := by
    show (if false then 1 else 0) < (if r then 1 else 0)
    cases r
    · exact absurd pos (Nat.lt_irrefl 0)
    · exact Nat.zero_lt_one
  eta_alarm_zero _ _ _ _ _ _ := rfl

theorem widenedHealsKernel :
    ViabilityKernel
      (closedProcess (OpenComponent.compose widenedAgent widenedAgent)
        (composeContract (widenedContract true) (widenedContract true))
        (fun x => (Nat.blt (x ()) 8, Nat.blt (x ()) 8))
        (fun (em : Bool) (_ : Nat) (_ : Unit) => em) gShared
        (fun (_ : Unit) (_ : Unit) => 0) (fun (_ : Unit) => True))
      (closedGuard (OpenComponent.compose widenedAgent widenedAgent)
        (composeContract (widenedContract true) (widenedContract true))
        (fun _ => 3))
      (fun _ => 6, (true, true)) := by
  refine composeCloseInterchange widenedAgent widenedAgent
    (widenedContract true) (widenedContract true)
    (fun x => Nat.blt (x ()) 8) (fun x => Nat.blt (x ()) 8)
    (fun (em : Bool) (_ : Nat) (_ : Unit) => em) gShared
    (fun (_ : Unit) (_ : Unit) => 0) (fun _ => 0) (fun (_ : Unit) => True)
    (fun _ _ _ => zeroLeAny 0)
    (fun _ => 3) (fun _ => 8) (fun _ => 0) (fun _ => 6)
    (fun x k lt => by cases k; exact Or.inl (natBltTrueOfLt lt))
    (fun _ _ _ _ => rfl)
    gSharedRises
    (fun k => by
      cases k
      show 3 ≤ (3 - 0) + gShared () (fun _ => 3 - 0)
      exact Nat.le_add_right 3 _)
    (fun k => by cases k; exact Nat.le_refl 0)
    (fun k => by
      cases k
      show 3 + (natMax 1 1 + 1) * (1 + 1 + 0) ≤ 8
      exact Nat.le_trans (Nat.le_of_eq rfl) (Nat.le_succ 7))
    (fun k => by
      cases k
      show 3 + natMax 1 1 * (1 + 1 + 0) ≤ 6
      exact Nat.le_trans (Nat.le_of_eq rfl) (Nat.le_succ 5))

end WideningWitness

/-- Contrasting witnessing pair with different draw permissions: under a narrow `Unit` interface,
any pair of rules forced to draw at least `1` each drives `x` from `6` to `0` in `6` steps; under a
widened interface exposing drops below `8` (triggered immediately at `6 < 8`), components permitted
to drop their draw to `0` preserve permanent `ViabilityKernel` with universal tolerance and
admissibility. Because draw permissions differ, this does not isolate the causal effect of
observation widening alone. -/
theorem widenInterfaceHealsBlindness :
    (∀ (drawA drawB : Nat → Nat) (nextA nextB : Nat → Unit → Nat) (rA rB : Nat),
      (∀ r, 1 ≤ drawA r) → (∀ r, 1 ≤ drawB r) →
      (orbit (fun st =>
        (scalarStep (fun z => WideningWitness.gShared () (fun _ => z))
          (drawA st.2.1 + drawB st.2.2) st.1,
         (nextA st.2.1 (), nextB st.2.2 ()))) (6, (rA, rB)) 6).1 = 0) ∧
    ViabilityKernel
      (closedProcess (OpenComponent.compose WideningWitness.widenedAgent WideningWitness.widenedAgent)
        (composeContract (WideningWitness.widenedContract true) (WideningWitness.widenedContract true))
        (fun x => (Nat.blt (x ()) 8, Nat.blt (x ()) 8))
        (fun (em : Bool) (_ : Nat) (_ : Unit) => em) WideningWitness.gShared
        (fun (_ : Unit) (_ : Unit) => 0) (fun (_ : Unit) => True))
      (closedGuard (OpenComponent.compose WideningWitness.widenedAgent WideningWitness.widenedAgent)
        (composeContract (WideningWitness.widenedContract true) (WideningWitness.widenedContract true))
        (fun _ => 3))
      (fun _ => 6, (true, true)) :=
  ⟨fun dA dB nA nB rA rB fA fB => WideningWitness.narrowBlindCrashes dA dB fA fB nA nB rA rB,
   WideningWitness.widenedHealsKernel⟩

/-! ## 6. Non-blocking live progress and sharpness counterexample -/

/-- Non-blocking admissibility: `envReq` is inhabited and every required environment satisfies
`jointAdm` and admits a disturbance tolerated by `c` for every observation/alarm pair (so
`closedAdm c jointAdm (env, d)` holds for that pair). -/
def NonBlockingAdm {S Obs Dist Int Ext Env : Type}
    {C : OpenComponent S Obs Dist Int Ext} {init : S}
    (c : InterfaceContract C init)
    (jointAdm : Env → Prop)
    (envReq : Env → Prop) : Prop :=
  (∃ env, envReq env) ∧ ∀ env, envReq env → jointAdm env ∧ ∃ d, ∀ ob, c.tol ob d

/-- Under `NonBlockingAdm`, every state of `closedProcess` has at least one enabled step
(zero deadlock). -/
theorem nonBlockingImpliesCanStep {S Obs Dist Int Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext) {init : S}
    (c : InterfaceContract C init)
    (obs : (Ext → Nat) → Obs)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat)
    (jointAdm envReq : Env → Prop)
    (hLive : NonBlockingAdm c jointAdm envReq)
    (st : (Ext → Nat) × S) :
    CanStep (closedProcess C c obs channel G envDraw jointAdm) st := by
  obtain ⟨⟨env, hReq⟩, hAll⟩ := hLive
  obtain ⟨hAdm, d, hTol⟩ := hAll env hReq
  exact ⟨(env, d), closedStep C obs channel G envDraw st (env, d), ⟨hAdm, hTol⟩, rfl⟩

/-- Live contract refinement: extends `ContractRefines` by requiring tolerance/progress preservation
over `envReq`, preventing replacement from shrinking `tol` to empty ordinary transitions. -/
structure ContractRefinesLive
    {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext Env : Type}
    {A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext}
    {A' : OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext}
    {init₁ : S₁} {init₂ : S₂}
    (cA : InterfaceContract A init₁)
    (cA' : InterfaceContract A' init₂)
    (obs₁ : (Ext → Nat) → Obs₁)
    (obs₂ : (Ext → Nat) → Obs₂)
    (warnLevel : Ext → Nat)
    (envReq : Env → Prop) : Prop extends
    ContractRefines cA cA' obs₁ obs₂ warnLevel where
  tol_preserved : ∀ env, envReq env →
    (∃ d, ∀ ob, cA.tol ob d) → ∃ d', ∀ ob, cA'.tol ob d'

/-- `ContractRefinesLive` carries `NonBlockingAdm` across contract replacement. -/
theorem ContractRefinesLive.preservesNonBlocking
    {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext Env : Type}
    {A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext}
    {A' : OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext}
    {init₁ : S₁} {init₂ : S₂}
    {cA : InterfaceContract A init₁}
    {cA' : InterfaceContract A' init₂}
    {obs₁ : (Ext → Nat) → Obs₁}
    {obs₂ : (Ext → Nat) → Obs₂}
    {warnLevel : Ext → Nat}
    {jointAdm envReq : Env → Prop}
    (ref : ContractRefinesLive cA cA' obs₁ obs₂ warnLevel envReq)
    (hLive : NonBlockingAdm cA jointAdm envReq) :
    NonBlockingAdm cA' jointAdm envReq :=
  ⟨hLive.1, fun env hReq =>
    let ⟨hAdm, hTol⟩ := hLive.2 env hReq
    ⟨hAdm, ref.tol_preserved env hReq hTol⟩⟩

/-- Live closure: under `NonBlockingAdm`, closing an `OpenComponent` onto a monotone coupled
substrate certifies BOTH permanent `ViabilityKernel` AND perpetual progress (`CanStep` at every
reachable state). -/
theorem closeContractLive {S Obs Dist Int Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext) {init : S}
    (c : InterfaceContract C init)
    (obs : (Ext → Nat) → Obs)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm envReq : Env → Prop)
    (hLive : NonBlockingAdm c jointAdm envReq)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (obs_detects : ∀ x k, x k < warnLevel k → c.warnObs (obs x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ c.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_budget : ∀ k, c.postBudgetExt k + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (c.maxLag + 1) * (c.preCapExt k + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k + c.eta init * (c.preCapExt k + envCap k) ≤ x₀ k) :
    let P := closedProcess C c obs channel G envDraw jointAdm
    ViabilityKernel P (closedGuard C c x_crit) (x₀, init) ∧
    ∀ st, Reach P (x₀, init) st → CanStep P st :=
  ⟨closeContractKernel C c obs channel G envDraw envCap jointAdm env_within
      x_crit warnLevel H_safe x₀ obs_detects channel_fires G_rises post_viable post_budget
      warn_margin init_margin,
   fun st _ => nonBlockingImpliesCanStep C c obs channel G envDraw jointAdm envReq hLive st⟩

/-- Live component replacement: replacing `(C, cC, obs)` with `(C', cC', obs')` satisfying
`ContractRefinesLive` preserves BOTH `ViabilityKernel` AND perpetual progress (`CanStep` at every
reachable state). -/
theorem replaceContractLive
    {S S' Obs Obs' Dist Dist' Int Int' Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext)
    (C' : OpenComponent S' Obs' Dist' Int' Ext)
    {init : S} {init' : S'}
    (cC : InterfaceContract C init)
    (cC' : InterfaceContract C' init')
    (obs : (Ext → Nat) → Obs)
    (obs' : (Ext → Nat) → Obs')
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm envReq : Env → Prop)
    (hLive : NonBlockingAdm cC jointAdm envReq)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (refines : ContractRefinesLive cC cC' obs obs' warnLevel envReq)
    (obs_detects : ∀ x k, x k < warnLevel k → cC.warnObs (obs x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ cC.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_allow : ∀ k, cC.postBudgetExt k + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (cC.maxLag + 1) * (cC.preCapExt k + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k + cC.eta init * (cC.preCapExt k + envCap k) ≤ x₀ k) :
    let P' := closedProcess C' cC' obs' channel G envDraw jointAdm
    ViabilityKernel P' (closedGuard C' cC' x_crit) (x₀, init') ∧
    ∀ st, Reach P' (x₀, init') st → CanStep P' st :=
  ⟨replaceContractViable C C' cC cC' obs obs' channel G envDraw envCap jointAdm env_within
      x_crit warnLevel H_safe x₀ refines.toContractRefines obs_detects channel_fires G_rises
      post_viable post_allow warn_margin init_margin,
   fun st _ =>
     nonBlockingImpliesCanStep C' cC' obs' channel G envDraw jointAdm envReq
       (refines.preservesNonBlocking hLive) st⟩

namespace DeadlockSharpnessWitness

def idleComp : OpenComponent Unit Unit Unit Empty Unit where
  next _ _ _ := ()
  drawInt _ e := Empty.elim e
  drawExt _ _ := 0
  emitAlarm _ _ := true
  silenceLoad _ := 0
  favours _ := False

def liveContract : InterfaceContract idleComp () where
  tol _ _ := True
  warnObs _ := True
  preCapInt e := Empty.elim e
  preCapExt _ := 0
  postBudgetInt e := Empty.elim e
  postBudgetExt _ := 0
  maxSilence := 0
  maxLag := 0
  K _ := True
  eta _ := 0
  init_in := trivial
  cert := certificateDisturbedIff.mpr
    ⟨fun _ _ => ⟨fun e => Empty.elim e, fun _ => Nat.le_refl 0, Nat.le_refl 0,
       fun _ => ⟨fun h => h, fun e => Empty.elim e, fun _ => Nat.le_refl 0⟩⟩,
     fun _ _ _ _ => trivial⟩
  eta_bound _ _ := Nat.le_refl 0
  emits_on_warn _ _ _ _ := rfl
  eta_alarm_step _ _ _ _ _ pos := absurd pos (Nat.lt_irrefl 0)
  eta_alarm_zero _ _ _ _ _ _ := rfl

def deadContract : InterfaceContract idleComp () where
  tol _ _ := False
  warnObs _ := True
  preCapInt e := Empty.elim e
  preCapExt _ := 0
  postBudgetInt e := Empty.elim e
  postBudgetExt _ := 0
  maxSilence := 0
  maxLag := 0
  K _ := True
  eta _ := 0
  init_in := trivial
  cert := certificateDisturbedIff.mpr
    ⟨fun _ _ => ⟨fun e => Empty.elim e, fun _ => Nat.le_refl 0, Nat.le_refl 0,
       fun _ => ⟨fun h => h, fun e => Empty.elim e, fun _ => Nat.le_refl 0⟩⟩,
     fun _ _ hFalse _ => False.elim hFalse⟩
  eta_bound _ _ := Nat.le_refl 0
  emits_on_warn _ _ _ _ := rfl
  eta_alarm_step _ _ _ _ _ pos := absurd pos (Nat.lt_irrefl 0)
  eta_alarm_zero _ _ _ _ _ _ := rfl

def gZero (_ : Unit) (_ : Unit → Nat) : Nat := 0

theorem gZeroRises : ∀ k : Unit, Rises (gZero k) :=
  fun _ _ _ _ => Nat.le_refl 0

end DeadlockSharpnessWitness

/-- Sharpness counterexample: bare `ContractRefines` (without tolerance preservation) permits
replacing a non-blocking contract (`NonBlockingAdm`) with one whose `closedProcess` has ZERO
enabled steps at every state (`∀ st, ¬ CanStep`), even though `replaceContractViable` succeeds. -/
theorem replaceContractDropsTolDeadlocks :
    NonBlockingAdm DeadlockSharpnessWitness.liveContract (fun (_ : Unit) => True) (fun _ => True) ∧
    ContractRefines DeadlockSharpnessWitness.liveContract DeadlockSharpnessWitness.deadContract
      (fun _ => ()) (fun _ => ()) (fun _ => 0) ∧
    let Pdead := closedProcess DeadlockSharpnessWitness.idleComp
      DeadlockSharpnessWitness.deadContract
      (fun _ => ()) (fun (b : Bool) (_ : Nat) (_ : Unit) => b)
      DeadlockSharpnessWitness.gZero (fun _ _ => 0) (fun _ => True)
    ViabilityKernel Pdead
      (closedGuard DeadlockSharpnessWitness.idleComp DeadlockSharpnessWitness.deadContract (fun _ => 0))
      (fun _ => 0, ()) ∧
    ∀ st, ¬ CanStep Pdead st := by
  have hRef : ContractRefines DeadlockSharpnessWitness.liveContract
      DeadlockSharpnessWitness.deadContract (fun _ => ()) (fun _ => ()) (fun _ => 0) :=
    { preCapExt_le := fun _ => Nat.le_refl 0
      postBudgetExt_le := fun _ => Nat.le_refl 0
      maxSilence_le := Nat.le_refl 0
      maxLag_le := Nat.le_refl 0
      init_eta_le := Nat.le_refl 0
      warn_preserved := fun _ _ _ => trivial }
  have hLive : NonBlockingAdm DeadlockSharpnessWitness.liveContract
      (fun (_ : Unit) => True) (fun _ => True) :=
    ⟨⟨(), trivial⟩, fun _ _ => ⟨trivial, (), fun _ => trivial⟩⟩
  have hViable := replaceContractViable
    DeadlockSharpnessWitness.idleComp DeadlockSharpnessWitness.idleComp
    DeadlockSharpnessWitness.liveContract DeadlockSharpnessWitness.deadContract
    (fun _ => ()) (fun _ => ()) (fun (b : Bool) (_ : Nat) (_ : Unit) => b)
    DeadlockSharpnessWitness.gZero (fun _ _ => 0) (fun _ => 0) (fun _ => True)
    (fun _ _ _ => Nat.le_refl 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    hRef
    (fun _ _ _ => trivial)
    (fun _ _ _ _ => rfl)
    DeadlockSharpnessWitness.gZeroRises
    (fun _ => Nat.le_refl 0)
    (fun _ => Nat.le_refl 0)
    (fun _ => Nat.le_refl 0)
    (fun _ => Nat.le_refl 0)
  have hDead : ∀ st, ¬ CanStep
      (closedProcess DeadlockSharpnessWitness.idleComp DeadlockSharpnessWitness.deadContract
        (fun _ => ()) (fun (b : Bool) (_ : Nat) (_ : Unit) => b)
        DeadlockSharpnessWitness.gZero (fun _ _ => 0) (fun _ => True)) st :=
    fun _ ⟨⟨_, _⟩, _, ⟨_, hTol⟩, _⟩ => hTol ((), true)
  exact ⟨hLive, hRef, hViable, hDead⟩

/-- Live one-way mid-run rewrite: given `NonBlockingAdm` for both phases and an explicit
target-existence witness `hTarget` covering every live phase-1 invariant state, `ReconfigProcess`
guarantees (1) `ViabilityKernel` of the active phase's `closedGuard`, (2) perpetual progress
(`CanStep`) at every reachable state in both phases, and (3) a genuinely enabled `.reconfig` swap
transition from every reachable phase-1 state (no deadlock, no vacuous swap). -/
theorem rewriteStepLive
    {S₁ S₁' Obs₁ Obs₁' Dist₁ Dist₁' Int₁ Int₁' Ext Env : Type}
    (A : OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (A' : OpenComponent S₁' Obs₁' Dist₁' Int₁' Ext)
    {init₁ : S₁} {init₁' : S₁'}
    (cA : InterfaceContract A init₁)
    (cA' : InterfaceContract A' init₁')
    (obs₁ : (Ext → Nat) → Obs₁)
    (obs₁' : (Ext → Nat) → Obs₁')
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat)
    (jointAdm envReq₁ envReq₂ : Env → Prop)
    (hLive₁ : NonBlockingAdm cA jointAdm envReq₁)
    (hLive₂ : NonBlockingAdm cA' jointAdm envReq₂)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (cap_le : ∀ k, cA'.preCapExt k ≤ cA.preCapExt k)
    (post_le : ∀ k, cA'.postBudgetExt k ≤ cA.postBudgetExt k)
    (sil_le : cA'.maxSilence ≤ cA.maxSilence)
    (lag_le : cA'.maxLag ≤ cA.maxLag)
    (obs_detects₁ : ∀ x k, x k < warnLevel k → cA.warnObs (obs₁ x))
    (obs_detects₂ : ∀ x k, x k < warnLevel k → cA'.warnObs (obs₁' x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ cA.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_budget : ∀ k, cA.postBudgetExt k + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (cA.maxLag + 1) * (cA.preCapExt k + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k + cA.eta init₁ * (cA.preCapExt k + envCap k) ≤ x₀ k)
    (hTarget : ∀ st₁, closedInv cA envCap x_crit st₁ →
      ∃ s', cA'.K s' ∧ cA'.eta s' ≤ cA.eta st₁.2) :
    let P := ReconfigProcess A A' cA cA' obs₁ obs₁' channel G envDraw jointAdm
    ViabilityKernel P
      (fun st => match st with
        | .inl st₁ => closedGuard A cA x_crit st₁
        | .inr st₂ => closedGuard A' cA' x_crit st₂)
      (.inl (x₀, init₁)) ∧
    (∀ st, Reach P (.inl (x₀, init₁)) st → CanStep P st) ∧
    (∀ st₁, Reach P (.inl (x₀, init₁)) (.inl st₁) →
      ∃ s' st', P.step (.inl st₁) (.reconfig s') st') := by
  intro P
  let Inv : Sum ((Ext → Nat) × S₁) ((Ext → Nat) × S₁') → Prop
    | .inl st₁ => closedInv cA envCap x_crit st₁
    | .inr st₂ => closedInv cA' envCap x_crit st₂
  have v₁ := closeContractViable A cA obs₁ channel G envDraw envCap jointAdm env_within
    x_crit warnLevel H_safe x₀ obs_detects₁ channel_fires G_rises post_viable post_budget
    warn_margin init_margin
  have cert₂ := (closeContractViable A' cA' obs₁' channel G envDraw envCap jointAdm env_within
    x_crit warnLevel H_safe
    (fun k => x_crit k + cA'.eta init₁' * (cA'.preCapExt k + envCap k))
    obs_detects₂
    (fun load env adm le => channel_fires load env adm (Nat.le_trans le sil_le))
    G_rises post_viable
    (fun k => Nat.le_trans (Nat.add_le_add_right (post_le k) _) (post_budget k))
    (fun k => Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_succ lag_le)
        (Nat.add_le_add_right (cap_le k) _)) _)
      (warn_margin k))
    (fun _ => Nat.le_refl _)).2
  have fullCert : ViabilityCert P
      (fun st => match st with
        | .inl st₁ => closedGuard A cA x_crit st₁
        | .inr st₂ => closedGuard A' cA' x_crit st₂)
      Inv := by
    refine ⟨?_, ?_⟩
    · intro st hInv
      cases st with
      | inl st₁ => exact v₁.2.within st₁ hInv
      | inr st₂ => exact cert₂.within st₂ hInv
    · intro st act st' hstep hInv
      cases st with
      | inl st₁ =>
        cases act with
        | stepLeft env d =>
          match hstep with
          | ⟨envOk, tolOk, hEq⟩ =>
            subst hEq
            exact v₁.2.closed st₁ (env, d) _ ⟨⟨envOk, tolOk⟩, rfl⟩ hInv
        | stepRight _ _ => exact False.elim hstep
        | reconfig s' =>
          match hstep with
          | ⟨hK', hEta', hEq⟩ =>
            subst hEq
            refine ⟨hK', fun k => ?_⟩
            have etaMul : cA'.eta s' * (cA'.preCapExt k + envCap k) ≤
                cA.eta st₁.2 * (cA.preCapExt k + envCap k) :=
              Nat.mul_le_mul hEta' (Nat.add_le_add_right (cap_le k) _)
            exact Nat.le_trans (Nat.add_le_add_left etaMul (x_crit k)) (hInv.2 k)
      | inr st₂ =>
        cases act with
        | stepLeft _ _ => exact False.elim hstep
        | stepRight env d' =>
          match hstep with
          | ⟨envOk, tolOk, hEq⟩ =>
            subst hEq
            exact cert₂.closed st₂ (env, d') _ ⟨⟨envOk, tolOk⟩, rfl⟩ hInv
        | reconfig _ => exact False.elim hstep
  refine ⟨fullCert.kernel v₁.1, ?_, ?_⟩
  · intro st _
    cases st with
    | inl st₁ =>
      obtain ⟨⟨env, hReq⟩, hAll⟩ := hLive₁
      obtain ⟨hAdm, d, hTol⟩ := hAll env hReq
      exact ⟨.stepLeft env d, .inl (closedStep A obs₁ channel G envDraw st₁ (env, d)),
        hAdm, hTol, rfl⟩
    | inr st₂ =>
      obtain ⟨⟨env, hReq⟩, hAll⟩ := hLive₂
      obtain ⟨hAdm, d', hTol'⟩ := hAll env hReq
      exact ⟨.stepRight env d', .inr (closedStep A' obs₁' channel G envDraw st₂ (env, d')),
        hAdm, hTol', rfl⟩
  · intro st₁ hReach
    have hInv : closedInv cA envCap x_crit st₁ := fullCert.closed.reach hReach v₁.1
    obtain ⟨s', hK', hEta'⟩ := hTarget st₁ hInv
    exact ⟨s', .inr (st₁.1, s'), hK', hEta', rfl⟩

/-! ## 7. Pure observation widening separation (`OneOperator.CanKeep`) -/

namespace PureObsWitness

/-- Monotone regeneration rule: `0` when post-draw stock is `≤ 5`, `1` when `≥ 6`. -/
def gSub (_ : Unit) (e : Unit → Nat) : Nat := if e () ≤ 5 then 0 else 1

theorem gSubRises : ∀ k : Unit, Rises (gSub k) :=
  fun _ e₁ e₂ below =>
    match Nat.decLe (e₁ ()) 5 with
    | isTrue h₁ => Nat.le_trans (Nat.le_of_eq (if_pos h₁)) (zeroLeAny _)
    | isFalse h₁ =>
      have h₂ : ¬ e₂ () ≤ 5 := fun le₂ => h₁ (Nat.le_trans (below ()) le₂)
      Nat.le_trans (Nat.le_of_eq (if_neg h₁)) (Nat.le_of_eq (if_neg h₂).symm)

/-- Action draw: `false` draws `0`, `true` draws `1`. -/
def pureObsDraw (a : Bool) : Nat := if a then 1 else 0

/-- Safety guard: `4 ≤ x ∧ x ≤ 7`. -/
def pureObsGuard (x : Nat) : Prop := 4 ≤ x ∧ x ≤ 7

/-- Boolean indicator of `pureObsGuard`. -/
def inGuardBool (x : Nat) : Bool := Nat.ble 4 x && Nat.ble x 7

private theorem inGuardBoolTrueOfGuard {x : Nat} (h : pureObsGuard x) :
    inGuardBool x = true := by
  unfold inGuardBool
  rw [Nat.ble_eq_true_of_le h.1, Nat.ble_eq_true_of_le h.2]
  rfl

private theorem guardOfInGuardBoolTrue {x : Nat} (h : inGuardBool x = true) :
    pureObsGuard x := by
  unfold inGuardBool at h
  cases h₁ : Nat.ble 4 x with
  | false =>
    rw [h₁] at h
    exact Bool.noConfusion h
  | true =>
    rw [h₁] at h
    exact ⟨Nat.le_of_ble_eq_true h₁, Nat.le_of_ble_eq_true h⟩

/-- Single shared process on `Nat` with action set `Bool`, driven by `coupledStep gSub`. -/
def pureObsProc : Process Nat Bool where
  step x a y := y = coupledStep gSub (fun _ => pureObsDraw a) (fun _ => x) ()

/-- Blind narrow observation exposing nothing (`Unit`). -/
def obsNarrow (_ : Nat) : Unit := ()

/-- Guard-aware narrow observation exposing only whether `pureObsGuard` holds. -/
def obsNarrowWithGuard (x : Nat) : Bool := inGuardBool x

/-- Widened observation adding the single threshold bit `Nat.blt x 6` to the same guard bit. -/
def obsWide (x : Nat) : Bool × Bool := (Nat.blt x 6, inGuardBool x)

/-- Bare threshold observation `Nat.blt x 6` without the guard bit. -/
def obsPlainBlt (x : Nat) : Bool := Nat.blt x 6

/-- Build a `Unit.Triple` over the identical `pureObsProc`, `Bool` actions, and `pureObsGuard`. -/
def pureObsTriple {O : Type} (obs : Nat → O) : Triple Nat Bool O where
  proc := pureObsProc
  window := obs
  guard := pureObsGuard

private theorem canKeepGuard {O : Type} {obs : Nat → O} {x : Nat}
    (h : CanKeep (pureObsTriple obs) x) : pureObsGuard x :=
  ((gfpFixed (chooseOpMono (pureObsTriple obs)) x).mp h).elim fun _ ok => (ok x rfl).1

private theorem narrowFiberFails {O : Type} {obs : Nat → O}
    (hSame : obs 4 = obs 7) {s : Nat} (hs : obs s = obs 4) :
    ¬ CanKeep (pureObsTriple obs) s := by
  intro hKeep
  obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono (pureObsTriple obs)) s).mp hKeep
  cases a with
  | false =>
    have h7 : CanKeep (pureObsTriple obs) 8 :=
      (ok 7 (hs.trans hSame)).2.2 8 rfl
    exact absurd (canKeepGuard h7).2 (by decide)
  | true =>
    have h4 : CanKeep (pureObsTriple obs) 3 :=
      (ok 4 hs).2.2 3 rfl
    exact absurd (canKeepGuard h4).1 (by decide)

private theorem wideAcceptsGuard {x : Nat} (hx : pureObsGuard x) :
    CanKeep (pureObsTriple obsWide) x := by
  refine (canKeepIff (pureObsTriple obsWide) x).mpr ⟨pureObsGuard, hx, ?_⟩
  intro r hr
  have hrG : inGuardBool r = true := inGuardBoolTrueOfGuard hr
  cases hLt : Nat.blt r 6 with
  | true =>
    refine ⟨false, fun y hEq => ?_⟩
    have hFst : Nat.blt y 6 = true := (congrArg Prod.fst hEq).symm.trans hLt
    have hSnd : inGuardBool y = true := (congrArg Prod.snd hEq).symm.trans hrG
    have hyG : pureObsGuard y := guardOfInGuardBoolTrue hSnd
    have hyLe5 : y ≤ 5 := Nat.le_of_succ_le_succ (Nat.le_of_ble_eq_true hFst)
    refine ⟨hyG, ⟨_, rfl⟩, fun t ht => ?_⟩
    subst ht
    have hStepEq : coupledStep gSub (fun _ => pureObsDraw false) (fun _ => y) () = y := by
      change (y - 0) + (if y - 0 ≤ 5 then 0 else 1) = y
      rw [Nat.sub_zero, if_pos hyLe5, Nat.add_zero]
    rw [hStepEq]
    exact hyG
  | false =>
    refine ⟨true, fun y hEq => ?_⟩
    have hFst : Nat.blt y 6 = false := (congrArg Prod.fst hEq).symm.trans hLt
    have hSnd : inGuardBool y = true := (congrArg Prod.snd hEq).symm.trans hrG
    have hyG : pureObsGuard y := guardOfInGuardBoolTrue hSnd
    have hGe6 : 6 ≤ y := by
      cases Nat.lt_or_ge y 6 with
      | inl lt =>
        have : Nat.blt y 6 = true := natBltTrueOfLt lt
        rw [this] at hFst
        exact Bool.noConfusion hFst
      | inr ge => exact ge
    refine ⟨hyG, ⟨_, rfl⟩, fun t ht => ?_⟩
    subst ht
    have hSub : y - 1 = 5 ∨ y - 1 = 6 := by
      cases Nat.eq_or_lt_of_le hGe6 with
      | inl eq6 => subst eq6; exact Or.inl rfl
      | inr gt6 =>
        have eq7 : y = 7 := Nat.le_antisymm hyG.2 gt6
        subst eq7
        exact Or.inr rfl
    cases hSub with
    | inl h5 =>
      have hStepEq : coupledStep gSub (fun _ => pureObsDraw true) (fun _ => y) () = 5 := by
        unfold coupledStep gSub pureObsDraw
        change (y - 1) + (if y - 1 ≤ 5 then 0 else 1) = 5
        rw [h5]
        rfl
      rw [hStepEq]
      exact ⟨by decide, by decide⟩
    | inr h6 =>
      have hStepEq : coupledStep gSub (fun _ => pureObsDraw true) (fun _ => y) () = 7 := by
        unfold coupledStep gSub pureObsDraw
        change (y - 1) + (if y - 1 ≤ 5 then 0 else 1) = 7
        rw [h6]
        rfl
      rw [hStepEq]
      exact ⟨by decide, by decide⟩

/-- Plain `Nat.blt x 6` without the guard bit fails `OneOperator.CanKeep` on `Nat` because
out-of-guard states `0` and `8` share the observation fibers of `4` and `7`. -/
theorem pureObsPlainBltFails :
    ¬ CanKeep (pureObsTriple obsPlainBlt) 4 ∧
    ¬ CanKeep (pureObsTriple obsPlainBlt) 7 :=
  ⟨fun h => by
      obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono (pureObsTriple obsPlainBlt)) 4).mp h
      exact absurd (ok 0 rfl).1.1 (by decide),
   fun h => by
      obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono (pureObsTriple obsPlainBlt)) 7).mp h
      exact absurd (ok 8 rfl).1.2 (by decide)⟩

end PureObsWitness

/-- Pure observation widening separation with identical `Process`, identical action set `Bool`,
monotone regeneration (`PureObsWitness.gSub`), and identical guard `4 ≤ x ∧ x ≤ 7`:
1. `gSub` is monotone (`Rises`).
2. Concrete transitions separate the boundaries: `4` stays safe on `false` (`4 ↦ 4`) and leaves
   the guard on `true` (`4 ↦ 3`); `7` leaves the guard on `false` (`7 ↦ 8`) and stays safe on
   `true` (`7 ↦ 7`).
3. Both the blind `Unit` observer (`obsNarrow`) and the guard-aware observer
   (`obsNarrowWithGuard`) fail `OneOperator.CanKeep` at `4` and `7`.
4. Adding the single threshold bit `Nat.blt x 6` (`obsWide`) makes `OneOperator.CanKeep` hold at
   both `4` and `7`. -/
theorem widenInterfacePureObsSeparation :
    (∀ k : Unit, Rises (PureObsWitness.gSub k)) ∧
    (PureObsWitness.pureObsProc.step 4 false 4 ∧
     PureObsWitness.pureObsProc.step 4 true 3 ∧
     ¬ PureObsWitness.pureObsGuard 3 ∧
     PureObsWitness.pureObsProc.step 7 false 8 ∧
     ¬ PureObsWitness.pureObsGuard 8 ∧
     PureObsWitness.pureObsProc.step 7 true 7) ∧
    (¬ CanKeep (PureObsWitness.pureObsTriple PureObsWitness.obsNarrow) 4 ∧
     ¬ CanKeep (PureObsWitness.pureObsTriple PureObsWitness.obsNarrow) 7) ∧
    (¬ CanKeep (PureObsWitness.pureObsTriple PureObsWitness.obsNarrowWithGuard) 4 ∧
     ¬ CanKeep (PureObsWitness.pureObsTriple PureObsWitness.obsNarrowWithGuard) 7) ∧
    (CanKeep (PureObsWitness.pureObsTriple PureObsWitness.obsWide) 4 ∧
     CanKeep (PureObsWitness.pureObsTriple PureObsWitness.obsWide) 7) :=
  ⟨PureObsWitness.gSubRises,
   ⟨rfl, rfl, fun h => absurd h.1 (by decide), rfl, fun h => absurd h.2 (by decide), rfl⟩,
   ⟨PureObsWitness.narrowFiberFails rfl rfl,
    PureObsWitness.narrowFiberFails rfl rfl⟩,
   ⟨PureObsWitness.narrowFiberFails rfl rfl,
    PureObsWitness.narrowFiberFails rfl rfl⟩,
   ⟨PureObsWitness.wideAcceptsGuard ⟨by decide, by decide⟩,
    PureObsWitness.wideAcceptsGuard ⟨by decide, by decide⟩⟩⟩

end Dao.Core.Structure.OpenInterfaceContracts
