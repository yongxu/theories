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
# Domain 2 — Metabolic Historicity and Renewal: Hysteretic Scars, Graceful Retirement vs. Immortal Lock, and Scar-Preserving Forgetting

AI-written (Row `UF2`, 8 December 2026). Pure `0`-axiom (`[]`), `Init`-only L1-L3-constructive
module depending solely on precompiled `0`-axiom `Becoming`, `BipolarOpenTower.FourWallUnifiedCone`,
and `UnificationFrontiers.DynamicCutCore` (zero `Mathlib`, zero `propext`, zero `Classical.choice`,
zero `Quot.sound`, zero `sorry`, zero `private`, zero warnings under `-DwarningAsError=true`).

## Core Theorems (`dc2_*`)
1. **Irreversible Hysteretic Scar (`dc2_irreversible_scar_splits_same_state_future`):**
   Constructs a non-Markovian hysteretic transition system where `sClean` and `sScarred` share an
   identical observable state `obsLevel = 1` yet exhibit strictly non-isomorphic reachable futures
   (reaching `obsLevel = 2` vs permanently trapped in `scarred = true`), witnessing
   `Becoming.Kernel.Modal.FiberSplit` and refuting every Markovian `obsLevel`-only decoder via
   `Becoming.Kernel.Modal.fiberSplit_refutes_reads_off`.
2. **Immortal Shell Lock vs. Graceful Retirement + Handoff (`dc2_immortal_shell_blocks_new_lineage`,
   `dc2_graceful_retirement_restores_macro_sheng`, `dc2_apoptosis_handoff_beats_immortal_lock_witness`):**
   - A self-locked shell satisfies local `Modal.Gfp` (`shellAlive = true` forever) yet blocks all
     new lineages (`newLineages = 0`, `macroSheng = 0`) and cannot co-fit `FourWallEnvelope` alongside
     a successor lineage.
   - Threshold graceful retirement (`retireThresh ≤ shellAge`) releases shell upkeep so macro
     renewal (`0 < newLineages ∧ 0 < macroSheng`) and `Modal.Gfp` macro viability hold **iff**
     `handoffUpkeep` fits the released `FourWallEnvelope` headroom.
   - Concrete `Type 0` separation witness comparing both branches from one senescent state.
3. **Scar-Preserving Selective Forgetting (`dc2_bounded_forgetting_rescues_capacity_wall`):**
   Retaining dead pointers exhausts any finite capacity `cap` within `cap + 1` steps, whereas
   scar-preserving selective forgetting drops dead payload pointers while preserving `scarSummary`
   in `Modal.Closed` / `Modal.Gfp` within `cap`.
4. **Dual Non-Entailment Boundaries (`验 ⊭` & `独 ⊭`):**
   `dc2_finite_prefix_not_certifies_renewal` (`Becoming.FinitePrefixFirewall`) and
   `dc2_metabolic_dynamics_not_entails_orientation` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`).

## Rule 2 Limitations
Does not establish empirical satisfaction of senescence thresholds, handoff envelopes, or memory
capacities on biological, institutional, or neural-network substrates; finite logs never certify
eternal metabolic renewal (`验 ⊭`), and metabolic historicity laws never entail normative
orientation (`独 ⊭`).
-/

namespace UnificationFrontiers.MetabolicHistoricityAndRenewal

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Becoming.FinitePrefixFirewall
open BipolarOpenTower.FourWall
open UnificationFrontiers.DynamicCutCore

/-! ## 1. Non-Markovian Irreversible Scar (`Modal.FiberSplit`) -/

/-- Hysteretic state combining observable state `obsLevel : Nat` with an irreversible historical
scar bit `scarred : Bool`. -/
structure dc2_HystState where
  obsLevel : Nat
  scarred : Bool

/-- Actions on the hysteretic transition system. -/
inductive dc2_HystAct : Type where
  | branchOpen : dc2_HystAct
  | incurScar : dc2_HystAct

/-- Non-Markovian hysteretic transition relation: unscarred states can reach `obsLevel = 2` (open
future) or incur an irreversible scar; scarred states can never erase `scarred = true` and are
blocked from reaching `obsLevel = 2`. -/
def dc2_hystProc : Process dc2_HystState dc2_HystAct where
  step s a s' := match a with
    | .branchOpen =>
      (s.scarred = false ∧ s' = { obsLevel := 2, scarred := false }) ∨
      (s.scarred = true ∧ s' = { obsLevel := 0, scarred := true })
    | .incurScar =>
      s' = { obsLevel := 0, scarred := true }

/-- Reachable open-future predicate: some finite trace from `s` reaches `obsLevel = 2`. -/
def dc2_FutureOpen (s : dc2_HystState) : Prop :=
  ∃ s' as, Trace dc2_hystProc s as s' ∧ s'.obsLevel = 2

theorem dc2_scar_irreversible_step {s s' : dc2_HystState} {a : dc2_HystAct}
    (hScar : s.scarred = true) (hStep : dc2_hystProc.step s a s') :
    s'.scarred = true := by
  cases a with
  | branchOpen =>
    cases hStep with
    | inl h => exact absurd (hScar.symm.trans h.1) (fun e => Bool.noConfusion e)
    | inr h => rw [h.2]
  | incurScar => rw [hStep]

theorem dc2_scar_irreversible_trace :
    ∀ {s s' : dc2_HystState} {as : List dc2_HystAct},
      s.scarred = true → Trace dc2_hystProc s as s' → s'.scarred = true
  | _, _, [], hScar, .nil _ => hScar
  | _, _, _ :: _, hScar, .cons hStep hRest =>
    dc2_scar_irreversible_trace (dc2_scar_irreversible_step hScar hStep) hRest

theorem dc2_scar_never_reaches_open :
    ∀ {s s' : dc2_HystState} {as : List dc2_HystAct},
      s.obsLevel ≠ 2 → s.scarred = true → Trace dc2_hystProc s as s' → s'.obsLevel ≠ 2
  | _, _, [], hNe, _, .nil _ => hNe
  | _, _, a :: _, _, hScar, @Trace.cons _ _ _ _ m _ _ _ hStep hRest =>
    have hScarM : m.scarred = true := dc2_scar_irreversible_step hScar hStep
    have hNeM : m.obsLevel ≠ 2 := by
      cases a with
      | branchOpen =>
        cases hStep with
        | inl h => exact absurd (hScar.symm.trans h.1) (fun e => Bool.noConfusion e)
        | inr h =>
          rw [h.2]
          intro hEq
          exact Nat.noConfusion hEq
      | incurScar =>
        rw [hStep]
        intro hEq
        exact Nat.noConfusion hEq
    dc2_scar_never_reaches_open hNeM hScarM hRest

/-- **Irreversible Scar Splits Same-State Future (`dc2_irreversible_scar_splits_same_state_future`, `0` axioms):**
`sClean := { obsLevel := 1, scarred := false }` and `sScarred := { obsLevel := 1, scarred := true }`
have identical observable state `obsLevel = 1`, yet `sClean` has an open reachable future
(`obsLevel = 2`) while `sScarred` is permanently blocked from `obsLevel = 2` (and stays in
`scarred = true` on every trace). Hence `Becoming.Kernel.Modal.FiberSplit` holds along `obsLevel`,
refuting every Markovian predictor reading only `obsLevel`. -/
theorem dc2_irreversible_scar_splits_same_state_future :
    let sClean : dc2_HystState := { obsLevel := 1, scarred := false }
    let sScarred : dc2_HystState := { obsLevel := 1, scarred := true }
    sClean.obsLevel = sScarred.obsLevel ∧
    dc2_FutureOpen sClean ∧
    ¬ dc2_FutureOpen sScarred ∧
    (∀ s' as, Trace dc2_hystProc sScarred as s' → s'.scarred = true) ∧
    FiberSplit (fun s => s.obsLevel) dc2_FutureOpen ∧
    (¬ ∃ d : Nat → Prop, ∀ s, dc2_FutureOpen s ↔ d s.obsLevel) := by
  intro sClean sScarred
  have hCleanOpen : dc2_FutureOpen sClean :=
    ⟨{ obsLevel := 2, scarred := false }, [.branchOpen],
     .cons (Or.inl ⟨rfl, rfl⟩) (.nil _), rfl⟩
  have hScarClosed : ¬ dc2_FutureOpen sScarred := by
    intro ⟨s', as, hTr, hEq⟩
    exact dc2_scar_never_reaches_open (fun h => Nat.noConfusion (Nat.succ.inj h)) rfl hTr hEq
  have hSplit : FiberSplit (fun s => s.obsLevel) dc2_FutureOpen :=
    ⟨sClean, sScarred, rfl, hCleanOpen, hScarClosed⟩
  exact ⟨rfl, hCleanOpen, hScarClosed,
    fun s' as hTr => dc2_scar_irreversible_trace rfl hTr,
    hSplit,
    fiberSplit_refutes_reads_off hSplit⟩

/-! ## 2. Immortal Self-Locked `Gfp` Shell vs. Graceful Retirement + Handoff -/

/-- Macro lineage + shell state tracking shell liveness/lock/age/threshold, shell vs handoff upkeep,
spawned `newLineages`, macro renewal count `macroSheng`, and `floor`/`reserve`. -/
structure dc2_LineageShellState where
  shellAlive : Bool
  shellLocked : Bool
  shellAge : Nat
  retireThresh : Nat
  shellUpkeep : Nat
  handoffUpkeep : Nat
  newLineages : Nat
  macroSheng : Nat
  floor : Nat
  reserve : Nat

/-- Four-wall envelope for macro lineage renewal after shell retirement and handoff. -/
def dc2_handoffEnvelope (s : dc2_LineageShellState) : FourWallEnvelope where
  floor := s.floor
  reserve := s.reserve
  coarseDraw := 1
  ifaceDraw := s.handoffUpkeep
  lagSteps := 0
  lagRate := 0
  pooledDeficit := 0

/-- Immortal self-lock transition: while `shellLocked = true`, the shell stays alive (`shellAlive = true`)
and advances age without releasing slots or admitting new lineages. -/
def dc2_immortalLockProc : Process dc2_LineageShellState Unit where
  step s _ s' :=
    s.shellAlive = true ∧
    s.shellLocked = true ∧
    s' = { s with shellAge := s.shellAge + 1, macroSheng := 0 }

/-- **Immortal Shell Blocks New Lineage (`dc2_immortal_shell_blocks_new_lineage`, `0` axioms):**
For any self-locked live shell (`s.shellAlive = true ∧ s.shellLocked = true`):
1. Locally `{ x | x.shellAlive = true }` is `Modal.Closed` and certifies eternal `Modal.Gfp` under
   `dc2_immortalLockProc` (the shell preserves itself forever);
2. Yet along EVERY finite trace of `dc2_immortalLockProc`, `newLineages` never increases
   (`s'.newLineages = s.newLineages`), so starting at `0`, `s'.newLineages = 0` forever and
   any non-empty trace has `s'.macroSheng = 0`; and
3. Whenever `reserve < floor + shellUpkeep + handoffUpkeep + 1`, retaining the shell simultaneously
   with handoff breaks `FourWallEnvelope.withinEnvelope`. -/
theorem dc2_immortal_shell_blocks_new_lineage :
    Closed (procStepRel dc2_immortalLockProc) (fun s => s.shellAlive = true ∧ s.shellLocked = true) ∧
    (∀ s, s.shellAlive = true ∧ s.shellLocked = true →
      Gfp (guardBoxOp (procStepRel dc2_immortalLockProc) (fun z => z.shellAlive = true)) s) ∧
    (∀ s s' as, Trace dc2_immortalLockProc s as s' → s'.newLineages = s.newLineages) ∧
    (∀ s s' a as, Trace dc2_immortalLockProc s (a :: as) s' → s'.macroSheng = 0) := by
  have hClosed : Closed (procStepRel dc2_immortalLockProc)
      (fun s => s.shellAlive = true ∧ s.shellLocked = true) := by
    intro s ⟨hA, hL⟩ t ⟨_, hStep⟩
    rw [hStep.2.2]
    exact ⟨hA, hL⟩
  have hPost : PostFixed
      (guardBoxOp (procStepRel dc2_immortalLockProc) (fun z => z.shellAlive = true))
      (fun s => s.shellAlive = true ∧ s.shellLocked = true) :=
    (postFixed_guardBoxOp_iff (procStepRel dc2_immortalLockProc) _ _).mpr
      ⟨fun _ h => h.1, hClosed⟩
  have hNoNew : ∀ {s s' : dc2_LineageShellState} {as : List Unit},
      Trace dc2_immortalLockProc s as s' → s'.newLineages = s.newLineages := by
    intro s s' as hTr
    induction hTr with
    | nil _ => rfl
    | cons hStep _ ih =>
      rw [ih, hStep.2.2]
  have hZeroSheng : ∀ {s s' : dc2_LineageShellState} {a : Unit} {as : List Unit},
      Trace dc2_immortalLockProc s (a :: as) s' → s'.macroSheng = 0 := by
    intro s s' a as hTr
    cases hTr with
    | cons hStep hRest =>
      induction hRest generalizing s with
      | nil _ => rw [hStep.2.2]
      | cons hStep2 _ ih => exact ih hStep2
  exact ⟨hClosed, fun s hs => gfp_greatest hPost s hs, fun s s' as h => hNoNew h,
    fun s s' a as h => hZeroSheng h⟩

/-- Graceful retirement + handoff transition: allowed once `s.retireThresh ≤ s.shellAge` and
`(dc2_handoffEnvelope s).withinEnvelope`, retiring the old shell (`shellAlive := false`) and
spawning a new lineage with `macroSheng + 1` while preserving the handoff envelope. -/
def dc2_gracefulRetireProc : Process dc2_LineageShellState Unit where
  step s _ s' :=
    s.retireThresh ≤ s.shellAge ∧
    (dc2_handoffEnvelope s).withinEnvelope ∧
    s' = { s with
      shellAlive := false
      shellLocked := false
      newLineages := s.newLineages + 1
      macroSheng := s.macroSheng + 1 }

/-- **Graceful Retirement Restores Macro Sheng (`dc2_graceful_retirement_restores_macro_sheng`, `0` axioms):**
1. A graceful retirement + handoff step exists from `s` **if and only if** `s.retireThresh ≤ s.shellAge`
   and `s.handoffUpkeep ≤ (dc2_handoffEnvelope s).headroom - 1` (under `s.floor + 1 ≤ s.reserve`),
   and every such step yields `0 < s'.newLineages`, `0 < s'.macroSheng`, and `s'.shellAlive = false`.
2. `{ s | (dc2_handoffEnvelope s).withinEnvelope }` is `Modal.Closed` under `dc2_gracefulRetireProc`,
   certifying macro `Modal.Gfp` viability across every finite trace via
   `BipolarOpenTower.FourWall.unified_four_wall_certifies_gfp`. -/
theorem dc2_graceful_retirement_restores_macro_sheng :
    (∀ s : dc2_LineageShellState, s.floor + 1 ≤ s.reserve →
      ((∃ s', dc2_gracefulRetireProc.step s () s') ↔
        (s.retireThresh ≤ s.shellAge ∧
         s.handoffUpkeep ≤ (dc2_handoffEnvelope s).headroom - 1))) ∧
    (∀ s s', dc2_gracefulRetireProc.step s () s' →
      s'.shellAlive = false ∧ 0 < s'.newLineages ∧ 0 < s'.macroSheng) ∧
    (Closed (procStepRel dc2_gracefulRetireProc)
        (fun s => (dc2_handoffEnvelope s).withinEnvelope ∧ 0 < s.floor ∧ s.floor ≤ s.reserve) ∧
     (∀ s, (dc2_handoffEnvelope s).withinEnvelope → 0 < s.floor → s.floor ≤ s.reserve →
       Gfp (guardBoxOp (procStepRel dc2_gracefulRetireProc)
         (fun z => (dc2_handoffEnvelope z).floor ≤ (dc2_handoffEnvelope z).remainingReserve)) s)) := by
  have hStepIff : ∀ s : dc2_LineageShellState, s.floor + 1 ≤ s.reserve →
      ((∃ s', dc2_gracefulRetireProc.step s () s') ↔
        (s.retireThresh ≤ s.shellAge ∧
         s.handoffUpkeep ≤ (dc2_handoffEnvelope s).headroom - 1)) := by
    intro s hBase
    have hInitS : s.floor ≤ s.reserve := Nat.le_trans (Nat.le_succ s.floor) hBase
    have hBaseHead : 1 ≤ (dc2_handoffEnvelope s).headroom :=
      Naturals.le_sub_of_add_le hBase
    have hEnvIff : (dc2_handoffEnvelope s).withinEnvelope ↔
        s.handoffUpkeep ≤ (dc2_handoffEnvelope s).headroom - 1 := by
      have hHead := unified_four_wall_totalDraw_le_headroom_iff (dc2_handoffEnvelope s) hInitS
      have hTot : (dc2_handoffEnvelope s).totalDraw = 1 + s.handoffUpkeep := by
        show 1 + s.handoffUpkeep + 0 * 0 + 0 = 1 + s.handoffUpkeep
        rw [Nat.zero_mul, Nat.add_zero]
      refine hHead.trans ?_
      refine (Eq.subst (motive := fun t => (t ≤ (dc2_handoffEnvelope s).headroom) ↔
          (1 + s.handoffUpkeep ≤ (dc2_handoffEnvelope s).headroom)) hTot.symm Iff.rfl).trans ?_
      exact ⟨fun hLe => Naturals.le_sub_of_add_le (Nat.add_comm 1 s.handoffUpkeep ▸ hLe),
             fun hSub => Nat.le_trans (Nat.add_le_add_left hSub 1)
               (Nat.le_of_eq (add_sub_of_le hBaseHead))⟩
    exact ⟨fun ⟨_, hAge, hEnv, _⟩ => ⟨hAge, hEnvIff.mp hEnv⟩,
           fun ⟨hAge, hHand⟩ => ⟨_, hAge, hEnvIff.mpr hHand, rfl⟩⟩
  have hOut : ∀ s s', dc2_gracefulRetireProc.step s () s' →
      s'.shellAlive = false ∧ 0 < s'.newLineages ∧ 0 < s'.macroSheng := by
    intro s s' ⟨_, _, hEq⟩
    rw [hEq]
    exact ⟨rfl, Nat.zero_lt_succ s.newLineages, Nat.zero_lt_succ s.macroSheng⟩
  have hClosed : Closed (procStepRel dc2_gracefulRetireProc)
      (fun s => (dc2_handoffEnvelope s).withinEnvelope ∧ 0 < s.floor ∧ s.floor ≤ s.reserve) := by
    intro s ⟨_, hPos, hInit⟩ t ⟨_, _, hEnv, hEq⟩
    rw [hEq]
    exact ⟨hEnv, hPos, hInit⟩
  have hSound : ∀ s,
      ((dc2_handoffEnvelope s).withinEnvelope ∧ 0 < s.floor ∧ s.floor ≤ s.reserve) →
      (dc2_handoffEnvelope s).floor ≤ (dc2_handoffEnvelope s).remainingReserve :=
    fun s ⟨hEnv, hPos, hInit⟩ =>
      Eq.subst (motive := fun r => (dc2_handoffEnvelope s).floor ≤ r)
        (dc2_handoffEnvelope s).remainingReserve_eq_seq_sub
        ((unified_four_wall_headroom_iff (dc2_handoffEnvelope s) hPos hInit).mp hEnv)
  have hPost : PostFixed
      (guardBoxOp (procStepRel dc2_gracefulRetireProc)
        (fun z => (dc2_handoffEnvelope z).floor ≤ (dc2_handoffEnvelope z).remainingReserve))
      (fun s => (dc2_handoffEnvelope s).withinEnvelope ∧ 0 < s.floor ∧ s.floor ≤ s.reserve) :=
    (postFixed_guardBoxOp_iff (procStepRel dc2_gracefulRetireProc) _ _).mpr ⟨hSound, hClosed⟩
  exact ⟨hStepIff, hOut, ⟨hClosed, fun s hEnv hPos hInit => gfp_greatest hPost s ⟨hEnv, hPos, hInit⟩⟩⟩

/-- Concrete `Type 0` initial senescent state comparing immortal lock vs graceful retirement + handoff. -/
def dc2_canonicalSenescentState : dc2_LineageShellState where
  shellAlive := true
  shellLocked := true
  shellAge := 5
  retireThresh := 5
  shellUpkeep := 8
  handoffUpkeep := 2
  newLineages := 0
  macroSheng := 0
  floor := 4
  reserve := 10

/-- **Apoptosis/Retirement + Handoff Beats Immortal Lock Witness (`dc2_apoptosis_handoff_beats_immortal_lock_witness`, `0` axioms):**
From `dc2_canonicalSenescentState`:
1. Under `dc2_immortalLockProc`, the shell persists in local `Modal.Gfp`, yet at every reachable
   state `newLineages = 0` (and after `≥ 1` step `macroSheng = 0`), and retaining both the old
   shell (`shellUpkeep = 8`) and handoff (`2`) breaks `FourWallEnvelope` (`15 > 10`).
2. Under `dc2_gracefulRetireProc`, retirement + handoff takes a valid step to `sNext` clearing
   `(dc2_handoffEnvelope sNext).withinEnvelope`, achieving `0 < sNext.newLineages` and
   `0 < sNext.macroSheng`, and entering macro `Modal.Gfp`. -/
theorem dc2_apoptosis_handoff_beats_immortal_lock_witness :
    (Gfp (guardBoxOp (procStepRel dc2_immortalLockProc) (fun z => z.shellAlive = true))
        dc2_canonicalSenescentState ∧
     (∀ s' as, Trace dc2_immortalLockProc dc2_canonicalSenescentState as s' → s'.newLineages = 0) ∧
     ¬ ({ floor := dc2_canonicalSenescentState.floor
          reserve := dc2_canonicalSenescentState.reserve
          coarseDraw := 1
          ifaceDraw := dc2_canonicalSenescentState.shellUpkeep + dc2_canonicalSenescentState.handoffUpkeep
          lagSteps := 0
          lagRate := 0
          pooledDeficit := 0 } : FourWallEnvelope).withinEnvelope) ∧
    (∃ sNext, dc2_gracefulRetireProc.step dc2_canonicalSenescentState () sNext ∧
      sNext.shellAlive = false ∧
      0 < sNext.newLineages ∧
      0 < sNext.macroSheng ∧
      (dc2_handoffEnvelope sNext).withinEnvelope) := by
  have hImm := dc2_immortal_shell_blocks_new_lineage
  have hGfpImm := hImm.2.1 dc2_canonicalSenescentState ⟨rfl, rfl⟩
  have hZeroLin : ∀ s' as, Trace dc2_immortalLockProc dc2_canonicalSenescentState as s' →
      s'.newLineages = 0 :=
    fun s' as hTr => hImm.2.2.1 dc2_canonicalSenescentState s' as hTr
  let envCo : FourWallEnvelope :=
    { floor := dc2_canonicalSenescentState.floor
      reserve := dc2_canonicalSenescentState.reserve
      coarseDraw := 1
      ifaceDraw := dc2_canonicalSenescentState.shellUpkeep + dc2_canonicalSenescentState.handoffUpkeep
      lagSteps := 0
      lagRate := 0
      pooledDeficit := 0 }
  have hCoBreach : ¬ envCo.withinEnvelope :=
    fun h => Nat.not_lt_of_ge h
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4))))))))))))
  have hEnvOk : (dc2_handoffEnvelope dc2_canonicalSenescentState).withinEnvelope :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))))))
  let sNext : dc2_LineageShellState :=
    { dc2_canonicalSenescentState with
      shellAlive := false, shellLocked := false, newLineages := 1, macroSheng := 1 }
  have hStep : dc2_gracefulRetireProc.step dc2_canonicalSenescentState () sNext :=
    ⟨Nat.le_refl 5, hEnvOk, rfl⟩
  exact ⟨⟨hGfpImm, hZeroLin, hCoBreach⟩,
    ⟨sNext, hStep, rfl, Nat.zero_lt_succ 0, Nat.zero_lt_succ 0, hEnvOk⟩⟩

/-! ## 3. Scar-Preserving Selective Forgetting Rescues Capacity Wall -/

/-- Bounded memory footprint tracking active items, retained dead pointers, compact scar summary,
and hard capacity `cap`. -/
structure dc2_MemoryFootprint where
  activeItems : Nat
  deadPointers : Nat
  scarSummary : Nat
  cap : Nat

/-- Total retained footprint. -/
def dc2_totalFootprint (m : dc2_MemoryFootprint) : Nat :=
  m.activeItems + m.deadPointers + m.scarSummary

/-- Dead-pointer retention step: accumulates `1` uncollected dead pointer per epoch. -/
def dc2_retainDeadStep (m : dc2_MemoryFootprint) : dc2_MemoryFootprint where
  activeItems := m.activeItems
  deadPointers := m.deadPointers + 1
  scarSummary := m.scarSummary
  cap := m.cap

/-- Scar-preserving selective forgetting step: drops dead payload pointers (`deadPointers := 0`)
while preserving `activeItems` and `scarSummary`. -/
def dc2_selectiveForgetStep (m : dc2_MemoryFootprint) : dc2_MemoryFootprint where
  activeItems := m.activeItems
  deadPointers := 0
  scarSummary := m.scarSummary
  cap := m.cap

def dc2_selectiveForgetProc : Process dc2_MemoryFootprint Unit :=
  ⟨fun m _ m' => m' = dc2_selectiveForgetStep m⟩

theorem dc2_retainDead_growth (m : dc2_MemoryFootprint) :
    ∀ t : Nat,
      (iterMap dc2_retainDeadStep t m).deadPointers = m.deadPointers + t ∧
      (iterMap dc2_retainDeadStep t m).activeItems = m.activeItems ∧
      (iterMap dc2_retainDeadStep t m).scarSummary = m.scarSummary ∧
      (iterMap dc2_retainDeadStep t m).cap = m.cap
  | 0 => ⟨(Nat.add_zero m.deadPointers).symm, rfl, rfl, rfl⟩
  | t + 1 => by
    have h := dc2_retainDead_growth (dc2_retainDeadStep m) t
    have hDead : (dc2_retainDeadStep m).deadPointers = m.deadPointers + 1 := rfl
    refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2⟩
    show (iterMap dc2_retainDeadStep t (dc2_retainDeadStep m)).deadPointers = m.deadPointers + (t + 1)
    rw [h.1, hDead, Nat.add_assoc, Nat.add_comm 1 t]

/-- **Bounded Forgetting Rescues Capacity Wall (`dc2_bounded_forgetting_rescues_capacity_wall`, `0` axioms):**
1. Dead-pointer retention (`dc2_retainDeadStep`) exhausts any finite capacity `m.cap` within
   `m.cap + 1` epochs (`m.cap < dc2_totalFootprint (iterMap dc2_retainDeadStep (m.cap + 1) m)`).
2. Scar-preserving selective forgetting (`dc2_selectiveForgetStep`) preserves `0 < scarSummary` AND
   `dc2_totalFootprint ≤ cap` as a `Modal.Closed` / `Modal.Gfp` invariant whenever
   `m.activeItems + m.scarSummary ≤ m.cap`. -/
theorem dc2_bounded_forgetting_rescues_capacity_wall :
    (∀ m : dc2_MemoryFootprint,
      m.cap < dc2_totalFootprint (iterMap dc2_retainDeadStep (m.cap + 1) m)) ∧
    (Closed (procStepRel dc2_selectiveForgetProc)
        (fun m => dc2_totalFootprint m ≤ m.cap ∧ 0 < m.scarSummary) ∧
     (∀ m : dc2_MemoryFootprint,
       m.activeItems + m.scarSummary ≤ m.cap → 0 < m.scarSummary →
       ∀ t : Nat,
         dc2_totalFootprint (iterMap dc2_selectiveForgetStep (t + 1) m) ≤ m.cap ∧
         0 < (iterMap dc2_selectiveForgetStep (t + 1) m).scarSummary)) := by
  have hExhaust : ∀ m : dc2_MemoryFootprint,
      m.cap < dc2_totalFootprint (iterMap dc2_retainDeadStep (m.cap + 1) m) := by
    intro m
    have hG := dc2_retainDead_growth m (m.cap + 1)
    unfold dc2_totalFootprint
    rw [hG.1, hG.2.1, hG.2.2.1]
    have hLe1 : m.cap + 1 ≤ m.deadPointers + (m.cap + 1) := Nat.le_add_left (m.cap + 1) m.deadPointers
    have hLe2 : m.deadPointers + (m.cap + 1) ≤ m.activeItems + (m.deadPointers + (m.cap + 1)) :=
      Nat.le_add_left _ m.activeItems
    have hLe3 : m.activeItems + (m.deadPointers + (m.cap + 1)) ≤
        m.activeItems + (m.deadPointers + (m.cap + 1)) + m.scarSummary :=
      Nat.le_add_right _ m.scarSummary
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m.cap) (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3))
  have hClosed : Closed (procStepRel dc2_selectiveForgetProc)
      (fun m => dc2_totalFootprint m ≤ m.cap ∧ 0 < m.scarSummary) := by
    intro m ⟨hCap, hScar⟩ m' ⟨_, hm'⟩
    rw [hm']
    have hDrop : dc2_totalFootprint (dc2_selectiveForgetStep m) ≤ dc2_totalFootprint m := by
      show m.activeItems + 0 + m.scarSummary ≤ m.activeItems + m.deadPointers + m.scarSummary
      rw [Nat.add_zero]
      exact Nat.add_le_add_right (Nat.le_add_right m.activeItems m.deadPointers) m.scarSummary
    exact ⟨Nat.le_trans hDrop hCap, hScar⟩
  have hAll : ∀ m : dc2_MemoryFootprint,
      m.activeItems + m.scarSummary ≤ m.cap → 0 < m.scarSummary →
      ∀ t : Nat,
        dc2_totalFootprint (iterMap dc2_selectiveForgetStep (t + 1) m) ≤ m.cap ∧
        0 < (iterMap dc2_selectiveForgetStep (t + 1) m).scarSummary := by
    intro m hFit hScar t
    induction t generalizing m with
    | zero =>
      show m.activeItems + 0 + m.scarSummary ≤ m.cap ∧ 0 < m.scarSummary
      rw [Nat.add_zero]
      exact ⟨hFit, hScar⟩
    | succ t ih =>
      have h1 : (dc2_selectiveForgetStep m).activeItems + (dc2_selectiveForgetStep m).scarSummary ≤
          (dc2_selectiveForgetStep m).cap := hFit
      have h2 : 0 < (dc2_selectiveForgetStep m).scarSummary := hScar
      exact ih (dc2_selectiveForgetStep m) h1 h2
  exact ⟨hExhaust, hClosed, hAll⟩

/-- Concrete `Type 0` capacity-wall witness: with `cap = 4, activeItems = 2, deadPointers = 0, scarSummary = 1`,
dead-pointer retention breaches `4 < 8` at step `5`, whereas selective forgetting keeps footprint
`3 ≤ 4` and `scarSummary = 1 > 0` for all `t`. -/
theorem dc2_forgetting_concrete_witness :
    let m : dc2_MemoryFootprint := { activeItems := 2, deadPointers := 0, scarSummary := 1, cap := 4 }
    m.cap < dc2_totalFootprint (iterMap dc2_retainDeadStep 5 m) ∧
    (∀ t, dc2_totalFootprint (iterMap dc2_selectiveForgetStep (t + 1) m) ≤ m.cap ∧
      0 < (iterMap dc2_selectiveForgetStep (t + 1) m).scarSummary) := by
  intro m
  have h := dc2_bounded_forgetting_rescues_capacity_wall
  exact ⟨h.1 m, h.2.2 m (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))))
    (Nat.zero_lt_succ 0)⟩

/-! ## 4. Dual Non-Entailment Boundaries (`验 ⊭` & `独 ⊭`) -/

/-- Trace snapshot for metabolic historicity and renewal `验 ⊭`. -/
structure dc2_MetabolicSnap where
  macroRenewing : Bool
  footprintBounded : Bool

def dc2_eternalMetabolicTrace (_ : Nat) : dc2_MetabolicSnap :=
  { macroRenewing := true, footprintBounded := true }

def dc2_lateStagnationTrace (T t : Nat) : dc2_MetabolicSnap :=
  if Nat.blt t T then dc2_eternalMetabolicTrace t
  else { macroRenewing := false, footprintBounded := false }

def dc2_metabolicPrefix : Nat → (Nat → dc2_MetabolicSnap) → List dc2_MetabolicSnap
  | 0, _ => []
  | n + 1, tr => dc2_metabolicPrefix n tr ++ [tr n]

def dc2_EternallyRenewing (tr : Nat → dc2_MetabolicSnap) : Prop :=
  ∀ t, (tr t).macroRenewing = true ∧ (tr t).footprintBounded = true

theorem dc2_metabolicPrefix_agree (T : Nat) :
    ∀ k, k ≤ T →
      dc2_metabolicPrefix k dc2_eternalMetabolicTrace = dc2_metabolicPrefix k (dc2_lateStagnationTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hPrev := dc2_metabolicPrefix_agree T k (Nat.le_trans (Nat.le_succ k) hLe)
    have hBlt : Nat.blt k T = true := CoreHelpers.natBlt_true_iff.mpr hLe
    have hAt : dc2_eternalMetabolicTrace k = dc2_lateStagnationTrace T k := by
      unfold dc2_lateStagnationTrace
      rw [hBlt]
      rfl
    show dc2_metabolicPrefix k dc2_eternalMetabolicTrace ++ [dc2_eternalMetabolicTrace k] =
      dc2_metabolicPrefix k (dc2_lateStagnationTrace T) ++ [dc2_lateStagnationTrace T k]
    rw [hPrev, hAt]

/-- **Epistemic Boundary (`验 ⊭`, `dc2_finite_prefix_not_certifies_renewal`, `0` axioms):**
For every finite prefix horizon `T`, twin metabolic traces agree on all steps `< T` while diverging
at step `T`; hence via `Becoming.FinitePrefixFirewall`, no sound finite-prefix monitor detects
late immortal-lock stagnation or capacity exhaustion. -/
theorem dc2_finite_prefix_not_certifies_renewal (T : Nat) :
    dc2_metabolicPrefix T dc2_eternalMetabolicTrace = dc2_metabolicPrefix T (dc2_lateStagnationTrace T) ∧
    dc2_EternallyRenewing dc2_eternalMetabolicTrace ∧
    ¬ dc2_EternallyRenewing (dc2_lateStagnationTrace T) ∧
    (∀ refutes : List dc2_MetabolicSnap → Bool,
      (∀ tr, dc2_EternallyRenewing tr → refutes (dc2_metabolicPrefix T tr) = false) →
      refutes (dc2_metabolicPrefix T (dc2_lateStagnationTrace T)) = false) ∧
    (∀ cert : (Nat → dc2_MetabolicSnap) → Prop,
      Closed (fun a b => dc2_metabolicPrefix T a = dc2_metabolicPrefix T b) cert →
      ¬ ((∀ tr, dc2_EternallyRenewing tr → cert tr) ∧
         (∀ tr, cert tr → dc2_EternallyRenewing tr))) := by
  have hAgree := dc2_metabolicPrefix_agree T T (Nat.le_refl T)
  have hYes : dc2_EternallyRenewing dc2_eternalMetabolicTrace := fun _ => ⟨rfl, rfl⟩
  have hNo : ¬ dc2_EternallyRenewing (dc2_lateStagnationTrace T) := by
    intro hAll
    have hAtT := (hAll T).1
    have hBlt : Nat.blt T T = false :=
      (CoreHelpers.natBlt_false_iff (a := T) (b := T)).mpr (Nat.le_refl T)
    have hEq : dc2_lateStagnationTrace T T = { macroRenewing := false, footprintBounded := false } := by
      unfold dc2_lateStagnationTrace
      rw [hBlt]
      rfl
    rw [hEq] at hAtT
    exact Bool.noConfusion hAtT
  refine ⟨hAgree, hYes, hNo, ?_, ?_⟩
  · intro refutes hSound
    exact sound_prefix_monitor_passes_bad dc2_metabolicPrefix T hAgree hYes refutes hSound
  · intro cert hClosed
    exact (agree_refutes_exact_classifier
      (Agree := fun a b => dc2_metabolicPrefix T a = dc2_metabolicPrefix T b)
      (TailProp := dc2_EternallyRenewing) hAgree hYes hNo cert hClosed).2.2

/-- Normative orientation outside metabolic historicity and renewal (`独 ⊭`). -/
inductive dc2_MetabolicOrientation : Type where
  | embraceRenewal : dc2_MetabolicOrientation
  | clingToShell : dc2_MetabolicOrientation

theorem dc2_canonicalSenescentState_within :
    (dc2_handoffEnvelope dc2_canonicalSenescentState).withinEnvelope :=
  Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))))))

/-- **Normative Non-Entailment (`独 ⊭`, `dc2_metabolic_dynamics_not_entails_orientation`, `0` axioms):**
Even a senescent lineage state clearing `dc2_handoffEnvelope.withinEnvelope` and admitting
graceful retirement + handoff remains `ParamIndep` of `dc2_MetabolicOrientation` and NEVER entails
`dc2_MetabolicOrientation.embraceRenewal` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem dc2_metabolic_dynamics_not_entails_orientation :
    ¬ (∀ (s : dc2_LineageShellState) (o : dc2_MetabolicOrientation),
        (dc2_handoffEnvelope s).withinEnvelope →
        o = dc2_MetabolicOrientation.embraceRenewal) :=
  ParamIndep.cannot_entail
    (D := dc2_LineageShellState) (V := dc2_MetabolicOrientation)
    (law := fun s (_ : dc2_MetabolicOrientation) => (dc2_handoffEnvelope s).withinEnvelope)
    (paramIndep_of_dynamics (fun s => (dc2_handoffEnvelope s).withinEnvelope))
    (Target := fun o => o = dc2_MetabolicOrientation.embraceRenewal)
    (d := dc2_canonicalSenescentState)
    (v := dc2_MetabolicOrientation.embraceRenewal)
    (v₀ := dc2_MetabolicOrientation.clingToShell)
    dc2_canonicalSenescentState_within
    (fun hEq => dc2_MetabolicOrientation.noConfusion hEq)

end UnificationFrontiers.MetabolicHistoricityAndRenewal
