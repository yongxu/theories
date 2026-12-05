import GenerativeViability.CoreTheory

/-!
# Generative Viability Core Composition & Shared-Reserve Gates (`GenerativeViability.CoreComposition`)

Split leaf for `GenerativeViability.Core`: residual split triggers, congruence joins,
endogenous interior optimality, `OpenComposition`, Board Rule 9 bridges, and `SharedPoolProcess`.
-/

namespace GenerativeViability.Core

open Becoming
open Becoming.EndogenousHeadroomDP

theorem two_runs_same_post_history_agree {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat)
    (ifaceDraw : Partition X → Nat) (floor : Nat) (probes : List (Probe X)) (fallback : Act)
    (st₁ st₂ : ClosedState X) (hO : st₁.O = st₂.O) (hH : st₁.hist = st₂.hist)
    (hProbeOut : ∀ idx p,
      selectProbe xs acts stepDebit ifaceDraw floor st₁.O probes st₁.hist = some (idx, p) →
      p.read st₁.x = p.read st₂.x) :
    selectProbe xs acts stepDebit ifaceDraw floor st₁.O probes st₁.hist =
      selectProbe xs acts stepDebit ifaceDraw floor st₂.O probes st₂.hist ∧
    executedAction xs acts stepDebit ifaceDraw floor probes fallback st₁ =
      executedAction xs acts stepDebit ifaceDraw floor probes fallback st₂ := by
  have hSel : selectProbe xs acts stepDebit ifaceDraw floor st₁.O probes st₁.hist =
      selectProbe xs acts stepDebit ifaceDraw floor st₂.O probes st₂.hist := by
    rw [hO, hH]
  refine ⟨hSel, ?_⟩
  unfold executedAction
  cases h1 : selectProbe xs acts stepDebit ifaceDraw floor st₁.O probes st₁.hist with
  | none =>
    have h2 : selectProbe xs acts stepDebit ifaceDraw floor st₂.O probes st₂.hist = none :=
      hSel.symm.trans h1
    rw [h2, hO, hH]
  | some ip =>
    obtain ⟨idx, p⟩ := ip
    have h2 : selectProbe xs acts stepDebit ifaceDraw floor st₂.O probes st₂.hist = some (idx, p) :=
      hSel.symm.trans h1
    have hRead := hProbeOut idx p h1
    rw [h2]
    dsimp only [latestObsClass]
    rw [hO, hH, hRead]

def CandidateSplitProposal {X : Type} (O : Partition X) (p : Probe X) (x₁ x₂ : X) : Prop :=
  O.obs x₁ = O.obs x₂ ∧ p.read x₁ ≠ p.read x₂

/-- Causal one-step residual trigger (`closedLoopStep`, equivalently `closedLoopTrace ... 1`):
from two initial states `x₁, x₂ ∈ fiber xs O₀ b₀` with identical initial reserve `res₀`
(and hence identical initial observation `O₀.obs x₁ = b₀ = O₀.obs x₂` and initial receipt history),
observed post-step reserve divergence (`resLB st₁.hist ≠ resLB st₂.hist`) first proves `x₁ ≠ x₂`
with zero probe hypotheses; fiber probe completeness then yields a probe `p ∈ probes` that
witnesses a candidate split proposal and strictly increases `classCount`. -/
theorem empirical_residual_triggers_split_proposal {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (fallback : Act)
    (O₀ : Partition X) (b₀ res₀ : Nat) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ fiber xs O₀ b₀) (hx₂ : x₂ ∈ fiber xs O₀ b₀)
    (hDiffObsRes :
      let st₁ := closedLoopStep P xs acts ifaceDraw probes fallback (initClosedState O₀ x₁ res₀)
      let st₂ := closedLoopStep P xs acts ifaceDraw probes fallback (initClosedState O₀ x₂ res₀)
      resLB st₁.hist ≠ resLB st₂.hist)
    (hProbeBank : ∀ y₁ ∈ fiber xs O₀ b₀, ∀ y₂ ∈ fiber xs O₀ b₀, y₁ ≠ y₂ →
      ∃ p ∈ probes, p.read y₁ ≠ p.read y₂) :
    x₁ ≠ x₂ ∧
    ∃ p ∈ probes,
      CandidateSplitProposal O₀ p x₁ x₂ ∧
      classCount xs O₀ < classCount xs (splitBy O₀ p) := by
  have hNe : x₁ ≠ x₂ := fun hEq => hDiffObsRes (by rw [hEq])
  obtain ⟨hx₁Xs, hx₁Obs⟩ := mem_fiber_iff.mp hx₁
  obtain ⟨hx₂Xs, hx₂Obs⟩ := mem_fiber_iff.mp hx₂
  have hSameObs : O₀.obs x₁ = O₀.obs x₂ := hx₁Obs.trans hx₂Obs.symm
  obtain ⟨p, hpMem, hpSep⟩ := hProbeBank x₁ hx₁ x₂ hx₂ hNe
  have hDiffO : (splitBy O₀ p).obs x₁ ≠ (splitBy O₀ p).obs x₂ := fun hEq =>
    hpSep (pairCode_inj hEq).2
  exact ⟨hNe, p, hpMem, ⟨hSameObs, hpSep⟩,
    classCount_lt_of_refines_split (splitBy_refines xs O₀ p) hx₁Xs hx₂Xs hSameObs hDiffO⟩

/-- When `selectProbe` returns `none` or a probe whose reading agrees on `x₁, x₂ ∈ fiber xs O₀ b₀`,
both one-step runs execute the same action, while post-step reserve divergence still triggers
a split proposal from `probes`. -/
theorem closedLoop_equal_probe_residual_triggers_split {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (fallback : Act)
    (O₀ : Partition X) (b₀ res₀ : Nat) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ fiber xs O₀ b₀) (hx₂ : x₂ ∈ fiber xs O₀ b₀)
    (hProbeAgree : ∀ idx p',
      selectProbe xs acts P.stepDebit ifaceDraw P.floor O₀ probes [⟨b₀, res₀, none⟩] = some (idx, p') →
      p'.read x₁ = p'.read x₂)
    (hDiffObsRes :
      let st₁ := closedLoopStep P xs acts ifaceDraw probes fallback (initClosedState O₀ x₁ res₀)
      let st₂ := closedLoopStep P xs acts ifaceDraw probes fallback (initClosedState O₀ x₂ res₀)
      resLB st₁.hist ≠ resLB st₂.hist)
    (hProbeBank : ∀ y₁ ∈ fiber xs O₀ b₀, ∀ y₂ ∈ fiber xs O₀ b₀, y₁ ≠ y₂ →
      ∃ p ∈ probes, p.read y₁ ≠ p.read y₂) :
    executedAction xs acts P.stepDebit ifaceDraw P.floor probes fallback
        (initClosedState O₀ x₁ res₀) =
      executedAction xs acts P.stepDebit ifaceDraw P.floor probes fallback
        (initClosedState O₀ x₂ res₀) ∧
    x₁ ≠ x₂ ∧
    ∃ p ∈ probes,
      CandidateSplitProposal O₀ p x₁ x₂ ∧
      classCount xs O₀ < classCount xs (splitBy O₀ p) := by
  have hObs₁ : O₀.obs x₁ = b₀ := (mem_fiber_iff.mp hx₁).2
  have hObs₂ : O₀.obs x₂ = b₀ := (mem_fiber_iff.mp hx₂).2
  have hHist : (initClosedState O₀ x₁ res₀).hist = (initClosedState O₀ x₂ res₀).hist := by
    unfold initClosedState
    rw [hObs₁, hObs₂]
  have hAgree := (two_runs_same_post_history_agree xs acts P.stepDebit ifaceDraw P.floor
    probes fallback (initClosedState O₀ x₁ res₀) (initClosedState O₀ x₂ res₀)
    rfl hHist (fun idx p' hSel => by
      unfold initClosedState at hSel
      rw [hObs₁] at hSel
      exact hProbeAgree idx p' hSel)).2
  exact ⟨hAgree, empirical_residual_triggers_split_proposal P xs acts ifaceDraw probes fallback
    O₀ b₀ res₀ hx₁ hx₂ hDiffObsRes hProbeBank⟩

def synthesizeResidualProbe {X Act : Type} (P : Plant X Act) (O : Partition X)
    (a : Act) (probeDraw : Nat) : Probe X :=
  ⟨fun x => pairCode (O.obs (P.next x a)) (P.stepDraw x a), probeDraw⟩

theorem synthesizeResidualProbe_separates {X Act : Type}
    (P : Plant X Act) (xs : List X) (O₀ : Partition X) (a : Act) (probeDraw : Nat)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ xs)
    (hSameObs : O₀.obs x₁ = O₀.obs x₂)
    (hBehavDiv : O₀.obs (P.next x₁ a) ≠ O₀.obs (P.next x₂ a) ∨
      P.stepDraw x₁ a ≠ P.stepDraw x₂ a) :
    let p := synthesizeResidualProbe P O₀ a probeDraw
    CandidateSplitProposal O₀ p x₁ x₂ ∧
    classCount xs O₀ < classCount xs (splitBy O₀ p) := by
  let p := synthesizeResidualProbe P O₀ a probeDraw
  have hSep : p.read x₁ ≠ p.read x₂ := by
    intro hEq
    obtain ⟨hN, hD⟩ := pairCode_inj hEq
    exact hBehavDiv.elim (fun h => h hN) (fun h => h hD)
  have hDiffO : (splitBy O₀ p).obs x₁ ≠ (splitBy O₀ p).obs x₂ :=
    fun hEq => hSep (pairCode_inj hEq).2
  exact ⟨⟨hSameObs, hSep⟩,
    classCount_lt_of_refines_split (splitBy_refines xs O₀ p) hx₁ hx₂ hSameObs hDiffO⟩

theorem selectProbe_some_of_mem_unique {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat)
    (ifaceDraw : Partition X → Nat) (floor : Nat) (O : Partition X)
    (probes : List (Probe X)) (hist : ReceiptHistory) (p : Probe X)
    (hpMem : p ∈ probes)
    (hAdm : RefineAdmissible (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist) p)
    (hFirst : ∀ q, q ∈ probes →
      RefineAdmissible (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist) q →
      q = p) :
    ∃ idx : Nat, selectProbe xs acts stepDebit ifaceDraw floor O probes hist = some (idx, p) := by
  unfold selectProbe
  cases hSel : selectProbeAux (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist) 0 probes with
  | none =>
    exact absurd hAdm
      (selectProbeAux_none (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist) 0 probes
        hSel p hpMem)
  | some ip =>
    obtain ⟨idx, q⟩ := ip
    have hSub := selectProbeAux_some (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist)
      0 probes hSel
    have hEq : q = p := hFirst q hSub.1 hSub.2
    subst hEq
    exact ⟨idx, rfl⟩

theorem universal_tension_split_opens_correction {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (O₀ : Partition X)
    (probes : List (Probe X)) (fallback : Act)
    (x₀ : X) (res₀ : Nat) (p : Probe X)
    (acceptable : X → Act → Prop)
    (hx₀ : x₀ ∈ xs) (hActs : acts ≠ [])
    (hpMem : p ∈ probes)
    (hAdm : RefineAdmissible (compatible xs O₀ (initClosedState O₀ x₀ res₀).hist)
      acts P.stepDebit ifaceDraw P.floor O₀ res₀ p)
    (hFirst : ∀ q, q ∈ probes →
      RefineAdmissible (compatible xs O₀ (initClosedState O₀ x₀ res₀).hist)
        acts P.stepDebit ifaceDraw P.floor O₀ res₀ q → q = p)
    (hIncompat : ∃ y₁ y₂ : X, O₀.obs y₁ = O₀.obs y₂ ∧
      ∀ a : Act, ¬ (acceptable y₁ a ∧ acceptable y₂ a))
    (hPostPolicy : ∃ π : Nat → Act, ∀ s : X, acceptable s (π ((splitBy O₀ p).obs s))) :
    let st₀ := initClosedState O₀ x₀ res₀
    let st₁ := closedLoopStep P xs acts ifaceDraw probes fallback st₀
    st₁.O = splitBy O₀ p ∧
    classCount xs O₀ < classCount xs st₁.O ∧
    P.floor ≤ st₁.res ∧
    OpenedCorrection.OpensAlong
      (closedLoopProcess P xs acts ifaceDraw probes fallback)
      (fun st s => st.O.obs s) acceptable (fun st _ => P.floor ≤ st.res) st₀ st₁ := by
  let st₀ := initClosedState O₀ x₀ res₀
  let st₁ := closedLoopStep P xs acts ifaceDraw probes fallback st₀
  obtain ⟨idx, hSel⟩ := selectProbe_some_of_mem_unique xs acts P.stepDebit ifaceDraw P.floor O₀
    probes st₀.hist p hpMem hAdm hFirst
  have hO1 : st₁.O = splitBy O₀ p := by
    change (closedLoopStep P xs acts ifaceDraw probes fallback st₀).O = splitBy O₀ p
    unfold closedLoopStep
    dsimp only [st₀, initClosedState] at hSel ⊢
    rw [hSel]
  have hClass : classCount xs O₀ < classCount xs st₁.O := by
    rw [hO1]
    exact classCount_splitBy_gt_of_dom xs O₀ p (O₀.obs x₀) hAdm.1
  let O' := splitBy O₀ p
  let dom := compatible xs O₀ st₀.hist
  let a := selectAction xs acts P.stepDebit O' (O'.obs x₀) fallback
  have hx₀Dom : x₀ ∈ dom := mem_fiber_iff.mpr ⟨hx₀, rfl⟩
  have hFiberHeadEq : fiberHeadroom dom acts P.stepDebit O' (O'.obs x₀) =
      fiberHeadroom xs acts P.stepDebit O' (O'.obs x₀) := by
    apply extLe_antisymm
    · rw [fiberHeadroom_eq_foldExtMin, fiberHeadroom_eq_foldExtMin]
      refine foldExtMin_mono_on fun act _ =>
        foldExtMax_le_of_all (fin_zero_le_foldExtMax _ _) fun y hy => ?_
      obtain ⟨hyDom, hyObs⟩ := mem_fiber_iff.mp hy
      exact le_foldExtMax_of_mem (f := fun y => P.stepDebit y act)
        (mem_fiber_iff.mpr ⟨(mem_fiber_iff.mp hyDom).1, hyObs⟩)
    · rw [fiberHeadroom_eq_foldExtMin, fiberHeadroom_eq_foldExtMin]
      refine foldExtMin_mono_on fun act _ =>
        foldExtMax_le_of_all (fin_zero_le_foldExtMax _ _) fun y hy => ?_
      obtain ⟨hyXs, hyObs⟩ := mem_fiber_iff.mp hy
      have hyObs0 : O₀.obs y = O₀.obs x₀ := splitBy_refines xs O₀ p y hyXs x₀ hx₀ hyObs
      exact le_foldExtMax_of_mem (f := fun y => P.stepDebit y act)
        (mem_fiber_iff.mpr ⟨mem_fiber_iff.mpr ⟨hyXs, hyObs0⟩, hyObs⟩)
  have hStepDebitLe : ExtLe (P.stepDebit x₀ a) (fiberHeadroom xs acts P.stepDebit O' (O'.obs x₀)) := by
    have hPick : ExtLe (foldExtMax (fiber xs O' (O'.obs x₀)) (fun y => P.stepDebit y a))
        (fiberHeadroom xs acts P.stepDebit O' (O'.obs x₀)) := by
      rw [fiberHeadroom_eq_foldExtMin]
      exact pickMin_le (fun act => foldExtMax (fiber xs O' (O'.obs x₀)) (fun y => P.stepDebit y act))
        fallback hActs
    exact extLe_trans (le_foldExtMax_of_mem (f := fun y => P.stepDebit y a)
      (mem_fiber_iff.mpr ⟨hx₀, rfl⟩)) hPick
  have hBurdenLe : ExtLe (extAdd (P.stepDebit x₀ a) (.fin (ifaceDraw O')))
      (worstTotalBurden dom acts P.stepDebit ifaceDraw O') := by
    have hTb : ExtLe (extAdd (P.stepDebit x₀ a) (.fin (ifaceDraw O')))
        (totalBurden dom acts P.stepDebit ifaceDraw O' (O'.obs x₀)) := by
      unfold totalBurden
      rw [hFiberHeadEq]
      exact extAdd_mono hStepDebitLe (extLe_refl _)
    exact extLe_trans hTb
      (le_foldExtMax_of_mem (f := fun y => totalBurden dom acts P.stepDebit ifaceDraw O' (O'.obs y))
        hx₀Dom)
  have hTotalExtLe : ExtLe (extAdd (.fin (P.floor + p.probeDraw))
      (extAdd (P.stepDebit x₀ a) (.fin (ifaceDraw O')))) (.fin res₀) :=
    extLe_trans (extAdd_mono (extLe_refl _) hBurdenLe) hAdm.2.2
  have hPre :
      let pOpt := selectProbe xs acts P.stepDebit ifaceDraw P.floor st₀.O probes st₀.hist
      let O_sel := match pOpt with | none => st₀.O | some (_, p) => splitBy st₀.O p
      let b' := match pOpt with
        | none => latestObsClass st₀.hist
        | some (_, p) => pairCode (latestObsClass st₀.hist) (p.read st₀.x)
      let a_sel := selectAction xs acts P.stepDebit O_sel b' fallback
      P.infeasible st₀.x a_sel = false ∧
      P.floor + P.stepDraw st₀.x a_sel + ifaceDraw O_sel + probeDebitOf pOpt ≤ st₀.res := by
    dsimp only
    change let pOpt := selectProbe xs acts P.stepDebit ifaceDraw P.floor O₀ probes st₀.hist
      let O_sel := match pOpt with | none => O₀ | some (_, p) => splitBy O₀ p
      let b' := match pOpt with
        | none => latestObsClass st₀.hist
        | some (_, p) => pairCode (latestObsClass st₀.hist) (p.read x₀)
      let a_sel := selectAction xs acts P.stepDebit O_sel b' fallback
      P.infeasible x₀ a_sel = false ∧
      P.floor + P.stepDraw x₀ a_sel + ifaceDraw O_sel + probeDebitOf pOpt ≤ res₀
    rw [hSel]
    dsimp only [probeDebitOf, latestObsClass]
    have hInf : P.infeasible x₀ a = false := by
      cases hB : P.infeasible x₀ a with
      | false => rfl
      | true =>
        have hSD : P.stepDebit x₀ a = .inf := by
          unfold Plant.stepDebit
          rw [hB, if_pos rfl]
        rw [hSD, extAdd_inf_left] at hTotalExtLe
        exact Bool.noConfusion hTotalExtLe
    have hSD : P.stepDebit x₀ a = .fin (P.stepDraw x₀ a) := by
      unfold Plant.stepDebit
      rw [hInf, if_neg (fun ht => Bool.noConfusion ht)]
    rw [hSD] at hTotalExtLe
    have hNat : P.floor + p.probeDraw + (P.stepDraw x₀ a + ifaceDraw O') ≤ res₀ :=
      (CoreHelpers.natBle_true_iff _ _).mp hTotalExtLe
    have hNat' : P.floor + P.stepDraw x₀ a + ifaceDraw O' + p.probeDraw ≤ res₀ := by
      have hEq : P.floor + p.probeDraw + (P.stepDraw x₀ a + ifaceDraw O') =
          P.floor + P.stepDraw x₀ a + ifaceDraw O' + p.probeDraw := by
        rw [Nat.add_assoc P.floor p.probeDraw _,
            Nat.add_comm p.probeDraw (P.stepDraw x₀ a + ifaceDraw O'),
            ← Nat.add_assoc P.floor (P.stepDraw x₀ a + ifaceDraw O') p.probeDraw,
            ← Nat.add_assoc P.floor (P.stepDraw x₀ a) (ifaceDraw O')]
      exact hEq ▸ hNat
    exact ⟨hInf, hNat'⟩
  have hFloor : P.floor ≤ st₁.res :=
    preSafe_implies_postStep_floor P xs acts ifaceDraw probes fallback st₀ hPre
  have hUncorr : ¬ OpenedCorrection.Correctable
      (fun st s => st.O.obs s) acceptable (fun st _ => P.floor ≤ st.res) st₀ := by
    intro ⟨π, hFits⟩
    obtain ⟨y₁, y₂, hSame, hNo⟩ := hIncompat
    have h1 := (hFits y₁).1
    have h2 : acceptable y₂ (π (O₀.obs y₁)) := by
      have hObs2 := (hFits y₂).1
      change acceptable y₂ (π (O₀.obs y₂)) at hObs2
      rw [← hSame] at hObs2
      exact hObs2
    exact hNo (π (O₀.obs y₁)) ⟨h1, h2⟩
  have hCorr : OpenedCorrection.Correctable
      (fun st s => st.O.obs s) acceptable (fun st _ => P.floor ≤ st.res) st₁ := by
    obtain ⟨π, hπ⟩ := hPostPolicy
    refine ⟨π, fun s => ⟨?_, hFloor⟩⟩
    change acceptable s (π (st₁.O.obs s))
    rw [hO1]
    exact hπ s
  have hTrace : Generative.Trace
      (closedLoopProcess P xs acts ifaceDraw probes fallback) st₀ [()] st₁ :=
    .cons ⟨trivial, rfl⟩ (.nil st₁)
  exact ⟨hO1, hClass, hFloor, ⟨[()], hTrace⟩, hUncorr, hCorr⟩

theorem universal_residual_synthesis_opens_correction {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (O₀ : Partition X)
    (a_synth : Act) (probeDraw : Nat) (fallback : Act)
    (x₀ : X) (res₀ : Nat) {x₁ x₂ : X}
    (acceptable : X → Act → Prop)
    (hx₀ : x₀ ∈ xs) (hActs : acts ≠ [])
    (hx₁ : x₁ ∈ compatible xs O₀ (initClosedState O₀ x₀ res₀).hist)
    (hx₂ : x₂ ∈ compatible xs O₀ (initClosedState O₀ x₀ res₀).hist)
    (hBehavDiv : O₀.obs (P.next x₁ a_synth) ≠ O₀.obs (P.next x₂ a_synth) ∨
      P.stepDraw x₁ a_synth ≠ P.stepDraw x₂ a_synth)
    (hBurdenLt :
      let p := synthesizeResidualProbe P O₀ a_synth probeDraw
      let dom := compatible xs O₀ (initClosedState O₀ x₀ res₀).hist
      ExtLt (worstTotalBurden dom acts P.stepDebit ifaceDraw (splitBy O₀ p))
            (worstTotalBurden dom acts P.stepDebit ifaceDraw O₀))
    (hResLe :
      let p := synthesizeResidualProbe P O₀ a_synth probeDraw
      let dom := compatible xs O₀ (initClosedState O₀ x₀ res₀).hist
      ExtLe (extAdd (.fin (P.floor + probeDraw))
                    (worstTotalBurden dom acts P.stepDebit ifaceDraw (splitBy O₀ p)))
            (.fin res₀))
    (hIncompat : ∃ y₁ y₂ : X, O₀.obs y₁ = O₀.obs y₂ ∧
      ∀ a : Act, ¬ (acceptable y₁ a ∧ acceptable y₂ a))
    (hPostPolicy :
      let p := synthesizeResidualProbe P O₀ a_synth probeDraw
      ∃ π : Nat → Act, ∀ s : X, acceptable s (π ((splitBy O₀ p).obs s))) :
    let p := synthesizeResidualProbe P O₀ a_synth probeDraw
    let st₀ := initClosedState O₀ x₀ res₀
    let st₁ := closedLoopStep P xs acts ifaceDraw [p] fallback st₀
    CandidateSplitProposal O₀ p x₁ x₂ ∧
    classCount xs O₀ < classCount xs (splitBy O₀ p) ∧
    RefineAdmissible (compatible xs O₀ st₀.hist) acts P.stepDebit ifaceDraw P.floor O₀ res₀ p ∧
    st₁.O = splitBy O₀ p ∧
    P.floor ≤ st₁.res ∧
    OpenedCorrection.OpensAlong
      (closedLoopProcess P xs acts ifaceDraw [p] fallback)
      (fun st s => st.O.obs s) acceptable (fun st _ => P.floor ≤ st.res) st₀ st₁ := by
  let p := synthesizeResidualProbe P O₀ a_synth probeDraw
  let st₀ := initClosedState O₀ x₀ res₀
  let dom := compatible xs O₀ st₀.hist
  have hx₁Xs : x₁ ∈ xs := (mem_fiber_iff.mp hx₁).1
  have hx₂Xs : x₂ ∈ xs := (mem_fiber_iff.mp hx₂).1
  have hSameObs : O₀.obs x₁ = O₀.obs x₂ :=
    (mem_fiber_iff.mp hx₁).2.trans (mem_fiber_iff.mp hx₂).2.symm
  have hSepXs := synthesizeResidualProbe_separates P xs O₀ a_synth probeDraw
    hx₁Xs hx₂Xs hSameObs hBehavDiv
  have hSepDom := synthesizeResidualProbe_separates P dom O₀ a_synth probeDraw
    hx₁ hx₂ hSameObs hBehavDiv
  have hAdm : RefineAdmissible dom acts P.stepDebit ifaceDraw P.floor O₀ res₀ p :=
    ⟨hSepDom.2, hBurdenLt, hResLe⟩
  have hOpen := universal_tension_split_opens_correction P xs acts ifaceDraw O₀ [p] fallback
    x₀ res₀ p acceptable hx₀ hActs (.head []) hAdm
    (fun q hq _ => ListTests.mem_singleton_iff.mp hq) hIncompat hPostPolicy
  exact ⟨hSepXs.1, hSepXs.2, hAdm, hOpen.1, hOpen.2.2.1, hOpen.2.2.2⟩


/-! ### Congruence & `HeldForReading` Joins -/

theorem distinct_to_pairwise_ne {α : Type} :
    ∀ {l : List α}, Distinct l → List.Pairwise (fun a b => a ≠ b) l
  | [], _ => .nil
  | _ :: _, ⟨hFresh, hDist⟩ =>
    .cons (fun _ hb hEq => hFresh (hEq ▸ hb)) (distinct_to_pairwise_ne hDist)

/-- Canonical section choosing an element from each nonempty `O`-fiber in `xs`
(returning `x₀` only on empty fibers). -/
def occupiedSection {X : Type} (xs : List X) (O : Partition X) (x₀ : X) (b : Nat) : X :=
  match fiber xs O b with
  | [] => x₀
  | y :: _ => y

/-- `occupiedSection xs O x₀` canonically satisfies the nonempty-fiber section hypothesis
`hBack` of `fibreConsistent_commutes_and_headroom`. -/
theorem occupiedSection_mem {X : Type} (xs : List X) (O : Partition X) (x₀ : X) :
    ∀ b : Nat, fiber xs O b ≠ [] → ∃ y ∈ fiber xs O b, occupiedSection xs O x₀ b = y := by
  intro b hNe
  unfold occupiedSection
  cases hFib : fiber xs O b with
  | nil => exact absurd hFib hNe
  | cons y ys => exact ⟨y, .head ys, rfl⟩

/-- Holds for any section `s : Nat → X` satisfying `hBack`; in particular, `occupiedSection xs O x₀`
satisfies `hBack` canonically via `occupiedSection_mem`. -/
theorem fibreConsistent_commutes_and_headroom {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act) (O : Partition X)
    (s : Nat → X) (hBack : ∀ b : Nat, fiber xs O b ≠ [] → ∃ y ∈ fiber xs O b, s b = y)
    (hFib : ProjectedLaws.FibreConsistent (fun x a => P.next x a) O.obs)
    (hConst : ∀ x, x ∈ xs → ∀ y, y ∈ xs → O.obs x = O.obs y →
      ∀ a, a ∈ acts → P.stepDebit x a = P.stepDebit y a)
    {x : X} (hx : x ∈ xs) :
    (∃ reduced : Nat → Act → Nat,
      (∀ y, y ∈ xs → ∀ a, O.obs (P.next y a) = reduced (O.obs y) a) ∧
      ((∀ y, y ∈ xs) → ProjectedLaws.Commuting (fun x a => P.next x a) reduced O.obs)) ∧
    fiberHeadroom xs acts P.stepDebit O (O.obs x) =
      foldExtMin acts (fun a => P.stepDebit x a) := by
  have hCommOn : ∀ y, y ∈ xs → ∀ a, O.obs (P.next y a) = O.obs (P.next (s (O.obs y)) a) := by
    intro y hy a
    have hyFib : y ∈ fiber xs O (O.obs y) := mem_fiber_iff.mpr ⟨hy, rfl⟩
    have hNe : fiber xs O (O.obs y) ≠ [] := fun hEmpty => by
      rw [hEmpty] at hyFib
      exact ListTests.not_mem_nil hyFib
    obtain ⟨z, hzFib, hEqS⟩ := hBack (O.obs y) hNe
    have hzObs : O.obs (s (O.obs y)) = O.obs y := by
      rw [hEqS]
      exact (mem_fiber_iff.mp hzFib).2
    exact hFib y (s (O.obs y)) hzObs.symm a
  refine ⟨⟨fun b a => O.obs (P.next (s b) a), hCommOn, fun hCover y a => hCommOn y (hCover y) a⟩, ?_⟩
  rw [fiberHeadroom_eq_foldExtMin]
  apply extLe_antisymm
  · refine foldExtMin_mono_on fun a ha =>
      foldExtMax_le_of_all (extLe_fin_zero (P.stepDebit x a)) fun y hy => ?_
    obtain ⟨hyXs, hyEq⟩ := mem_fiber_iff.mp hy
    rw [hConst y hyXs x hx hyEq a ha]
    exact extLe_refl _
  · refine foldExtMin_mono_on fun a _ =>
      le_foldExtMax_of_mem (f := fun y => P.stepDebit y a) (mem_fiber_iff.mpr ⟨hx, rfl⟩)

theorem partition_leastThrough_optimal_and_monotone {X : Type}
    (m : HeldForReading.Model X) (gain loss : X → Nat)
    (O O' : Partition X) (hRef : Refines m.listed O' O) :
    (∀ s : Nat → Bool,
      HeldForReading.shortfall m gain loss (fun c => HeldForReading.leastThrough m gain loss O.obs (O.obs c)) ≤
      HeldForReading.shortfall m gain loss (fun c => s (O.obs c))) ∧
    HeldForReading.shortfall m gain loss (fun c => HeldForReading.leastThrough m gain loss O'.obs (O'.obs c)) ≤
      HeldForReading.shortfall m gain loss (fun c => HeldForReading.leastThrough m gain loss O.obs (O.obs c)) := by
  let zs := dedupNat (m.listed.map O.obs)
  have hOnce : List.Pairwise (fun a b => a ≠ b) zs := distinct_to_pairwise_ne (distinct_dedupNat _)
  have hCov : ∀ c, c ∈ m.listed → O.obs c ∈ zs :=
    fun c hc => mem_dedupNat_iff.mpr (ListTests.mem_map_of hc)
  let zs' := dedupNat (m.listed.map O'.obs)
  have hOnce' : List.Pairwise (fun a b => a ≠ b) zs' := distinct_to_pairwise_ne (distinct_dedupNat _)
  have hCov' : ∀ c, c ∈ m.listed → O'.obs c ∈ zs' :=
    fun c hc => mem_dedupNat_iff.mpr (ListTests.mem_map_of hc)
  let proj : Nat → Nat := fun z =>
    match m.listed.find? (fun y => Nat.beq (O'.obs y) z) with
    | none => 0
    | some y => O.obs y
  have hProj : ∀ c, c ∈ m.listed → proj (O'.obs c) = O.obs c := by
    intro c hc
    dsimp only [proj]
    cases hFind : m.listed.find? (fun y => Nat.beq (O'.obs y) (O'.obs c)) with
    | none =>
      have hF := ListTests.find_none_iff.mp hFind c hc
      exact absurd (CoreHelpers.natBeq_true_iff.mpr rfl) (by rw [hF]; decide)
    | some y =>
      have hyMem := ListTests.mem_of_find_some hFind
      have hyEq := CoreHelpers.natBeq_true_iff.mp
        (ListTests.find_some (p := fun y => Nat.beq (O'.obs y) (O'.obs c)) hFind)
      exact hRef y hyMem c hc hyEq
  have hFiner := HeldForReading.finer_least_le m gain loss O'.obs hOnce' hCov' proj
    (HeldForReading.leastThrough m gain loss O.obs)
  have hCongr : HeldForReading.shortfall m gain loss
        (fun c => HeldForReading.leastThrough m gain loss O.obs (proj (O'.obs c))) =
      HeldForReading.shortfall m gain loss
        (fun c => HeldForReading.leastThrough m gain loss O.obs (O.obs c)) := by
    unfold HeldForReading.shortfall
    refine total_congr_on fun c hc => ?_
    dsimp only
    rw [hProj c hc]
  exact ⟨fun s => HeldForReading.least_through m gain loss O.obs hOnce hCov s, hCongr ▸ hFiner⟩

/-! ## 4. Endogenous Boundary Interior & Optimality -/

theorem boundary_sweet_spot_sandwich {X Act : Type}
    (xs : List X) (hNe : xs ≠ []) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (hIfaceMono : ∀ O₁ O₂, classCount xs O₁ ≤ classCount xs O₂ → ifaceDraw O₁ ≤ ifaceDraw O₂)
    (O_coarse O_star O_fine : Partition X) (floor R_max : Nat)
    (hCoarseFail : ∃ x, x ∈ xs ∧ ExtLt (.fin R_max) (extAdd (.fin floor) (fiberHeadroom xs acts stepDebit O_coarse (O_coarse.obs x))))
    (hFineFail : R_max < floor + ifaceDraw O_fine)
    (hViable : ExtLe (extAdd (.fin floor) (worstTotalBurden xs acts stepDebit ifaceDraw O_star)) (.fin R_max))
    (hRefCoarse : Refines xs O_star O_coarse) :
    (∃ x, x ∈ xs ∧ ExtLt (.fin R_max) (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_coarse (O_coarse.obs x)))) ∧
    (∀ x, x ∈ xs → ExtLt (.fin R_max) (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_fine (O_fine.obs x)))) ∧
    classCount xs O_coarse < classCount xs O_star ∧
    classCount xs O_star < classCount xs O_fine := by
  obtain ⟨xC, hxC, hFailC⟩ := hCoarseFail
  have hCoarseBurden : ∃ x, x ∈ xs ∧ ExtLt (.fin R_max)
      (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_coarse (O_coarse.obs x))) :=
    ⟨xC, hxC, extLt_of_lt_le hFailC
      (extAdd_mono (extLe_refl _) (extLe_add_right _ _))⟩
  have hFineBurden : ∀ x, x ∈ xs → ExtLt (.fin R_max)
      (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_fine (O_fine.obs x))) := by
    intro x _
    have hGe : ExtLe (.fin (floor + ifaceDraw O_fine))
        (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_fine (O_fine.obs x))) := by
      unfold totalBurden
      rw [← extAdd_assoc]
      change ExtLe (extAdd (.fin floor) (.fin (ifaceDraw O_fine))) _
      exact extAdd_mono (extLe_add_left floor _) (extLe_refl _)
    have hLtFine : ExtLt (.fin R_max) (.fin (floor + ifaceDraw O_fine)) :=
      CoreHelpers.natBlt_true_iff.mpr hFineFail
    exact extLt_of_lt_le hLtFine hGe
  have hStarLtFine : classCount xs O_star < classCount xs O_fine := by
    cases xs with
    | nil => exact absurd rfl hNe
    | cons x₀ rest =>
      have hx₀ : x₀ ∈ x₀ :: rest := .head _
      have hMax : ExtLe (totalBurden (x₀ :: rest) acts stepDebit ifaceDraw O_star (O_star.obs x₀))
          (worstTotalBurden (x₀ :: rest) acts stepDebit ifaceDraw O_star) :=
        le_foldExtMax_of_mem
          (f := fun x => totalBurden (x₀ :: rest) acts stepDebit ifaceDraw O_star (O_star.obs x)) hx₀
      have hLeR : ExtLe (extAdd (.fin floor) (totalBurden (x₀ :: rest) acts stepDebit ifaceDraw O_star (O_star.obs x₀)))
          (.fin R_max) :=
        extLe_trans (extAdd_mono (extLe_refl _) hMax) hViable
      have hGeIface : ExtLe (.fin (floor + ifaceDraw O_star))
          (extAdd (.fin floor) (totalBurden (x₀ :: rest) acts stepDebit ifaceDraw O_star (O_star.obs x₀))) := by
        unfold totalBurden
        rw [← extAdd_assoc]
        change ExtLe (extAdd (.fin floor) (.fin (ifaceDraw O_star))) _
        exact extAdd_mono (extLe_add_left floor _) (extLe_refl _)
      have hFloorStar : floor + ifaceDraw O_star ≤ R_max :=
        (CoreHelpers.natBle_true_iff _ _).mp (extLe_trans hGeIface hLeR)
      have hIfaceLt : ifaceDraw O_star < ifaceDraw O_fine :=
        Naturals.le_of_add_le_add_left (k := floor)
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hFloorStar hFineFail))
      cases Nat.lt_or_ge (classCount (x₀ :: rest) O_star) (classCount (x₀ :: rest) O_fine) with
      | inl hlt => exact hlt
      | inr hge => exact absurd (hIfaceMono O_fine O_star hge) (Nat.not_le_of_lt hIfaceLt)
  have hCoarseLtStar : classCount xs O_coarse < classCount xs O_star := by
    cases Nat.lt_or_ge (classCount xs O_coarse) (classCount xs O_star) with
    | inl hlt => exact hlt
    | inr hge =>
      have hRefStar : Refines xs O_coarse O_star := refines_of_classCount_eq hRefCoarse hge
      have hMono := fiberHeadroom_mono_of_refines xs acts stepDebit O_star O_coarse hRefStar xC hxC
      have hStarViable : ExtLe (extAdd (.fin floor) (fiberHeadroom xs acts stepDebit O_star (O_star.obs xC)))
          (.fin R_max) :=
        extLe_trans (extAdd_mono (extLe_refl _)
          (extLe_trans (extLe_add_right _ (ifaceDraw O_star))
            (le_foldExtMax_of_mem
              (f := fun x => totalBurden xs acts stepDebit ifaceDraw O_star (O_star.obs x)) hxC))) hViable
      have hCoarseViable : ExtLe (extAdd (.fin floor) (fiberHeadroom xs acts stepDebit O_coarse (O_coarse.obs xC)))
          (.fin R_max) :=
        extLe_trans (extAdd_mono (extLe_refl _) hMono) hStarViable
      exact absurd hCoarseViable (extLt_not_le hFailC)
  exact ⟨hCoarseBurden, hFineBurden, hCoarseLtStar, hStarLtFine⟩

theorem pickMin_partition_optimal {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (cands : List (Partition X)) (hCands : cands ≠ []) (fallbackO : Partition X) :
    let O_opt := pickMin (worstTotalBurden xs acts stepDebit ifaceDraw) fallbackO cands
    O_opt ∈ cands ∧
    ∀ O, O ∈ cands →
      ExtLe (worstTotalBurden xs acts stepDebit ifaceDraw O_opt)
            (worstTotalBurden xs acts stepDebit ifaceDraw O) :=
  ⟨pickMin_mem _ fallbackO hCands, fun _ hO =>
    extLe_trans (pickMin_le _ fallbackO hCands) (foldExtMin_le_of_mem hO)⟩

/-! ## 5. Compositional Witness Pooling, `OpenComposition`, Rule 9 Bridges, & Shared-Reserve Gates -/

theorem prodOnt_jointFiberGain_nonneg {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat)
    (O₁ O₂ : Partition X) (x : X) (hx : x ∈ xs) :
    ExtLe (fiberHeadroom xs acts stepDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x))
          (fiberHeadroom xs acts stepDebit O₁ (O₁.obs x)) ∧
    (∀ v₁ v₁₂ : Nat,
      fiberHeadroom xs acts stepDebit O₁ (O₁.obs x) = .fin v₁ →
      fiberHeadroom xs acts stepDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x) = .fin v₁₂ →
      ∃ gain : Nat, v₁₂ + gain = v₁) := by
  have hLe := fiberHeadroom_mono_of_refines xs acts stepDebit O₁ (prodOnt O₁ O₂)
    (prodOnt_refines_left xs O₁ O₂) x hx
  refine ⟨hLe, fun v₁ v₁₂ hv₁ hv₁₂ => ?_⟩
  rw [hv₁, hv₁₂] at hLe
  obtain ⟨g, hg⟩ := le_dest ((CoreHelpers.natBle_true_iff v₁₂ v₁).mp hLe)
  exact ⟨g, hg.symm⟩


theorem openComponents_compose_preserves_kernel
    {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext Env : Type}
    (C₁ : OpenComposition.OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (C₂ : OpenComposition.OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext)
    {init₁ : S₁} {init₂ : S₂}
    (K₁ : OpenComposition.InterfaceContract C₁ init₁)
    (K₂ : OpenComposition.InterfaceContract C₂ init₂)
    (obs₁ : (Ext → Nat) → Obs₁) (obs₂ : (Ext → Nat) → Obs₂)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap poolRenewal : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (obs_detects : ∀ x k, x k < warnLevel k → K₁.warnObs (obs₁ x) ∨ K₂.warnObs (obs₂ x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ K₁.maxSilence + K₂.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G k))
    (post_viable : ∀ k, x_crit k ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit k)
    (hPostWithin : ∀ k, (K₁.postBudgetExt k + K₂.postBudgetExt k) + envCap k ≤ poolRenewal k)
    (hPoolSafe : ∀ k, poolRenewal k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k +
      (CoreHelpers.natMax K₁.maxLag K₂.maxLag + 1) *
        ((K₁.preCapExt k + K₂.preCapExt k) + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k +
      CoreHelpers.natMax (K₁.eta init₁) (K₂.eta init₂) *
        ((K₁.preCapExt k + K₂.preCapExt k) + envCap k) ≤ x₀ k) :
    (∀ s₁ s₂ e, K₁.K s₁ → K₂.K s₂ →
      (OpenComposition.OpenComponent.compose C₁ C₂).drawExt (s₁, s₂) e ≤
        K₁.preCapExt e + K₂.preCapExt e) ∧
    Viability.Kernel
      (OpenComposition.closedProcess (OpenComposition.OpenComponent.compose C₁ C₂)
        (OpenComposition.composeContract K₁ K₂) (fun x => (obs₁ x, obs₂ x)) channel G envDraw jointAdm)
      (OpenComposition.closedGuard (OpenComposition.OpenComponent.compose C₁ C₂)
        (OpenComposition.composeContract K₁ K₂) x_crit)
      (x₀, (init₁, init₂)) :=
  ⟨fun s₁ s₂ e h₁ h₂ =>
    ((OpenComposition.composeContract K₁ K₂).cert.within (s₁, s₂) ⟨h₁, h₂⟩).2.1 e,
   OpenComposition.compose_close_interchange C₁ C₂ K₁ K₂ obs₁ obs₂ channel G envDraw envCap
     jointAdm env_within x_crit warnLevel H_safe x₀ obs_detects channel_fires G_rises post_viable
     (fun k => Nat.le_trans (hPostWithin k) (hPoolSafe k)) warn_margin init_margin⟩

/-! ### Board Rule 9 Bridges (`PulseSiteCapDiscovery` & `DynamicSiteCapDiscovery`) -/

def pulseProbe {Handle Site : Type} (eqS : Site → Site → Bool)
    (route : Handle → Site) (q : Site → Nat) (p₀ : Handle) (probeDraw : Nat) : Probe Handle :=
  ⟨fun h => PulseSiteCapDiscovery.pulseDelta eqS route q p₀ h, probeDraw⟩

theorem pulseProbe_separates_iff {Handle Site : Type}
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) (p₀ h : Handle) (probeDraw : Nat) :
    (pulseProbe eqS route q p₀ probeDraw).read h = 1 ↔ route p₀ = route h :=
  PulseSiteCapDiscovery.pulse_delta_eq_one_iff_route_eq eqS eqS_iff route q p₀ h

theorem pulseProbe_admissible_on_coevolution :
    let dom := [PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.Handle4.hA,
                PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.Handle4.hB_new]
    let O₀ : Partition PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.Handle4 := ⟨fun _ => 0, 0⟩
    let p := pulseProbe PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.eqSite3
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.route4
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.baseQ3 .hA 1
    let handleDebit : PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.Handle4 → Bool → ExtNat
      | .hA, false => .fin 0 | .hA, true => .fin 4
      | .hB_old, _ => .fin 4
      | .hB_new, false => .fin 4 | .hB_new, true => .fin 0
      | .hAux, _ => .fin 4
    RefineAdmissible dom [false, true] handleDebit (fun _ => 0) 1 O₀ 2 p ∧
    (PulseSiteCapDiscovery.inferredClass PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.eqSite3
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.route4
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.baseQ3
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.postHandles .hA ≠
     PulseSiteCapDiscovery.inferredClass PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.eqSite3
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.route4
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.baseQ3
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.postHandles .hB_new) := by
  refine ⟨⟨Nat.lt_succ_self 1, rfl, rfl⟩, fun hEq => ?_⟩
  have hR := (PulseSiteCapDiscovery.inferredClass_eq_iff_route_eq
    PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.eqSite3
    PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.eqSite3_iff
    PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.route4
    PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.baseQ3
    PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.postHandles
    (.head _) (.tail _ (.tail _ (.head _)))).mp hEq
  exact PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.Site3.noConfusion hR

def jointLoadProbeAsProbe {Handle Site Pool : Type} (eqS : Site → Site → Bool)
    (bank : DynamicSiteCapDiscovery.MultiResourceBank Site Pool)
    (r : Handle → Site) (probeDraw : Nat) : Probe (List Handle) :=
  ⟨fun cand => if DynamicSiteCapDiscovery.jointLoadProbe eqS bank r cand then 1 else 0, probeDraw⟩

theorem dynamicProbe_admissible_and_discovers_shared_cap :
    let candOk : List DynamicSiteCapDiscovery.DynHandle := [.hA, .hAux]
    let candOver : List DynamicSiteCapDiscovery.DynHandle := [.hA, .hB_new, .hAux]
    let dom := [candOk, candOver]
    let O₀ : Partition (List DynamicSiteCapDiscovery.DynHandle) := ⟨fun _ => 0, 0⟩
    let p := jointLoadProbeAsProbe DynamicSiteCapDiscovery.eqDynSite
      DynamicSiteCapDiscovery.bankShared DynamicSiteCapDiscovery.routeStatic3 1
    let batchDebit (c : List DynamicSiteCapDiscovery.DynHandle) (useOk : Bool) : ExtNat :=
      if useOk then
        if Nat.ble c.length 2 then .fin 0 else .inf
      else
        if Nat.ble c.length 2 then .fin 4 else .fin 0
    RefineAdmissible dom [false, true] batchDebit (fun _ => 0) 1 O₀ 2 p ∧
    DynamicSiteCapDiscovery.MultiResourceAdmits DynamicSiteCapDiscovery.bankShared
      (DynamicSiteCapDiscovery.handleLoadAt DynamicSiteCapDiscovery.eqDynSite
        DynamicSiteCapDiscovery.routeStatic3 candOk) ∧
    ¬ DynamicSiteCapDiscovery.MultiResourceAdmits DynamicSiteCapDiscovery.bankShared
      (DynamicSiteCapDiscovery.handleLoadAt DynamicSiteCapDiscovery.eqDynSite
        DynamicSiteCapDiscovery.routeStatic3 candOver) ∧
    (∀ switchDraw, DynamicSiteCapDiscovery.DrawInInterval
      DynamicSiteCapDiscovery.dynDrawLo DynamicSiteCapDiscovery.dynDrawHi switchDraw false true →
      Viability.Kernel
        (OpenEndedComposition.switchoverClosedProcess DynamicSiteCapDiscovery.dynFamily
          DynamicSiteCapDiscovery.dynAllow switchDraw)
        (OpenEndedComposition.epochClosedGuard DynamicSiteCapDiscovery.dynFamily true)
        (OpenEndedComposition.switchoverReserve switchDraw false true (fun _ => 8), ⟨true, ⟨(), (1 : Nat)⟩⟩)) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · exact (DynamicSiteCapDiscovery.jointLoadProbe_true_iff_multiResourceAdmits
      DynamicSiteCapDiscovery.eqDynSite_iff DynamicSiteCapDiscovery.bankShared
      DynamicSiteCapDiscovery.routeStatic3 [.hA, .hAux]).mp
      (DynamicSiteCapDiscovery.dynamicDiscovery_discharges_minimax_switchover_kernel).2.2.1
  · intro hAdm
    have hT := (DynamicSiteCapDiscovery.jointLoadProbe_true_iff_multiResourceAdmits
      DynamicSiteCapDiscovery.eqDynSite_iff DynamicSiteCapDiscovery.bankShared
      DynamicSiteCapDiscovery.routeStatic3 [.hA, .hB_new, .hAux]).mpr hAdm
    exact Bool.noConfusion (hT.symm.trans
      (DynamicSiteCapDiscovery.dynamicDiscovery_discharges_minimax_switchover_kernel).2.2.2.1)
  · intro switchDraw hIn
    exact (DynamicSiteCapDiscovery.dynamicDiscovery_discharges_minimax_switchover_kernel.2.2.2.2.2
      switchDraw hIn).2.1

/-! ### Renewal-First Shared-Reserve Process (`SharedPoolProcess`) -/

structure SharedPoolParams where
  floor : Nat
  R₀ : Nat
  Y : Nat
  d₁ : Nat
  d₂ : Nat
  c₂ : Nat

def SharedPoolProcess (step : Nat → Nat) : Generative.Process Nat Unit :=
  Viability.disturbed (fun R (_ : Unit) => step R) (fun _ => True)

abbrev postProposalHeadroomGate (R floor Y d₁ d₂ c₂ : Nat) : Bool :=
  HandoffOptionEntry.postProposalGateAccept (R + Y + c₂) floor d₁ d₂

def sharedOrbitUncond (sp : SharedPoolParams) : Nat → Nat
  | 0 => sp.R₀
  | t + 1 => (sharedOrbitUncond sp t + sp.Y + sp.c₂) - (sp.d₁ + sp.d₂)

def sharedOrbitUncond_shift (sp : SharedPoolParams) : ∀ t : Nat,
    sharedOrbitUncond sp (t + 1) =
      sharedOrbitUncond { sp with R₀ := (sp.R₀ + sp.Y + sp.c₂) - (sp.d₁ + sp.d₂) } t
  | 0 => rfl
  | t + 1 => congrArg (fun r => (r + sp.Y + sp.c₂) - (sp.d₁ + sp.d₂))
      (sharedOrbitUncond_shift sp t)

theorem sharedPool_uncond_breaches_aux (floor Y d₁ d₂ c₂ : Nat)
    (hFloor : 0 < floor) (hDrain : Y + c₂ < d₁ + d₂) :
    ∀ (m R : Nat), R < floor + m * ((d₁ + d₂) - (Y + c₂)) →
      ∃ t : Nat, t ≤ m ∧
        sharedOrbitUncond ⟨floor, R, Y, d₁, d₂, c₂⟩ t < floor
  | 0, R, hLt => by
    rw [Nat.zero_mul, Nat.add_zero] at hLt
    exact ⟨0, Nat.le_refl 0, hLt⟩
  | m + 1, R, hLt => by
    cases Nat.lt_or_ge R floor with
    | inl hNow => exact ⟨0, Nat.zero_le _, hNow⟩
    | inr hGe =>
      let R₁ := (R + Y + c₂) - (d₁ + d₂)
      cases Nat.lt_or_ge R₁ floor with
      | inl hNext => exact ⟨1, Nat.succ_le_succ (Nat.zero_le m), hNext⟩
      | inr hNextGe =>
        let Δ := (d₁ + d₂) - (Y + c₂)
        have hPosR₁ : 0 < R₁ := Nat.lt_of_lt_of_le hFloor hNextGe
        have hSumLe : d₁ + d₂ ≤ R + Y + c₂ := by
          cases Nat.lt_or_ge (R + Y + c₂) (d₁ + d₂) with
          | inl hSmall =>
            have hZ : R₁ = 0 := sub_eq_zero_of_le (Nat.le_of_lt hSmall)
            rw [hZ] at hPosR₁
            exact absurd hPosR₁ (Nat.lt_irrefl 0)
          | inr hOk => exact hOk
        have hStepEq : R₁ + Δ = R := by
          have h1 : R₁ + (d₁ + d₂) = R + (Y + c₂) := by
            dsimp only [R₁]
            rw [Nat.add_assoc R Y c₂] at hSumLe ⊢
            exact Naturals.sub_add_cancel hSumLe
          have h2 : (R₁ + Δ) + (Y + c₂) = R + (Y + c₂) := by
            rw [Nat.add_right_comm R₁ Δ (Y + c₂), Nat.add_assoc,
                Naturals.add_sub_of_le (Nat.le_of_lt hDrain)]
            exact h1
          exact add_right_cancel (Y + c₂) h2
        have hLtNext : R₁ < floor + m * Δ := by
          have hRhs : floor + (m + 1) * Δ = (floor + m * Δ) + Δ := by
            rw [Nat.succ_mul, Nat.add_assoc]
          rw [hRhs, ← hStepEq] at hLt
          exact le_of_add_le_add_right Δ (Nat.add_right_comm R₁ Δ 1 ▸ hLt)
        obtain ⟨t, htLe, htBreach⟩ := sharedPool_uncond_breaches_aux floor Y d₁ d₂ c₂ hFloor hDrain m R₁ hLtNext
        refine ⟨t + 1, Nat.succ_le_succ htLe, ?_⟩
        rw [sharedOrbitUncond_shift]
        exact htBreach

theorem sharedPool_uncond_breaches (sp : SharedPoolParams)
    (hFloor : 0 < sp.floor) (hDrain : sp.Y + sp.c₂ < sp.d₁ + sp.d₂) :
    ∃ t : Nat, t ≤ (sp.R₀ - sp.floor) / ((sp.d₁ + sp.d₂) - (sp.Y + sp.c₂)) + 1 ∧
      sharedOrbitUncond sp t < sp.floor := by
  let Δ := (sp.d₁ + sp.d₂) - (sp.Y + sp.c₂)
  have hΔ : 0 < Δ := SupportGated.sub_pos_of_lt hDrain
  let q := (sp.R₀ - sp.floor) / Δ
  have hDecomp := CoreHelpers.div_mod_decomp hΔ (sp.R₀ - sp.floor)
  have hDiffLt : sp.R₀ - sp.floor < (q + 1) * Δ := by
    have h1 : q * Δ + (sp.R₀ - sp.floor) % Δ < q * Δ + Δ := Nat.add_lt_add_left hDecomp.2 (q * Δ)
    rw [← hDecomp.1, ← Nat.succ_mul q Δ] at h1
    exact h1
  have hLt : sp.R₀ < sp.floor + (q + 1) * Δ := by
    cases Nat.lt_or_ge sp.R₀ sp.floor with
    | inl h => exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    | inr hGe =>
      have hAdd := Nat.add_lt_add_left hDiffLt sp.floor
      rwa [Naturals.add_sub_of_le hGe] at hAdd
  exact sharedPool_uncond_breaches_aux sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ hFloor hDrain (q + 1) sp.R₀ hLt

def postProposalPoolStep (floor Y d₁ d₂ c₂ R : Nat) : Nat :=
  if postProposalHeadroomGate R floor Y d₁ d₂ c₂ then
    (R + Y + c₂) - (d₁ + d₂)
  else
    (R + Y) - d₁

def postProposalOrbit (sp : SharedPoolParams) : Nat → Nat
  | 0 => sp.R₀
  | t + 1 => postProposalPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ (postProposalOrbit sp t)

theorem postProposalHeadroomGate_preserves_floor (sp : SharedPoolParams)
    (hInit : sp.floor ≤ sp.R₀) (hSolo : sp.d₁ ≤ sp.Y) :
    (∀ R, postProposalHeadroomGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = true ↔
      sp.floor + sp.d₁ + sp.d₂ ≤ R + sp.Y + sp.c₂) ∧
    Viability.Kernel
      (SharedPoolProcess (postProposalPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
      (fun R => sp.floor ≤ R) sp.R₀ ∧
    (∀ t : Nat, sp.floor ≤ postProposalOrbit sp t) := by
  have hGateIff : ∀ R,
      postProposalHeadroomGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = true ↔
        sp.floor + sp.d₁ + sp.d₂ ≤ R + sp.Y + sp.c₂ :=
    fun R => HandoffOptionEntry.post_proposal_revocable_gate_retains_all (R + sp.Y + sp.c₂) sp.floor sp.d₁ sp.d₂
  have hCert : Viability.Certificate
      (SharedPoolProcess (postProposalPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
      (fun R => sp.floor ≤ R) (fun R => sp.floor ≤ R) := by
    refine Viability.certificate_disturbed_iff.mpr ⟨fun _ h => h, fun R _ _ hR => ?_⟩
    unfold postProposalPoolStep
    cases hG : postProposalHeadroomGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ with
    | true =>
      rw [if_pos rfl]
      have hSum := (hGateIff R).mp hG
      rw [Nat.add_assoc sp.floor sp.d₁ sp.d₂] at hSum
      exact Naturals.le_sub_of_add_le (Nat.add_comm sp.floor (sp.d₁ + sp.d₂) ▸ hSum)
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      have h1 : sp.floor + sp.d₁ ≤ R + sp.Y := Nat.add_le_add hR hSolo
      exact Naturals.le_sub_of_add_le (Nat.add_comm sp.floor sp.d₁ ▸ h1)
  have hKern := hCert.kernel hInit
  have hOrb : ∀ t, sp.floor ≤ postProposalOrbit sp t := by
    intro t
    induction t with
    | zero => exact hInit
    | succ t ih =>
      unfold postProposalOrbit postProposalPoolStep
      cases hG : postProposalHeadroomGate (postProposalOrbit sp t) sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ with
      | true =>
        rw [if_pos rfl]
        have hSum := (hGateIff (postProposalOrbit sp t)).mp hG
        rw [Nat.add_assoc sp.floor sp.d₁ sp.d₂] at hSum
        exact Naturals.le_sub_of_add_le (Nat.add_comm sp.floor (sp.d₁ + sp.d₂) ▸ hSum)
      | false =>
        rw [if_neg (fun ht => Bool.noConfusion ht)]
        exact Naturals.le_sub_of_add_le (Nat.add_comm sp.floor sp.d₁ ▸ Nat.add_le_add ih hSolo)
  exact ⟨hGateIff, hKern, hOrb⟩

theorem openComponents_sharedPool_gate_bridge
    {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext : Type}
    (C₁ : OpenComposition.OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (C₂ : OpenComposition.OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext)
    {init₁ : S₁} {init₂ : S₂}
    (K₁ : OpenComposition.InterfaceContract C₁ init₁)
    (K₂ : OpenComposition.InterfaceContract C₂ init₂)
    (e : Ext) (floor R₀ Y c₂ : Nat)
    (hInit : floor ≤ R₀) (hSolo : K₁.preCapExt e ≤ Y) :
    let sp : SharedPoolParams := ⟨floor, R₀, Y, K₁.preCapExt e, K₂.preCapExt e, c₂⟩
    Viability.Kernel
      (SharedPoolProcess (postProposalPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
      (fun R => floor ≤ R) R₀ ∧
    (∀ R s₁ s₂, K₁.K s₁ → K₂.K s₂ →
      postProposalHeadroomGate R floor Y (K₁.preCapExt e) (K₂.preCapExt e) c₂ = true →
      floor ≤ (R + Y + c₂) - (OpenComposition.OpenComponent.compose C₁ C₂).drawExt (s₁, s₂) e) ∧
    (∀ R s₁, K₁.K s₁ → floor ≤ R → floor ≤ (R + Y) - C₁.drawExt s₁ e) := by
  let sp : SharedPoolParams := ⟨floor, R₀, Y, K₁.preCapExt e, K₂.preCapExt e, c₂⟩
  have hPost := postProposalHeadroomGate_preserves_floor sp hInit hSolo
  refine ⟨hPost.2.1, fun R s₁ s₂ h₁ h₂ hGate => ?_, fun R s₁ h₁ hR => ?_⟩
  · have hSum : floor + (K₁.preCapExt e + K₂.preCapExt e) ≤ R + Y + c₂ := by
      have hG := (hPost.1 R).mp hGate
      dsimp only [sp] at hG
      rw [Nat.add_assoc] at hG
      exact hG
    have hDraw : (OpenComposition.OpenComponent.compose C₁ C₂).drawExt (s₁, s₂) e ≤
        K₁.preCapExt e + K₂.preCapExt e :=
      ((OpenComposition.composeContract K₁ K₂).cert.within (s₁, s₂) ⟨h₁, h₂⟩).2.1 e
    exact Naturals.le_sub_of_add_le
      (Nat.add_comm floor _ ▸ Nat.le_trans (Nat.add_le_add_left hDraw floor) hSum)
  · have hDraw₁ : C₁.drawExt s₁ e ≤ Y := Nat.le_trans ((K₁.cert.within s₁ h₁).2.1 e) hSolo
    exact Naturals.le_sub_of_add_le (Nat.add_comm floor _ ▸ Nat.add_le_add hR hDraw₁)

def strictNonDrainGate (R floor Y d₁ d₂ c₂ : Nat) : Bool :=
  postProposalHeadroomGate R floor Y d₁ d₂ c₂ && Nat.ble d₂ c₂

def strictNonDrainPoolStep (floor Y d₁ d₂ c₂ R : Nat) : Nat :=
  if strictNonDrainGate R floor Y d₁ d₂ c₂ then
    (R + Y + c₂) - (d₁ + d₂)
  else
    (R + Y) - d₁

def strictNonDrainOrbit (sp : SharedPoolParams) : Nat → Nat
  | 0 => sp.R₀
  | t + 1 => strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ (strictNonDrainOrbit sp t)

theorem strictNonDrainGate_rejects_net_drain (sp : SharedPoolParams)
    (hInit : sp.floor ≤ sp.R₀) (hSolo : sp.d₁ ≤ sp.Y) :
    (∀ R, strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = true ↔
      sp.floor + sp.d₁ + sp.d₂ ≤ R + sp.Y + sp.c₂ ∧ sp.d₂ ≤ sp.c₂) ∧
    (sp.c₂ < sp.d₂ → ∀ R, strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = false ∧
      strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ R = (R + sp.Y) - sp.d₁) ∧
    Viability.Kernel
      (SharedPoolProcess (strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
      (fun R => sp.R₀ ≤ R ∧ sp.floor ≤ R) sp.R₀ ∧
    (∀ t : Nat, sp.R₀ ≤ strictNonDrainOrbit sp t ∧ sp.floor ≤ strictNonDrainOrbit sp t) := by
  have hIff : ∀ R, strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = true ↔
      sp.floor + sp.d₁ + sp.d₂ ≤ R + sp.Y + sp.c₂ ∧ sp.d₂ ≤ sp.c₂ := by
    intro R
    unfold strictNonDrainGate
    exact ListTests.and_true_iff.trans
      (and_congr (HandoffOptionEntry.post_proposal_revocable_gate_retains_all _ _ _ _)
        (CoreHelpers.natBle_true_iff _ _))
  have hRej : sp.c₂ < sp.d₂ → ∀ R, strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = false ∧
      strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ R = (R + sp.Y) - sp.d₁ := by
    intro hDrain R
    have hF : strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = false := by
      unfold strictNonDrainGate
      rw [(CoreHelpers.natBle_false_iff sp.d₂ sp.c₂).mpr hDrain]
      cases postProposalHeadroomGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ <;> rfl
    refine ⟨hF, ?_⟩
    unfold strictNonDrainPoolStep
    rw [hF, if_neg (fun ht => Bool.noConfusion ht)]
  have hStepMono : ∀ R, sp.R₀ ≤ R → sp.R₀ ≤ strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ R := by
    intro R hR
    unfold strictNonDrainPoolStep
    cases hG : strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ with
    | true =>
      rw [if_pos rfl]
      have hd2 := ((hIff R).mp hG).2
      have hSum : sp.R₀ + (sp.d₁ + sp.d₂) ≤ R + (sp.Y + sp.c₂) :=
        Nat.add_le_add hR (Nat.add_le_add hSolo hd2)
      rw [← Nat.add_assoc R sp.Y sp.c₂] at hSum
      exact Naturals.le_sub_of_add_le (Nat.add_comm sp.R₀ (sp.d₁ + sp.d₂) ▸ hSum)
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      exact Naturals.le_sub_of_add_le (Nat.add_comm sp.R₀ sp.d₁ ▸ Nat.add_le_add hR hSolo)
  have hCert : Viability.Certificate
      (SharedPoolProcess (strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
      (fun R => sp.R₀ ≤ R ∧ sp.floor ≤ R) (fun R => sp.R₀ ≤ R ∧ sp.floor ≤ R) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun R _ _ ⟨hR, _⟩ =>
        have hNext := hStepMono R hR
        ⟨hNext, Nat.le_trans hInit hNext⟩⟩
  have hOrb : ∀ t, sp.R₀ ≤ strictNonDrainOrbit sp t ∧ sp.floor ≤ strictNonDrainOrbit sp t := by
    intro t
    induction t with
    | zero => exact ⟨Nat.le_refl _, hInit⟩
    | succ t ih =>
      have hNext := hStepMono (strictNonDrainOrbit sp t) ih.1
      exact ⟨hNext, Nat.le_trans hInit hNext⟩
  exact ⟨hIff, hRej, hCert.kernel ⟨Nat.le_refl _, hInit⟩, hOrb⟩


end GenerativeViability.Core
