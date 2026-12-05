import GenerativeViability.ReserveCoupledReading

/-!
# Refining the Reading Partition (`GenerativeViability.RefinedReadingPartitions`)

27 November 2026 in `GenerativeViability.ReserveCoupledReading`; split out on 30 November 2026
(row NPF), statements and proofs unchanged.
Zero Mathlib imports (`Init` + frozen `Becoming.*` + `GenerativeViability.Core` +
`GenerativeViability.ReserveCoupledReading` only), strictly zero axioms.

Proves L1 laws on refining the partition an agent reads with, paid from the same reserve
(read, not proved, as meta-cognition and feature synthesis):

1. **Refining the partition (§3):**
   - `metacognitive_diagonal_tower_breaches_cone`: chasing complete self-transparency along
     `Diagonal.unfolding_open` breaches every finite material ceiling `R_max`, whereas interior
     sweet-spot self-reflection (`c1_coarse_viable_fine_sandwich`) stays viable by leaving diagonal
     knots open.
   - `self_sealing_metacog_worsens_burden_and_opens_nothing`: a partition refined by the object
     partition (`Refines xs O_obj O_meta`) gives zero headroom gain, strictly worsens total burden
     for positive overhead, and satisfies `¬ OpenedCorrection.OpensAlong`.
   - `flow_tension_metacog_births_concept_and_opens_correction`: dynamical post-step reserve
     divergence inside one coarse concept triggers `splitBy`, witnesses `OpenedCorrection.OpensAlong`
     directly on `closedLoopProcess`, and certifies `Viability.Kernel`.
2. **Feature synthesis without a probe bank (§6):**
   `endogenous_residual_synthesis_splits_without_probe_bank` constructs behavioral `(next-class,
   stepDraw)` probes with zero external probe bank, and
   `interaction_synthesis_escapes_xor_stall_and_opens_correction` synthesizes relational probes
   `synthesizeInteractionProbe` to escape the 1-probe XOR stall and open `OpensAlong`.
3. **`k`-step trajectory synthesis (§11):**
   `multi_step_trajectory_synthesis_resolves_delayed_trap` defines `trajectorySignature` and
   `synthesizeTrajectoryProbe`, proving 1-step residual blindness on `delayedTrapPlant` vs.
   2-step trajectory separation, `OpensAlong`, and lookahead-depth reserve bounds.
-/

namespace GenerativeViability.RefinedReadingPartitions

open GenerativeViability.Core
open GenerativeViability.ReserveCoupledReading

open Becoming
open Becoming.EndogenousHeadroomDP

/-! ## 3. Refining the Reading Partition (read as meta-cognition) -/

theorem metacognitive_diagonal_tower_breaches_cone
    {Idx : Type} (read : Idx → Nat → Bool) (rep : Nat → List Idx)
    (hCov : ∀ n k, k < n →
      ∃ idx, idx ∈ rep n ∧ ∀ x, read idx x = Diagonal.gap (fun b => !b) (Diagonal.unfolding k) x)
    (stepMetaDraw : Nat) (entryDraw : Idx → Nat)
    (hPos : 0 < stepMetaDraw) (hEntry : ∀ n idx, idx ∈ rep n → stepMetaDraw ≤ entryDraw idx)
    (floor R_max L : Nat) (stock : Nat → Nat → Bool) :
    ((∀ n, ¬ Diagonal.Says Eq (Diagonal.unfolding n)
        (Diagonal.gap (fun b => !b) (Diagonal.unfolding n))) ∧
      (∀ n k, ¬ ∀ g, Diagonal.Says Eq (Diagonal.unfolding (n + 1 + k)) g →
        Diagonal.Says Eq (Diagonal.unfolding n) g) ∧
      ¬ ∀ n, ∃ i, i < L ∧ ∀ x, stock i x = Diagonal.gap (fun b => !b) (Diagonal.unfolding n) x) ∧
    (∀ n, n ≤ (rep n).length) ∧
    (∀ n, n * stepMetaDraw ≤ total (rep n) entryDraw) ∧
    (∃ n : Nat, R_max < floor + total (rep n) entryDraw) ∧
    (classCount xs3 c1OCoarse < classCount xs3 c1OStar ∧
      classCount xs3 c1OStar < classCount xs3 c1OFine ∧
      Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
        (worstTotalBurden xs3 acts2 c1Debit c1Iface c1OStar) = .fin 3) := by
  have hDraw : ∀ n,
      n ≤ (rep n).length ∧
      n * stepMetaDraw ≤ (rep n).length * stepMetaDraw ∧
      n * stepMetaDraw ≤ total (rep n) entryDraw := fun n =>
    Becoming.PacedStock.diagonal_covering_draw_ge Diagonal.unfolding_unfolds Diagonal.flip_moves
      (fun _ _ e => e.symm) (fun _ _ _ e₁ e₂ => e₁.trans e₂)
      read (rep n) n stepMetaDraw entryDraw (hEntry n) (hCov n)
  have hExceed : R_max < floor + total (rep (R_max + 1)) entryDraw := by
    have h1 : R_max + 1 ≤ (R_max + 1) * stepMetaDraw :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one (R_max + 1)).symm)
        (Nat.mul_le_mul_left (R_max + 1) hPos)
    have h2 : R_max + 1 ≤ total (rep (R_max + 1)) entryDraw :=
      Nat.le_trans h1 (hDraw (R_max + 1)).2.2
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self R_max)
      (Nat.le_trans h2 (Nat.le_add_left _ floor))
  have hSweet := c1_coarse_viable_fine_sandwich
  exact ⟨Diagonal.unfolding_open L stock,
    fun n => (hDraw n).1,
    fun n => (hDraw n).2.2,
    ⟨R_max + 1, hExceed⟩,
    ⟨hSweet.2.2.1, hSweet.2.2.2.1, hSweet.2.2.2.2⟩⟩

theorem metacognitive_diagonal_tower_witness
    (stepMetaDraw floor R_max L : Nat) (hPos : 0 < stepMetaDraw) (stock : Nat → Nat → Bool) :
    (∀ n, n ≤ (Undecided.upto n).length) ∧
    (∀ n, n * stepMetaDraw ≤ total (Undecided.upto n) (fun _ => stepMetaDraw)) ∧
    (∃ n : Nat, R_max < floor + total (Undecided.upto n) (fun _ => stepMetaDraw)) :=
  let h := metacognitive_diagonal_tower_breaches_cone
    (fun k => Diagonal.gap (fun b => !b) (Diagonal.unfolding k))
    Undecided.upto (fun _ _ hk => ⟨_, Undecided.mem_upto hk, fun _ => rfl⟩)
    stepMetaDraw (fun _ => stepMetaDraw) hPos (fun _ _ _ => Nat.le_refl _)
    floor R_max L stock
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem self_sealing_metacog_worsens_burden_and_opens_nothing {X Act Z B S : Type}
    (xs : List X) (acts : List Act)
    (stepDebit : X → Act → Becoming.EndogenousHeadroomDP.ExtNat)
    (ifaceDraw : Partition X → Nat) (metaOverhead : Nat)
    (O_obj O_meta : Partition X) (hRedundant : Refines xs O_obj O_meta)
    {x : X} (hx : x ∈ xs)
    (P : Generative.Process Z B) (reading : Z → S → Nat)
    (acceptable : S → Act → Prop) (executable : Z → Act → Prop)
    {z z' : Z} (forget : Nat → Nat)
    (hCoarser : ∀ s, forget (reading z s) = reading z' s)
    (hNoExecGain : ∀ a, executable z' a → executable z a) :
    fiberHeadroom xs acts stepDebit (prodOnt O_obj O_meta) ((prodOnt O_obj O_meta).obs x) =
      fiberHeadroom xs acts stepDebit O_obj (O_obj.obs x) ∧
    (∀ v₁ : Nat, fiberHeadroom xs acts stepDebit O_obj (O_obj.obs x) = .fin v₁ →
      0 < metaOverhead →
      ExtLt (totalBurden xs acts stepDebit ifaceDraw O_obj (O_obj.obs x))
            (totalBurden xs acts stepDebit (fun _ => ifaceDraw O_obj + metaOverhead)
              (prodOnt O_obj O_meta) ((prodOnt O_obj O_meta).obs x))) ∧
    ¬ OpenedCorrection.OpensAlong P reading acceptable executable z z' := by
  have hRed := redundant_witness_worsens_burden xs acts stepDebit ifaceDraw metaOverhead
    O_obj O_meta hRedundant x hx
  exact ⟨hRed.1, hRed.2.2, OpenedCorrection.coarser_opens_nothing forget hCoarser hNoExecGain⟩

def cogXs : List Bool := [false, true]
def cogActs : List Bool := [false, true]

def cogTensionPlant : Plant Bool Bool where
  next w _ := w
  stepDraw w a := if CoreHelpers.boolEq w a then 0 else 3
  renewal _ _ := 1
  infeasible _ _ := false
  floor := 1

def cogO₀ : Partition Bool := ⟨fun _ => 0, 1⟩
def cogProbe : Probe Bool := ⟨fun w => if w then 1 else 0, 1⟩
def cogOFine : Partition Bool := splitBy cogO₀ cogProbe

def cogIface (O : Partition Bool) : Nat :=
  if Nat.ble (classCount cogXs O) 1 then 0 else 1

def cogReading (st : ClosedState Bool) (s : Bool) : Nat := st.O.obs s
def cogAcceptable (s a : Bool) : Prop := s = a
def cogExecutable (st : ClosedState Bool) (_ : Bool) : Prop := cogTensionPlant.floor ≤ st.res

def cogInv (st : ClosedState Bool) : Prop :=
  (st.O = cogO₀ ∧ 4 ≤ st.res ∧ st.hist = [⟨0, st.res, none⟩]) ∨
  (st.O = cogOFine ∧ 3 ≤ st.res ∧
    ∃ tail, st.hist = ⟨cogOFine.obs st.x, st.res, none⟩ :: tail)

theorem cog_probe_some_at_0 (r : Nat) (hr : 3 ≤ r) :
    selectProbe cogXs cogActs cogTensionPlant.stepDebit cogIface cogTensionPlant.floor
      cogO₀ [cogProbe] [⟨0, r, none⟩] = some (0, cogProbe) := by
  have hBle : Nat.ble 3 r = true := (CoreHelpers.natBle_true_iff 3 r).mpr hr
  change (if true && true && Nat.ble 3 r then some (0, cogProbe) else none) = some (0, cogProbe)
  rw [hBle]
  rfl

theorem cog_probe_none_at_fine (w : Bool) (r : Nat) (tail : ReceiptHistory) :
    selectProbe cogXs cogActs cogTensionPlant.stepDebit cogIface cogTensionPlant.floor
      cogOFine [cogProbe] (⟨cogOFine.obs w, r, none⟩ :: tail) = none := by
  cases w <;> rfl

theorem cogInv_inductive :
    InductiveRenewSafe cogTensionPlant cogXs cogActs cogIface [cogProbe] false cogInv := by
  have hSplit : splitBy cogO₀ cogProbe = cogOFine := rfl
  have hCodeF : pairCode 0 (cogProbe.read false) = cogOFine.obs false := rfl
  have hCodeT : pairCode 0 (cogProbe.read true) = cogOFine.obs true := rfl
  have hActF : selectAction cogXs cogActs cogTensionPlant.stepDebit
      cogOFine (cogOFine.obs false) false = false := rfl
  have hActT : selectAction cogXs cogActs cogTensionPlant.stepDebit
      cogOFine (cogOFine.obs true) false = true := rfl
  have hIfaceFine : cogIface cogOFine = 1 := rfl
  refine ⟨fun st hInv => ?_, fun st hInv => ?_, fun st hInv => ?_⟩
  · rcases hInv with ⟨hO, hRes, hH⟩ | ⟨hO, hRes, tail, hH⟩
    · unfold SafeConfigSet
      rw [hO, hH]
      cases st.x
      · exact ⟨.head _, rfl, rfl, (CoreHelpers.natBle_true_iff 4 st.res).mpr hRes⟩
      · exact ⟨.tail _ (.head _), rfl, rfl, (CoreHelpers.natBle_true_iff 4 st.res).mpr hRes⟩
    · unfold SafeConfigSet
      rw [hO, hH]
      cases st.x
      · exact ⟨.head _, rfl, rfl,
          (CoreHelpers.natBle_true_iff 2 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
      · exact ⟨.tail _ (.head _), rfl, rfl,
          (CoreHelpers.natBle_true_iff 2 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
  · rcases st with ⟨x, res, O, hist, splits⟩
    rcases hInv with ⟨hO, hRes, hH⟩ | ⟨hO, hRes, tail, hH⟩
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := cog_probe_some_at_0 res (Nat.le_trans (by decide : 3 ≤ 4) hRes)
      rw [hSel]
      dsimp only [latestObsClass, probeDebitOf]
      cases x
      · rw [hSplit, hCodeF, hActF, hIfaceFine]
        exact ⟨rfl, Nat.le_trans (by decide : 3 ≤ 4) hRes⟩
      · rw [hSplit, hCodeT, hActT, hIfaceFine]
        exact ⟨rfl, Nat.le_trans (by decide : 3 ≤ 4) hRes⟩
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := cog_probe_none_at_fine x res tail
      rw [hSel]
      dsimp only [latestObsClass, probeDebitOf]
      cases x
      · rw [hActF, hIfaceFine]
        exact ⟨rfl, Nat.le_trans (by decide : 2 ≤ 3) hRes⟩
      · rw [hActT, hIfaceFine]
        exact ⟨rfl, Nat.le_trans (by decide : 2 ≤ 3) hRes⟩
  · rcases st with ⟨x, res, O, hist, splits⟩
    rcases hInv with ⟨hO, hRes, hH⟩ | ⟨hO, hRes, tail, hH⟩
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := cog_probe_some_at_0 res (Nat.le_trans (by decide : 3 ≤ 4) hRes)
      unfold closedLoopStep
      dsimp only
      rw [hSel]
      dsimp only [latestObsClass]
      cases x
      · rw [hSplit, hCodeF, hActF, hIfaceFine]
        refine .inr ⟨rfl, ?_, _, rfl⟩
        change 3 ≤ (res - (1 + 0 + 1)) + 1
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 1
      · rw [hSplit, hCodeT, hActT, hIfaceFine]
        refine .inr ⟨rfl, ?_, _, rfl⟩
        change 3 ≤ (res - (1 + 0 + 1)) + 1
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 1
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := cog_probe_none_at_fine x res tail
      unfold closedLoopStep
      dsimp only
      rw [hSel]
      dsimp only [latestObsClass]
      cases x
      · rw [hActF, hIfaceFine]
        refine .inr ⟨rfl, ?_, _, rfl⟩
        change 3 ≤ (res - (0 + 1)) + 1
        exact Nat.add_le_add_right
          (Naturals.le_sub_of_add_le (Nat.add_comm 2 1 ▸ hRes)) 1
      · rw [hActT, hIfaceFine]
        refine .inr ⟨rfl, ?_, _, rfl⟩
        change 3 ≤ (res - (0 + 1)) + 1
        exact Nat.add_le_add_right
          (Naturals.le_sub_of_add_le (Nat.add_comm 2 1 ▸ hRes)) 1

theorem flow_tension_metacog_births_concept_and_opens_correction :
    let st₀ := initClosedState cogO₀ false 5
    let st₁ := closedLoopStep cogTensionPlant cogXs cogActs cogIface [cogProbe] false st₀
    (∃ p ∈ [cogProbe],
      CandidateSplitProposal cogO₀ p false true ∧
      classCount cogXs cogO₀ < classCount cogXs (splitBy cogO₀ p)) ∧
    OpenedCorrection.OpensAlong
      (closedLoopProcess cogTensionPlant cogXs cogActs cogIface [cogProbe] false)
      cogReading cogAcceptable cogExecutable st₀ st₁ ∧
    (∀ w₀ : Bool,
      Viability.Kernel
        (closedLoopProcess cogTensionPlant cogXs cogActs cogIface [cogProbe] false)
        (fun st => cogTensionPlant.floor ≤ st.res)
        (initClosedState cogO₀ w₀ 5)) := by
  intro st₀ st₁
  have hResidualSplit := empirical_residual_triggers_split_proposal
    cogTensionPlant cogXs cogActs cogIface [cogProbe] false cogO₀ 0 2
    (x₁ := false) (x₂ := true)
    (mem_fiber_iff.mpr ⟨.head _, rfl⟩)
    (mem_fiber_iff.mpr ⟨.tail _ (.head _), rfl⟩)
    (by decide)
    (fun y₁ _ y₂ _ hNe => ⟨cogProbe, .head _, by
      cases y₁ <;> cases y₂
      · exact absurd rfl hNe
      · decide
      · decide
      · exact absurd rfl hNe⟩)
  have hProposal : ∃ p ∈ [cogProbe],
      CandidateSplitProposal cogO₀ p false true ∧
      classCount cogXs cogO₀ < classCount cogXs (splitBy cogO₀ p) :=
    hResidualSplit.2
  have hAdm : RefineAdmissible (compatible cogXs cogO₀ (initClosedState cogO₀ false 5).hist)
      cogActs cogTensionPlant.stepDebit cogIface cogTensionPlant.floor cogO₀ 5 cogProbe :=
    (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mp rfl
  have hOpen := universal_tension_split_opens_correction cogTensionPlant cogXs cogActs cogIface
    cogO₀ [cogProbe] false false 5 cogProbe cogAcceptable (.head _) (by decide) (.head [])
    hAdm (fun q hq _ => ListTests.mem_singleton_iff.mp hq)
    ⟨false, true, rfl, fun a ⟨h1, h2⟩ => by
      dsimp only [cogAcceptable] at h1 h2
      exact Bool.noConfusion (h1.trans h2.symm)⟩
    ⟨fun o => Nat.beq o 2, fun s => by cases s <;> rfl⟩
  refine ⟨hProposal, hOpen.2.2.2, fun w₀ => ?_⟩
  have hInit : cogInv (initClosedState cogO₀ w₀ 5) := by
    cases w₀ <;> exact .inl ⟨rfl, by decide, rfl⟩
  exact (headroom_gated_refinement_bound_and_kernel cogTensionPlant cogXs cogActs cogIface
    [cogProbe] cogO₀ w₀ 5 false cogInv cogInv_inductive hInit).2.2

/-! ## 6. Frontier 3 — Constructive Feature Synthesis Beyond Pre-Wired Probe Banks -/

def synthesizeInteractionProbe {X : Type} (p₁ p₂ : Probe X) : Probe X :=
  ⟨fun x => pairCode (p₁.read x) (p₂.read x), p₁.probeDraw + p₂.probeDraw⟩

def cogSynthProbe : Probe Bool := synthesizeResidualProbe cogTensionPlant cogO₀ false 1

theorem endogenous_residual_synthesis_splits_without_probe_bank {X Act : Type}
    (P : Plant X Act) (xs : List X) (O₀ : Partition X) (a : Act) (probeDraw : Nat)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ xs)
    (hSameObs : O₀.obs x₁ = O₀.obs x₂)
    (hBehavDiv : O₀.obs (P.next x₁ a) ≠ O₀.obs (P.next x₂ a) ∨
      P.stepDraw x₁ a ≠ P.stepDraw x₂ a) :
    CandidateSplitProposal O₀ (synthesizeResidualProbe P O₀ a probeDraw) x₁ x₂ ∧
    classCount xs O₀ < classCount xs (splitBy O₀ (synthesizeResidualProbe P O₀ a probeDraw)) ∧
    RefineAdmissible cogXs cogActs cogTensionPlant.stepDebit cogIface
      cogTensionPlant.floor cogO₀ 5 cogSynthProbe ∧
    OpenedCorrection.OpensAlong
      (closedLoopProcess cogTensionPlant cogXs cogActs cogIface [cogSynthProbe] false)
      cogReading cogAcceptable cogExecutable
      (initClosedState cogO₀ false 5)
      (closedLoopStep cogTensionPlant cogXs cogActs cogIface [cogSynthProbe] false
        (initClosedState cogO₀ false 5)) := by
  have hSep := synthesizeResidualProbe_separates P xs O₀ a probeDraw hx₁ hx₂ hSameObs hBehavDiv
  have hUniv := universal_residual_synthesis_opens_correction cogTensionPlant cogXs cogActs cogIface
    cogO₀ false 1 false false 5 (x₁ := false) (x₂ := true) cogAcceptable
    (.head _) (by decide)
    (mem_fiber_iff.mpr ⟨.head _, rfl⟩) (mem_fiber_iff.mpr ⟨.tail _ (.head _), rfl⟩)
    (.inr (by decide)) (by decide) (by decide)
    ⟨false, true, rfl, fun a ⟨h1, h2⟩ => by
      dsimp only [cogAcceptable] at h1 h2
      exact Bool.noConfusion (h1.trans h2.symm)⟩
    ⟨fun o => !(Nat.beq o 0), fun s => by cases s <;> rfl⟩
  exact ⟨hSep.1, hSep.2, hUniv.2.2.1, hUniv.2.2.2.2.2⟩

def xorPlant : Plant (Bool × Bool) Bool where
  next w _ := w
  stepDraw w a := if Bool.xor (Bool.xor w.1 w.2) a then 4 else 0
  renewal _ _ := 2
  infeasible _ _ := false
  floor := 1

def pXorJoint : Probe (Bool × Bool) := synthesizeInteractionProbe pXor1 pXor2
def oXorFine : Partition (Bool × Bool) := splitBy oConstXor pXorJoint

def xorReading (st : ClosedState (Bool × Bool)) (s : Bool × Bool) : Nat := st.O.obs s
def xorAcceptable (s : Bool × Bool) (a : Bool) : Prop := Bool.xor s.1 s.2 = a
def xorExecutable (st : ClosedState (Bool × Bool)) (_ : Bool) : Prop := xorPlant.floor ≤ st.res

theorem interaction_synthesis_escapes_xor_stall_and_opens_correction :
    let st₀ := initClosedState oConstXor (false, false) 5
    let st₁ := closedLoopStep xorPlant xsXor actsXor ifaceZeroXor [pXorJoint] false st₀
    selectProbe xsXor actsXor xorPlant.stepDebit ifaceZeroXor 1 oConstXor
      [pXor1, pXor2] [⟨0, 5, none⟩] = none ∧
    RefineAdmissible xsXor actsXor xorPlant.stepDebit ifaceZeroXor 1 oConstXor 5 pXorJoint ∧
    classCount xsXor oConstXor = 1 ∧
    classCount xsXor oXorFine = 4 ∧
    worstTotalBurden xsXor actsXor xorPlant.stepDebit ifaceZeroXor oXorFine = .fin 0 ∧
    OpenedCorrection.OpensAlong
      (closedLoopProcess xorPlant xsXor actsXor ifaceZeroXor [pXorJoint] false)
      xorReading xorAcceptable xorExecutable st₀ st₁ := by
  intro st₀ st₁
  have hAdm : RefineAdmissible xsXor actsXor xorPlant.stepDebit ifaceZeroXor 1 oConstXor 5 pXorJoint :=
    (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mp rfl
  have hOpen := universal_tension_split_opens_correction xorPlant xsXor actsXor ifaceZeroXor
    oConstXor [pXorJoint] false (false, false) 5 pXorJoint xorAcceptable (.head _) (by decide)
    (.head []) hAdm (fun q hq _ => ListTests.mem_singleton_iff.mp hq)
    ⟨(false, false), (false, true), rfl, fun a ⟨h1, h2⟩ => by
      dsimp only [xorAcceptable] at h1 h2
      exact Bool.noConfusion (h1.trans h2.symm)⟩
    ⟨fun o => Nat.beq o (oXorFine.obs (false, true)) || Nat.beq o (oXorFine.obs (true, false)),
      fun s => by rcases s with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl⟩
  exact ⟨rfl, hAdm, rfl, rfl, rfl, hOpen.2.2.2⟩

/-! ## 11. Wave 3C — Multi-Step `k`-Horizon Trajectory Synthesis (Delayed Traps) -/

def trajectorySignature {X Act : Type} (P : Plant X Act) (O : Partition X) :
    List Act → X → Nat
  | [], x => O.obs x
  | a :: as, x =>
    pairCode (pairCode (O.obs x) (P.stepDraw x a))
             (trajectorySignature P O as (P.next x a))

def synthesizeTrajectoryProbe {X Act : Type} (P : Plant X Act) (O : Partition X)
    (word : List Act) (perStepDraw : Nat) : Probe X :=
  ⟨trajectorySignature P O word, word.length * perStepDraw⟩

def delayedTrapPlant : Plant (Fin 3) Bool where
  next x a :=
    match x.val with
    | 0 => f3_0
    | 1 =>
      match a with
      | false => f3_2
      | true => f3_1
    | _ => f3_2
  stepDraw x a :=
    match x.val with
    | 0 =>
      match a with
      | false => 0
      | true => 1
    | 1 =>
      match a with
      | false => 0
      | true => 0
    | _ =>
      match a with
      | false => 1
      | true => 0
  renewal _ _ := 2
  infeasible _ _ := false
  floor := 1

def delayedO₀ : Partition (Fin 3) := ⟨fun _ => 0, 1⟩
def delayedIfaceZero : Partition (Fin 3) → Nat := fun _ => 0
def pDelayed1 : Probe (Fin 3) := synthesizeResidualProbe delayedTrapPlant delayedO₀ false 1
def pDelayed2 : Probe (Fin 3) := synthesizeTrajectoryProbe delayedTrapPlant delayedO₀ [false, false] 1
def oDelayedFine : Partition (Fin 3) := splitBy delayedO₀ pDelayed2

def delayedReading (st : ClosedState (Fin 3)) (s : Fin 3) : Nat := st.O.obs s
def delayedAcceptable (s : Fin 3) (a : Bool) : Prop :=
  (match s.val with | 0 => false | _ => true) = a
def delayedExecutable (st : ClosedState (Fin 3)) (_ : Bool) : Prop :=
  delayedTrapPlant.floor ≤ st.res

theorem multi_step_trajectory_synthesis_resolves_delayed_trap {X Act : Type}
    (P : Plant X Act) (xs : List X) (O₀ : Partition X)
    (word : List Act) (perStepDraw : Nat)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ xs)
    (hSameObs : O₀.obs x₁ = O₀.obs x₂)
    (hTrajDiv : trajectorySignature P O₀ word x₁ ≠ trajectorySignature P O₀ word x₂) :
    CandidateSplitProposal O₀ (synthesizeTrajectoryProbe P O₀ word perStepDraw) x₁ x₂ ∧
    classCount xs O₀ < classCount xs (splitBy O₀ (synthesizeTrajectoryProbe P O₀ word perStepDraw)) ∧
    (pDelayed1.read f3_0 = pDelayed1.read f3_1 ∧
     pDelayed2.read f3_0 ≠ pDelayed2.read f3_1 ∧
     RefineAdmissible xs3 acts2 delayedTrapPlant.stepDebit delayedIfaceZero 1 delayedO₀ 4 pDelayed2 ∧
     ¬ RefineAdmissible xs3 acts2 delayedTrapPlant.stepDebit delayedIfaceZero 1 delayedO₀ 2 pDelayed2 ∧
     OpenedCorrection.OpensAlong
       (closedLoopProcess delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false)
       delayedReading delayedAcceptable delayedExecutable
       (initClosedState delayedO₀ f3_1 4)
       (closedLoopStep delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false
         (initClosedState delayedO₀ f3_1 4))) := by
  let p := synthesizeTrajectoryProbe P O₀ word perStepDraw
  have hDiffO : (splitBy O₀ p).obs x₁ ≠ (splitBy O₀ p).obs x₂ :=
    fun hEq => hTrajDiv (pairCode_inj hEq).2
  have hCount := classCount_lt_of_refines_split (splitBy_refines xs O₀ p) hx₁ hx₂ hSameObs hDiffO
  have hAdm4 : RefineAdmissible xs3 acts2 delayedTrapPlant.stepDebit delayedIfaceZero 1 delayedO₀ 4 pDelayed2 :=
    (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mp (by decide)
  have hNotAdm2 : ¬ RefineAdmissible xs3 acts2 delayedTrapPlant.stepDebit delayedIfaceZero 1 delayedO₀ 2 pDelayed2 := by
    intro hAdm
    have hT := (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mpr hAdm
    exact absurd hT (by decide)
  let st₀ := initClosedState delayedO₀ f3_1 4
  let st₁ := closedLoopStep delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false st₀
  have hUncorr : ¬ OpenedCorrection.Correctable delayedReading delayedAcceptable delayedExecutable st₀ := by
    intro ⟨π, hFits⟩
    have h0 : false = π 0 := (hFits f3_0).1
    have h1 : true = π 0 := (hFits f3_1).1
    exact Bool.noConfusion (h0.trans h1.symm)
  have hSt1Eq : st₁.O = oDelayedFine ∧ st₁.res = 4 := by
    have hObs0 : delayedO₀.obs f3_1 = 0 := rfl
    have hSel : selectProbe xs3 acts2 delayedTrapPlant.stepDebit delayedIfaceZero
        delayedTrapPlant.floor delayedO₀ [pDelayed2] [⟨0, 4, none⟩] = some (0, pDelayed2) := rfl
    show (closedLoopStep delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false
      (initClosedState delayedO₀ f3_1 4)).O = oDelayedFine ∧
      (closedLoopStep delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false
        (initClosedState delayedO₀ f3_1 4)).res = 4
    unfold closedLoopStep initClosedState
    rw [hObs0]
    dsimp only [latestObsClass]
    rw [hSel]
    exact ⟨rfl, by decide⟩
  have hCorr : OpenedCorrection.Correctable delayedReading delayedAcceptable delayedExecutable st₁ := by
    refine ⟨fun o => !(Nat.beq o 0), fun s => ?_⟩
    unfold delayedReading delayedAcceptable delayedExecutable
    rw [hSt1Eq.1, hSt1Eq.2]
    rcases s with ⟨v, hv⟩
    cases v with
    | zero =>
      change (match f3_0.val with | 0 => false | _ => true) = !(Nat.beq (oDelayedFine.obs f3_0) 0) ∧
        delayedTrapPlant.floor ≤ 4
      exact ⟨by decide, by decide⟩
    | succ v1 =>
      cases v1 with
      | zero =>
        change (match f3_1.val with | 0 => false | _ => true) = !(Nat.beq (oDelayedFine.obs f3_1) 0) ∧
          delayedTrapPlant.floor ≤ 4
        exact ⟨by decide, by decide⟩
      | succ v2 =>
        cases v2 with
        | zero =>
          change (match f3_2.val with | 0 => false | _ => true) = !(Nat.beq (oDelayedFine.obs f3_2) 0) ∧
            delayedTrapPlant.floor ≤ 4
          exact ⟨by decide, by decide⟩
        | succ v3 =>
          exact absurd hv (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le v3)))))
  have hTrace : Generative.Trace
      (closedLoopProcess delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false)
      st₀ [()] st₁ :=
    .cons ⟨trivial, rfl⟩ (.nil st₁)
  exact ⟨⟨hSameObs, hTrajDiv⟩, hCount,
    ⟨rfl, by decide, hAdm4, hNotAdm2, ⟨[()], hTrace⟩, hUncorr, hCorr⟩⟩

end GenerativeViability.RefinedReadingPartitions

namespace GenerativeViability
export GenerativeViability.RefinedReadingPartitions (
  metacognitive_diagonal_tower_breaches_cone metacognitive_diagonal_tower_witness
  self_sealing_metacog_worsens_burden_and_opens_nothing cogXs cogActs cogTensionPlant cogO₀
  cogProbe cogOFine cogIface cogReading cogAcceptable cogExecutable cogInv cog_probe_some_at_0
  cog_probe_none_at_fine cogInv_inductive
  flow_tension_metacog_births_concept_and_opens_correction synthesizeInteractionProbe
  cogSynthProbe endogenous_residual_synthesis_splits_without_probe_bank xorPlant pXorJoint
  oXorFine xorReading xorAcceptable xorExecutable
  interaction_synthesis_escapes_xor_stall_and_opens_correction trajectorySignature
  synthesizeTrajectoryProbe delayedTrapPlant delayedO₀ delayedIfaceZero pDelayed1 pDelayed2
  oDelayedFine delayedReading delayedAcceptable delayedExecutable
  multi_step_trajectory_synthesis_resolves_delayed_trap
)
end GenerativeViability
