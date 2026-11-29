import ConstructiveSynthesis.PartialObsSynthesis
import Becoming.ControlKernel

/-!
# Pillar 1's winning region as a case of the control kernel (`ConstructiveSynthesis.ControlBridge`)

AI-written (Round A, lane A1b, 29 November 2026).

The knowledge-game safety operator `safetyOp G` of a partial-observation game is the control
step `Becoming.ControlKernel.ctrlOp` of one process: the belief process `beliefProc G`, whose
states are beliefs `Set X`, whose acts are the game's acts, and whose steps go from a belief to
each non-empty belief update. The side condition is `AdmissibleAct G`, the guard is
`beliefGuard G` (every state of the belief meets the game's guard).

* `safetyOp_iff_ctrlOp`: the two operators agree pointwise.
* `winningBelief_eq_ctrlKernel`: `WinningBelief G` is the control kernel of the belief process.
  One inclusion is Pillar 1's coinduction `postfixed_subset_winningBelief` applied to the
  kernel (which is post-fixed by `ctrlKernel_postFixed`); the other is the kernel's coinduction
  `Modal.gfp_greatest` (through `ctrlKernel_coinduction`) applied to `WinningBelief G`, which is
  post-fixed by `winningBelief_unfold`.
* `winningBelief_iff_policy`: the kernel's certificate = policy law `ctrlKernel_iff_policy`,
  carried to beliefs: a belief is winning exactly when some region of beliefs holding it and some
  relational belief policy certify it. No choice is used in the policy.
-/

namespace ConstructiveSynthesis.ControlBridge

open ConstructiveSynthesis.PartialObs
open Becoming.ControlKernel

universe u v w

variable {X : Type u} {Act : Type v} {Obs : Type w}

/-- **The belief process** of a partial-observation game: from belief `B`, act `a` leads to each
non-empty update `beliefNext G B a o`. -/
def beliefProc (G : POGame X Act Obs) : Generative.Process (Set X) Act :=
  ⟨fun B a B' => ∃ o, (beliefNext G B a o).Nonempty ∧ B' = beliefNext G B a o⟩

/-- The guard on beliefs: every state the belief holds meets the game's guard. -/
def beliefGuard (G : POGame X Act Obs) (B : Set X) : Prop :=
  ∀ x ∈ B, G.Guard x

/-- **The safety operator is the control step of the belief process.** -/
theorem safetyOp_iff_ctrlOp (G : POGame X Act Obs) (W : Set (Set X)) (B : Set X) :
    B ∈ safetyOp G W ↔
      ctrlOp (beliefProc G) (AdmissibleAct G) (beliefGuard G) (fun B' => B' ∈ W) B :=
  ⟨fun ⟨hg, a, hadm, hnext⟩ =>
      ⟨hg, a, hadm, fun _ ⟨o, hne, ht⟩ => ht ▸ hnext o hne⟩,
   fun ⟨hg, a, hadm, hnext⟩ =>
      ⟨hg, a, hadm, fun o hne => hnext _ ⟨o, hne, rfl⟩⟩⟩

/-- **Pillar 1's winning region is the control kernel of the belief process.** -/
theorem winningBelief_eq_ctrlKernel (G : POGame X Act Obs) :
    WinningBelief G =
      { B | CtrlKernel (beliefProc G) (AdmissibleAct G) (fun B => ∀ x ∈ B, G.Guard x) B } := by
  apply Set.Subset.antisymm
  · -- `WinningBelief G` is post-fixed for the control step; the kernel's coinduction.
    intro B hB
    refine ctrlKernel_coinduction (P := beliefProc G) (ok := AdmissibleAct G)
      (guard := beliefGuard G) (K := fun B' => B' ∈ WinningBelief G) ?_ B hB
    intro B' hB'
    rw [winningBelief_unfold G] at hB'
    exact (safetyOp_iff_ctrlOp G (WinningBelief G) B').mp hB'
  · -- the kernel is post-fixed for `safetyOp G`; Pillar 1's coinduction.
    apply postfixed_subset_winningBelief
    intro B hB
    exact (safetyOp_iff_ctrlOp G _ B).mpr
      (ctrlKernel_postFixed (P := beliefProc G) (ok := AdmissibleAct G)
        (guard := beliefGuard G) B hB)

/-- Pointwise form of `winningBelief_eq_ctrlKernel`. -/
theorem mem_winningBelief_iff_ctrlKernel (G : POGame X Act Obs) (B : Set X) :
    B ∈ WinningBelief G ↔ CtrlKernel (beliefProc G) (AdmissibleAct G) (beliefGuard G) B := by
  rw [winningBelief_eq_ctrlKernel G]
  rfl

/-- **Certificate = policy, on beliefs.** A belief is winning exactly when some region `K` of
beliefs holds it and some relational belief policy `π` certify it: every belief of the region
meets the guard, the policy permits an admissible act at each of them, and every non-empty
belief update by a permitted act from the region stays in the region. No choice is used. -/
theorem winningBelief_iff_policy (G : POGame X Act Obs) (B : Set X) :
    B ∈ WinningBelief G ↔ ∃ (K : Set X → Prop) (π : Set X → Act → Prop), K B ∧
      (∀ B₁, K B₁ → ∀ x ∈ B₁, G.Guard x) ∧
      (∀ B₁, K B₁ → ∃ a, π B₁ a ∧ AdmissibleAct G B₁ a) ∧
      (∀ B₁ a o, K B₁ → π B₁ a → (beliefNext G B₁ a o).Nonempty →
        K (beliefNext G B₁ a o)) := by
  rw [mem_winningBelief_iff_ctrlKernel, ctrlKernel_iff_policy]
  constructor
  · rintro ⟨K, π, hB, hg, hoffer, hclosed⟩
    exact ⟨K, π, hB, hg, hoffer,
      fun B₁ a o hK hπ hne => hclosed B₁ a _ hK hπ ⟨o, hne, rfl⟩⟩
  · rintro ⟨K, π, hB, hg, hoffer, hclosed⟩
    exact ⟨K, π, hB, hg, hoffer,
      fun B₁ a _ hK hπ ⟨o, hne, ht⟩ => ht ▸ hclosed B₁ a o hK hπ hne⟩

end ConstructiveSynthesis.ControlBridge

#print axioms ConstructiveSynthesis.ControlBridge.safetyOp_iff_ctrlOp
#print axioms ConstructiveSynthesis.ControlBridge.winningBelief_eq_ctrlKernel
#print axioms ConstructiveSynthesis.ControlBridge.mem_winningBelief_iff_ctrlKernel
#print axioms ConstructiveSynthesis.ControlBridge.winningBelief_iff_policy
