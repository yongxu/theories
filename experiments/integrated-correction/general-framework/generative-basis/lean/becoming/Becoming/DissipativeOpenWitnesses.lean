import Becoming.Kernel.DissipativeOpen

/-!
# DissipativeOpen Feedback Witnesses (`Becoming.DissipativeOpenWitnesses`)

Non-vacuous alternating-load and 3-node ring feedback witnesses extracted from
`Becoming.Kernel.DissipativeOpen` (`M1.1` L0-kernel slimming).
-/

namespace Becoming.Kernel.DissipativeOpen

open Becoming
open Generative
open Becoming.Kernel.Modal

/-- Simple unit-buffer component: input `(inflow, outflow)` updates `x` to `x + inflow - outflow`
when `outflow ≤ x + inflow`, obeying exact paired-additive dissipativity. -/
def natBufferComponent : DiscreteDissipative Nat natOrderedScale Nat (Nat × Nat) Nat where
  step x u x' := x' + u.2 = x + u.1
  out x _ := x
  storage x := x
  inRate u _ := u.1
  outRate u _ := u.2
  dissipative _ _ _ hStep := Nat.le_of_eq hStep

/-- Symmetric transfer coupling: component 1 sends `k` units to component 2 while component 2 sends
`m` units to component 1 (`u₁ = (m, k)`, `u₂ = (k, m)`): when `m ≠ k`, exactly one component
violates the one-sided condition `inRate ≤ outRate`, yet the cyclic pair satisfies exact neutrality
`inRate₁ + inRate₂ ≤ outRate₁ + outRate₂`. -/
def symmetricTransferAllowed : (Nat × Nat) → ((Nat × Nat) × (Nat × Nat)) → Prop :=
  fun _ u => u.1.1 = u.2.2 ∧ u.1.2 = u.2.1

/-- Non-vacuous witness: under `symmetricTransferAllowed`, a single step can strictly raise one
component's storage (so component 1 alone is NOT neutral), yet `cyclic_pair_dissipative_invariant`
certifies eternal `Gfp` invariance of `x₁ + x₂ ≤ R` with an explicit reachable nontrivial step. -/
theorem cyclic_pair_nonvacuous_witness (R : Nat) :
    let P := (coupledPair natBufferComponent natBufferComponent).toProcess symmetricTransferAllowed
    (∃ u, symmetricTransferAllowed (0, 1) u ∧
      natBufferComponent.outRate u.1 (natBufferComponent.out 0 u.1) <
      natBufferComponent.inRate u.1 (natBufferComponent.out 0 u.1)) ∧
    P.step (0, 1) ((1, 0), (0, 1)) (1, 0) ∧
    (∀ x₁ x₂, x₁ + x₂ ≤ R →
      Gfp (guardBoxOp ((coupledPair natBufferComponent natBufferComponent).allowedStepRel symmetricTransferAllowed)
            (fun p => p.1 + p.2 ≤ R)) (x₁, x₂)) :=
  have hNeutral : ∀ x₁ x₂ u₁ u₂, symmetricTransferAllowed (x₁, x₂) (u₁, u₂) →
      natBufferComponent.inRate u₁ (natBufferComponent.out x₁ u₁) +
        natBufferComponent.inRate u₂ (natBufferComponent.out x₂ u₂) ≤
      natBufferComponent.outRate u₁ (natBufferComponent.out x₁ u₁) +
        natBufferComponent.outRate u₂ (natBufferComponent.out x₂ u₂) :=
    fun x₁ x₂ u₁ u₂ hA =>
      (pairNetwork natBufferComponent natBufferComponent).neutral_of_links
        natOrderedScale_interchange not (.swap false true []) (Allowed := symmetricTransferAllowed)
        (fun _ _ h j _ => match j with
          | false => Nat.le_of_eq h.1
          | true => Nat.le_of_eq h.2.symm)
        (x₁, x₂) (u₁, u₂) hA
  ⟨⟨((1, 0), (0, 1)), ⟨rfl, rfl⟩, Nat.zero_lt_one⟩,
   ⟨⟨rfl, rfl⟩, rfl, rfl⟩,
   (cyclic_pair_dissipative_invariant natBufferComponent natBufferComponent
      symmetricTransferAllowed R hNeutral).2.1⟩

/-- Three nodes. -/
inductive RingNode
  | a
  | b
  | c

/-- The value at each of the three nodes. -/
def RingNode.pick {α : Type} (x y z : α) : RingNode → α
  | .a => x
  | .b => y
  | .c => z

/-- The predecessor on the ring `a → b → c → a`. -/
def RingNode.pred : RingNode → RingNode
  | .a => .c
  | .b => .a
  | .c => .b

/-- The weights `1, 2, 4` of the ring's nodes. -/
def ringWeight : RingNode → Nat
  | .a => 1
  | .b => 2
  | .c => 4

/-- Three unit buffers on a ring, rescaled by `ringWeight`. -/
def ringNetwork : Network Nat natOrderedScale RingNode (RingNode → Nat) (RingNode → Nat × Nat) :=
  Network.ofFamily [.a, .b, .c] (fun _ => natBufferComponent) (fun j => natWeight (ringWeight j))

/-- Each link delivers at most the value sent, in units 1, 2, 4: a to b, b to c, c to a. -/
def ringAllowed (_ : RingNode → Nat) (u : RingNode → Nat × Nat) : Prop :=
  2 * (u .b).1 ≤ 1 * (u .a).2 ∧ 4 * (u .c).1 ≤ 2 * (u .b).2 ∧ 1 * (u .a).1 ≤ 4 * (u .c).2

/-- A three-node ring of unit buffers with weights `1, 2, 4` under `ringAllowed`, as the pooled
component of `ringNetwork`: from `(0, 0, 1)` one allowed step reaches `(4, 0, 0)` and another
`(3, 0, 0)`; at the first, node `a` has `outRate 0` and `inRate 4`; the weighted pool is `4`, `4` and
`3`; the unweighted sublevel `≤ 1` is not closed; and every state with weighted pool at most `R`
is in the `Gfp` of the per-node guard `1·a ≤ R`, `2·b ≤ R`, `4·c ≤ R`, with neutrality from
`Network.neutral_of_links` at the predecessor permutation. -/
theorem ring_network_witness :
    let D := ringNetwork.pooled natOrderedScale_interchange
    let P := D.toProcess ringAllowed
    let wsum : (RingNode → Nat) → Nat := fun y => 1 * y .a + (2 * y .b + 4 * y .c)
    let s₀ : RingNode → Nat := RingNode.pick 0 0 1
    let uA : RingNode → Nat × Nat := RingNode.pick (4, 0) (0, 0) (0, 1)
    let uB : RingNode → Nat × Nat := RingNode.pick (3, 0) (0, 0) (0, 1)
    P.step s₀ uA (RingNode.pick 4 0 0) ∧
    P.step s₀ uB (RingNode.pick 3 0 0) ∧
    natBufferComponent.outRate (uA .a) (s₀ .a) < natBufferComponent.inRate (uA .a) (s₀ .a) ∧
    (wsum s₀ = 4 ∧ wsum (RingNode.pick 4 0 0) = 4 ∧ wsum (RingNode.pick 3 0 0) = 3) ∧
    ¬ Closed (D.allowedStepRel ringAllowed) (fun y => y .a + y .b + y .c ≤ 1) ∧
    (∀ R x, wsum x ≤ R →
      Gfp (guardBoxOp (D.allowedStepRel ringAllowed)
        (fun y => 1 * y .a ≤ R ∧ 2 * y .b ≤ R ∧ 4 * y .c ≤ R)) x) :=
  have stepA : ((ringNetwork.pooled natOrderedScale_interchange).toProcess ringAllowed).step
      (RingNode.pick 0 0 1) (RingNode.pick (4, 0) (0, 0) (0, 1)) (RingNode.pick 4 0 0) :=
    ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, fun j => match j with
      | .a => rfl
      | .b => rfl
      | .c => rfl⟩
  have stepB : ((ringNetwork.pooled natOrderedScale_interchange).toProcess ringAllowed).step
      (RingNode.pick 0 0 1) (RingNode.pick (3, 0) (0, 0) (0, 1)) (RingNode.pick 3 0 0) :=
    ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_succ 3⟩, fun j => match j with
      | .a => rfl
      | .b => rfl
      | .c => rfl⟩
  have hNeu : ∀ x u, ringAllowed x u →
      natOrderedScale.le
        ((ringNetwork.pooled natOrderedScale_interchange).inRate u
          ((ringNetwork.pooled natOrderedScale_interchange).out x u))
        ((ringNetwork.pooled natOrderedScale_interchange).outRate u
          ((ringNetwork.pooled natOrderedScale_interchange).out x u)) :=
    ringNetwork.neutral_of_links natOrderedScale_interchange RingNode.pred
      (List.Perm.trans (List.Perm.swap RingNode.a RingNode.c [RingNode.b])
        (List.Perm.cons RingNode.a (List.Perm.swap RingNode.b RingNode.c [])))
      (Allowed := ringAllowed)
      (fun _ _ hA j _ => match j with
        | .a => hA.2.2
        | .b => hA.1
        | .c => hA.2.1)
  ⟨stepA, stepB, Nat.succ_pos 3, ⟨rfl, rfl, rfl⟩,
   fun hC => Nat.not_succ_le_zero 2
     (Nat.le_of_succ_le_succ (hC (RingNode.pick 0 0 1) (Nat.le_refl 1) (RingNode.pick 4 0 0)
       ⟨RingNode.pick (4, 0) (0, 0) (0, 1), stepA⟩)),
   fun R x hx =>
     (neutral_pair_gfp_viability (ringNetwork.pooled natOrderedScale_interchange) R
       natOrderedScale_rightCancellative hNeu
       (guard := fun y => 1 * y .a ≤ R ∧ 2 * y .b ≤ R ∧ 4 * y .c ≤ R)
       (fun y hy =>
         have h : 1 * y .a + (2 * y .b + 4 * y .c) ≤ R := hy
         ⟨Nat.le_trans (Nat.le_add_right (1 * y .a) _) h,
          Nat.le_trans (Nat.le_trans (Nat.le_add_right (2 * y .b) (4 * y .c))
            (Nat.le_add_left _ (1 * y .a))) h,
          Nat.le_trans (Nat.le_trans (Nat.le_add_left (4 * y .c) (2 * y .b))
            (Nat.le_add_left _ (1 * y .a))) h⟩)
       (x := x) hx).1⟩

end Becoming.Kernel.DissipativeOpen
