import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall

/-!
# Native Structural Bridges I — Memory–Sample Information Funnel (`NativeStructuralBridges.MemorySampleFunnel`)

`0`-axiom `Init`-only (`L1-discrete`) native Lean 4 formalization of the finite-memory vs.
sample-horizon bottleneck mechanism distilled from OpenAI `openai/math` Family 140
(*Memory and precision in noiseless Gaussian regression*), realized natively inside the
`Becoming.Kernel` spine without Mathlib or classical axioms.

Formalizes:
1. **Horizon Bound under Bounded Per-Step Information Intake (`nsb_bounded_intake_storage_bound`,
   `nsb_memory_sample_horizon_lower_bound`, `nsb_insufficient_horizon_cannot_reach_target`):**
   Routing directly through `Becoming.Kernel.DissipativeOpen.nat_stretch_balance`, any
   `DiscreteDissipative Nat natOrderedScale` process whose step intake is bounded by
   `stepCap` accumulates at most `n * stepCap` net storage gain across `n` samples.
   Reaching precision/information storage `target` from `storage (x 0)` forces
   `target ≤ storage (x 0) + T * stepCap`; insufficient horizon strictly fails (`¬ (target ≤ storage (x T))`).
2. **Noiseless Observations Still Split Finite-Memory Quotients (`nsb_noiseless_memory_quotient_fiber_split`):**
   Even when single-sample observations `obs : S → O` are exact and noiseless, funneling state
   through a finite persistent quotient `mem : S → Q` merges distinct targets (`FiberSplit mem Target`),
   refuting every `mem`-factored exact classifier via `Modal.fiberSplit_refutes_closed_cert` and
   every `mem`-factored predictor via `FinitePrefixFirewall.prefix_split_not_both_right`.
3. **Pigeonhole & Concrete Streaming Witness (`nsb_finite_memory_pigeonhole`, `nsb_finite_bit_memory_witness`):**
   Routing through `Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded`, any indexing into `M`
   persistent states across `M + 1` targets forces a state collision; instantiated by a concrete
   `0`-axiom 2-state persistent-memory streaming witness (`stepCap = 2`, `target = 10`, `T = 3`).

*Epistemic boundary (`L1-discrete`, Rule 2):* Establishes the discrete `Nat`/`Bool` ordered-monoid
and finite-quotient bottleneck natively with `0` axioms; infinite-dimensional spherical Gaussian
measure/KL integrals (`L2-continuous`) lie outside this `Init`-only module.
-/

namespace NativeStructuralBridges.MemorySampleFunnel

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.FiniteCounting

universe u v w z

/-- Over a stretch `steps S n` of length `n`, pointwise bounded rates `f t ≤ cap` accumulate
to at most `n * cap` (`0` axioms). -/
theorem nsb_total_steps_le_mul (f : Nat → Nat) (cap : Nat)
    (hCap : ∀ t, f t ≤ cap) :
    ∀ (n S : Nat), total (steps S n) f ≤ n * cap
  | 0, _ => Nat.le_of_eq (Nat.zero_mul cap).symm
  | n + 1, S =>
    have hHead : f S ≤ cap := hCap S
    have hTail : total (steps (S + 1) n) f ≤ n * cap :=
      nsb_total_steps_le_mul f cap hCap n (S + 1)
    have hMul : cap + n * cap = (n + 1) * cap :=
      (Nat.add_comm cap (n * cap)).trans (Nat.succ_mul n cap).symm
    Nat.le_trans (Nat.add_le_add hHead hTail) (Nat.le_of_eq hMul)

/-- **Step-Intake Storage Bound (`nsb_bounded_intake_storage_bound`, `0` axioms):**
Along any run of a `Nat` dissipative open component whose per-step intake satisfies
`inRate ≤ stepCap`, final storage plus total drain never exceeds initial storage plus
`n * stepCap` (routing directly through `nat_stretch_balance`). -/
theorem nsb_bounded_intake_storage_bound {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    (x : Nat → X) (u : Nat → U)
    (hRun : ∀ t, D.step (x t) (u t) (x (t + 1)))
    (stepCap : Nat) (hCap : ∀ t, D.inRate (u t) (D.out (x t) (u t)) ≤ stepCap)
    (S n : Nat) :
    D.storage (x (S + n)) + total (steps S n) (fun t => D.outRate (u t) (D.out (x t) (u t))) ≤
      D.storage (x S) + n * stepCap :=
  have hBal := nat_stretch_balance D x u hRun S n
  have hIn :
      total (steps S n) (fun t => D.inRate (u t) (D.out (x t) (u t))) ≤ n * stepCap :=
    nsb_total_steps_le_mul (fun t => D.inRate (u t) (D.out (x t) (u t))) stepCap hCap n S
  Nat.le_trans hBal (Nat.add_le_add (Nat.le_refl (D.storage (x S))) hIn)

/-- **Memory–Sample Horizon Lower Bound (`nsb_memory_sample_horizon_lower_bound`, `0` axioms):**
If storage reaches `target` at step `T` under step intake cap `stepCap`, then
`target ≤ D.storage (x 0) + T * stepCap`. -/
theorem nsb_memory_sample_horizon_lower_bound {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    (x : Nat → X) (u : Nat → U)
    (hRun : ∀ t, D.step (x t) (u t) (x (t + 1)))
    (stepCap T target : Nat)
    (hCap : ∀ t, D.inRate (u t) (D.out (x t) (u t)) ≤ stepCap)
    (hReach : target ≤ D.storage (x T)) :
    target ≤ D.storage (x 0) + T * stepCap :=
  have hBound := nsb_bounded_intake_storage_bound D x u hRun stepCap hCap 0 T
  have hZeroAdd : D.storage (x T) ≤ D.storage (x 0) + T * stepCap :=
    Nat.le_trans (Nat.le_add_right (D.storage (x T)) _)
      (Nat.le_trans (Nat.le_of_eq (congrArg (fun k => D.storage (x k) + _) (Nat.zero_add T).symm))
        hBound)
  Nat.le_trans hReach hZeroAdd

/-- **Insufficient-Horizon Impossibility (`nsb_insufficient_horizon_cannot_reach_target`, `0` axioms):**
When initial information storage plus `T * stepCap` falls strictly below `target`, no run
of length `T` can attain `target`. -/
theorem nsb_insufficient_horizon_cannot_reach_target {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    (x : Nat → X) (u : Nat → U)
    (hRun : ∀ t, D.step (x t) (u t) (x (t + 1)))
    (stepCap T target : Nat)
    (hCap : ∀ t, D.inRate (u t) (D.out (x t) (u t)) ≤ stepCap)
    (hShort : D.storage (x 0) + T * stepCap < target) :
    ¬ (target ≤ D.storage (x T)) :=
  fun hReach =>
    Nat.not_lt_of_ge
      (nsb_memory_sample_horizon_lower_bound D x u hRun stepCap T target hCap hReach) hShort

/-- Bundled structural consequences of finite-memory quotient splitting (`0` axioms). -/
structure NsbMemoryQuotientObstruction
    {S : Type u} {Q : Type v} {W : Type w} {V : Type z}
    (mem : S → Q) (Target : S → Prop) (val : S → V)
    (reads : W → V → Prop) (pred : Q → W) (s₁ s₂ : S) (cert : S → Prop) : Prop where
  split : FiberSplit mem Target
  noExactCert : ¬ ((∀ s, Target s → cert s) ∧ (∀ s, cert s → Target s))
  noBothRight : ¬ (reads (pred (mem s₁)) (val s₁) ∧ reads (pred (mem s₂)) (val s₂))

/-- **Noiseless Memory-Quotient Fiber Split (`nsb_noiseless_memory_quotient_fiber_split`, `0` axioms):**
Even with an exact observation map `obs : S → O`, whenever a persistent-memory summary `mem : S → Q`
identifies two states `s₁, s₂` that split `Target` and `val`, (1) `FiberSplit mem Target`,
(2) no `mem`-closed certificate agrees exactly with `Target`, and (3) no single-valued
`mem`-factored predictor gets both `val s₁` and `val s₂` right. -/
theorem nsb_noiseless_memory_quotient_fiber_split
    {S : Type u} {Q : Type v} {W : Type w} {V : Type z}
    (mem : S → Q) (Target : S → Prop) (val : S → V)
    {reads : W → V → Prop} (hOne : ∀ w a b, reads w a → reads w b → a = b)
    (pred : Q → W)
    {s₁ s₂ : S} (hMemEq : mem s₁ = mem s₂)
    (hYes : Target s₁) (hNo : ¬ Target s₂) (hDiff : val s₁ ≠ val s₂)
    (cert : S → Prop) (hClosed : Closed (fun x y => mem x = mem y) cert) :
    NsbMemoryQuotientObstruction mem Target val reads pred s₁ s₂ cert :=
  ⟨⟨s₁, s₂, hMemEq, hYes, hNo⟩,
   fiberSplit_refutes_closed_cert ⟨s₁, s₂, hMemEq, hYes, hNo⟩ cert hClosed,
   Becoming.FinitePrefixFirewall.prefix_split_not_both_right hOne pred hMemEq hDiff⟩

/-- **Finite Persistent-Memory Collision (`nsb_finite_memory_pigeonhole`, `0` axioms):**
Any map from `M + 1` targets indexed `0..M` into fewer than `M` persistent-memory slots forces
distinct indices `i < j ≤ M` to collapse onto the exact same memory slot (`nat_pigeonhole_bounded`). -/
theorem nsb_finite_memory_pigeonhole (M : Nat) (memSlot : Nat → Nat)
    (hBound : ∀ i, i ≤ M → memSlot i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ memSlot i = memSlot j :=
  nat_pigeonhole_bounded M memSlot hBound

/-- Concrete `0`-axiom streaming system with 1-bit (`Bool`) memory bottleneck and bounded intake `stepCap = 2`. -/
def bitStreamComponent : DiscreteDissipative Nat natOrderedScale Nat Unit Unit where
  step := fun x _ x' => x' = x + 2
  out := fun _ _ => ()
  storage := fun x => x
  inRate := fun _ _ => 2
  outRate := fun _ _ => 0
  dissipative := fun x _ x' h => by
    subst h
    exact Nat.le_refl (x + 2)

private theorem zero_add_mul_lt_ten : 0 + 3 * 2 < 10 :=
  Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 6))))

def boolMemSlot : Fin 3 → Bool
  | ⟨1, _⟩ => false
  | _ => true

/-- **Concrete Finite-Bit Streaming Witness (`nsb_finite_bit_memory_witness`, `0` axioms):**
Starting from `storage = 0` with step intake cap `2`, `T = 3` samples strictly cannot reach target
precision `10`, while squeezing 3 classes `Fin 3` into 1-bit `Bool` persistent memory forces a
collision (`FiberSplit`). -/
theorem nsb_finite_bit_memory_witness :
    let x : Nat → Nat := fun t => 2 * t
    ¬ (10 ≤ bitStreamComponent.storage (x 3)) ∧
    ∃ (mem : Fin 3 → Bool) (Target : Fin 3 → Prop), FiberSplit mem Target :=
  ⟨nsb_insufficient_horizon_cannot_reach_target bitStreamComponent
     (fun t => 2 * t) (fun _ => ())
     (fun t => (Nat.mul_succ 2 t).trans rfl)
     2 3 10 (fun _ => Nat.le_refl 2) zero_add_mul_lt_ten,
   ⟨boolMemSlot,
    fun i => i.val = 0,
    ⟨⟨0, Nat.zero_lt_succ 2⟩, ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩,
     rfl, rfl, fun h => nomatch h⟩⟩⟩

end NativeStructuralBridges.MemorySampleFunnel
