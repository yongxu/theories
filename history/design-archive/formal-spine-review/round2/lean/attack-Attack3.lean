import Dao.Core.Persistence

/-!
Round 2, adversary. Scratch check 3.
H: the joint kernel is the invariance kernel of ONE relation, on the quotient (the "may" abstraction),
   with the guard "every state of the fibre satisfies G". Tactics: `induction`, `obtain`, `refine`, `▸`.
I: integer rigidity behind `residualStackUniformFloor` (dossier §3.1, hand-derived there). Tactics: `omega`, `rw`.
Truth checks; not Core style.
-/

namespace Attack3

open Dao.Core.Unfolding Dao.Core.Observation Dao.Core.Persistence Dao.Core.Arithmetic

universe u v w

variable {S : Type u} {A : Type v} {Q : Type w}

def withJumps (P : Process S A) (q : S → Q) : Process S (Option A) where
  step s o t := match o with
    | some a => P.step s a t
    | none => q s = q t

def JointKernel (P : Process S A) (q : S → Q) (G : S → Prop) : S → Prop :=
  ViabilityKernel (withJumps P q) G

theorem jointKernelCert (P : Process S A) (q : S → Q) (G : S → Prop) :
    ViabilityCert P G (JointKernel P q G) ∧
      Closed (fun a b => q a = q b) (JointKernel P q G) :=
  have c := kernelCert (withJumps P q) G
  ⟨⟨c.within, fun s a t h hs => c.closed s (some a) t h hs⟩,
   fun s hs t hEq => c.closed s none t hEq hs⟩

theorem jointKernelLargest {P : Process S A} {q : S → Q} {G K : S → Prop}
    (cert : ViabilityCert P G K) (hCl : Closed (fun a b => q a = q b) K) :
    ∀ s, K s → JointKernel P q G s :=
  fun _ hs =>
    ViabilityCert.kernel (P := withJumps P q) (guard := G) (K := K)
      ⟨cert.within, fun s o t => match o with
        | some a => fun h hk => cert.closed s a t h hk
        | none => fun h hk => hCl s hk t h⟩ hs

/-- The process of observed steps (Codex's `observedProcess`; the labelled form of the library's
`Observation.quotRel`). -/
def absProcess (P : Process S A) (q : S → Q) : Process Q A where
  step k a k' := ∃ s t, q s = k ∧ P.step s a t ∧ q t = k'

/-- H. Joint kernel = pull-back of the invariance kernel of the observed process, guard taken fibrewise. -/
theorem jointKernelIffAbstract (P : Process S A) (q : S → Q) (G : S → Prop) (s : S) :
    JointKernel P q G s ↔
      ViabilityKernel (absProcess P q) (fun k => ∀ u, q u = k → G u) (q s) := by
  have c := jointKernelCert P q G
  constructor
  · intro hJ k' ⟨w, tr⟩ u hu
    have key : ∀ {k k' : Q} {w : List A}, Trace (absProcess P q) k w k' →
        ∀ s, q s = k → JointKernel P q G s → ∀ u, q u = k' → JointKernel P q G u := by
      intro k k' w tr
      induction tr with
      | nil k => intro s hs hJ u hu; exact c.2 s hJ u (hs.trans hu.symm)
      | cons hStep _ ih =>
        intro s hs hJ u hu
        obtain ⟨s0, t0, hs0, hst, ht0⟩ := hStep
        exact ih t0 ht0 (c.1.closed s0 _ t0 hst (c.2 s hJ s0 (hs.trans hs0.symm))) u hu
    exact c.1.within u (key tr s rfl hJ u hu)
  · intro hK
    refine jointKernelLargest (P := P) (q := q) (G := G)
      (K := fun x => ViabilityKernel (absProcess P q) (fun k => ∀ u, q u = k → G u) (q x))
      ⟨?_, ?_⟩ ?_ s hK
    · intro x hx; exact hx (q x) (Reach.refl _ _) x rfl
    · intro x a y hStep hx
      exact (kernelStepIff.mp hx).2 a (q y) ⟨x, y, rfl, hStep, rfl⟩
    · intro x hx y hEq
      exact hEq ▸ hx

/-- I. With `m < k`, a `LipBound k m` function on the integers is constant on neighbours. -/
theorem lipRigid (k m : Nat) (hm : m < k) (f : Int → Int) (h : LipBound k m f) (x : Int) :
    f (x + 1) = f x := by
  have h1 := h (x + 1) x
  have e : (x + 1 - x).natAbs = 1 := by
    have e' : x + 1 - x = 1 := by omega
    rw [e']; rfl
  rw [e, Nat.mul_one] at h1
  have hz : (f (x + 1) - f x).natAbs = 0 := by
    rcases Nat.eq_zero_or_pos (f (x + 1) - f x).natAbs with h0 | hpos
    · exact h0
    · exfalso
      have h2 : k * 1 ≤ k * (f (x + 1) - f x).natAbs := Nat.mul_le_mul_left k hpos
      have h2' : k ≤ k * (f (x + 1) - f x).natAbs := by
        have e2 : k * 1 = k := Nat.mul_one k
        rw [e2] at h2; exact h2
      have h3 : k ≤ m := Nat.le_trans h2' h1
      exact absurd h3 (Nat.not_le.mpr hm)
  have h4 : f (x + 1) - f x = 0 := Int.natAbs_eq_zero.mp hz
  omega

end Attack3

#print axioms Attack3.jointKernelIffAbstract
#print axioms Attack3.lipRigid
