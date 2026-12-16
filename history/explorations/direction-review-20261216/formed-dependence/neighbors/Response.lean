import Front
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-! A conditional linear response on finitely many states. Its input is
only the original one-step relation. The diagonal is *not* discarded. -/
open Finset Alternatives.Family
namespace Intrinsic.System
noncomputable section
open scoped Classical

variable {S : Type*} [Fintype S] (D : System S)

def count (p : S → Prop) : ℤ := ∑ s, if p s then (1 : ℤ) else 0

def kernel (x y : S) := count (D.Below x y) - count (D.Above x y)

private theorem one {p : S → Prop} {x : S} (h : p x) (uniq : ∀ y, p y → y = x) :
    count p = 1 := by
  unfold count
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · exact if_pos h
  · exact fun y _ ne => if_neg (fun hy => ne (uniq y hy))

private theorem zero {p : S → Prop} (n : ¬∃ x, p x) : count p = 0 :=
  sum_eq_zero fun y _ => if_neg (fun e => n ⟨y,e⟩)

theorem off_diagonal (h : D.Laws) {a b : S} (ne : a ≠ b) :
    D.kernel a b = if D.Neighbor a b then 1 else 0 := by
  unfold kernel
  by_cases top : ∃ y, D.Above a b y
  · obtain ⟨y,p⟩ := top
    obtain ⟨x,q⟩ := h.lower_of_upper ne p
    rw [one q (fun _ r => h.lower_unique ne r q),
      one p (fun _ r => h.square_unique q.1 q.2 ne r.1 r.2 p.1 p.2),
      if_neg (fun e => e.2.2 ⟨y,p⟩), sub_self]
  · rw [zero top, sub_zero]
    by_cases bot : ∃ x, D.Below a b x
    · rw [if_pos (show D.Neighbor a b from ⟨ne,bot,top⟩)]
      obtain ⟨x,q⟩ := bot
      exact one q (fun _ r => h.lower_unique ne r q)
    · rw [zero bot,if_neg (fun e => bot e.2.1)]

/-- An extra response law, not the original growth relation. -/
def evolve (v : S → ℤ) (a : S) := v a + ∑ y, D.kernel a y * v y

def pulse (b : S) : Nat → S → ℤ
  | 0 => fun a => if a = b then 1 else 0
  | n+1 => D.evolve (pulse b n)

variable {D} {a b : S} {n : Nat}

/-- No contribution, including a diagonal one, gets ahead of the first walk. -/
theorem silent (h : D.Laws) (no : ∀ m ≤ n, ¬Walk D a b m) : D.pulse b n a = 0 := by
  induction n generalizing a with
  | zero =>
    simp only [pulse, if_neg (fun (e : a = b) => no 0 le_rfl (e.symm ▸ Walk.stop b))]
  | succ n ih =>
    have old := ih (a := a) (fun m l => no m (Nat.le_succ_of_le l))
    rw [pulse,evolve,old,zero_add]
    apply sum_eq_zero
    intro y _
    by_cases eq : a = y
    · subst y; rw [old,mul_zero]
    rw [D.off_diagonal h eq]
    split
    next edge =>
      rw [ih (a := y) (fun m l p => no (m+1) (Nat.succ_le_succ l) (.next edge p)),mul_zero]
    · exact zero_mul _

theorem first (h : D.Laws) (p : Walk D a b n) (before : ∀ m < n, ¬Walk D a b m) :
    0 < D.pulse b n a := by
  induction n generalizing a with
  | zero =>
    cases p
    simp [pulse]
  | succ n ih =>
    have old := silent h (n := n) (fun m l => before m (Nat.lt_succ_of_le l))
    have pred (y : S) (edge : D.Neighbor a y) (m : Nat) (l : m < n) :
        ¬Walk D y b m := fun q => before (m+1) (Nat.succ_lt_succ l) (.next edge q)
    rw [pulse,evolve,old,zero_add]
    have nn (y : S) (_ : y ∈ (univ : Finset S)) : 0 ≤ D.kernel a y * D.pulse b n y := by
      by_cases eq : a = y
      · subst y; rw [old,mul_zero]
      rw [D.off_diagonal h eq]
      split
      next edge =>
        rw [one_mul]
        by_cases w : Walk D y b n
        · exact (ih w (pred y edge)).le
        · rw [silent h (n := n) (fun m l => l.eq_or_lt.elim (fun e => e.symm ▸ w) (pred y edge m))]
      · rw [zero_mul]
    apply (sum_pos_iff_of_nonneg nn).mpr
    cases p with
    | @next _ y _ _ edge tail =>
      exact ⟨y,mem_univ y,by rw [D.off_diagonal h edge.1,if_pos edge,one_mul]; exact ih tail (pred y edge)⟩

end
end Intrinsic.System

namespace Alternatives.Family
variable {α : Type*} [DecidableEq α] (F : Alternatives.Family α) [Fintype F.State]

/-- A pulse reaches exactly its permission class. The first arrival index
is forced, with no path metric in the definition of pulse. -/
theorem arrival (st : F.Stable) (a b : F.State) :
    (F.Same a b → (∀ n < (b.val \ a.val).card, F.system.pulse b n a = 0) ∧
      0 < F.system.pulse b (b.val \ a.val).card a) ∧
    (¬F.Same a b → ∀ n, F.system.pulse b n a = 0) := by
  constructor
  · intro h
    have before : ∀ n < (b.val \ a.val).card, ¬Walk F.system a b n :=
      fun _ lt p => lt.not_ge (F.bound p)
    exact ⟨fun _ l => Intrinsic.System.silent F.laws (fun _ le => before _ (lt_of_le_of_lt le l)),
      Intrinsic.System.first F.laws (F.geodesic st h) before⟩
  · exact fun ne _ => Intrinsic.System.silent F.laws
      (fun _ _ p => ne ((F.walk_laws st p).1))

end Alternatives.Family
