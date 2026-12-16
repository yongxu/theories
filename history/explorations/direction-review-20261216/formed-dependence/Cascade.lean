import Overhead
import Six
import Matching

namespace Contact.Square.Six
open Equiv Three Expense

/-- The actual output from the earlier reading, now fed into further
squares governed by the very same law. -/
def z : Op := swap 3 4
def y : Op := swap 0 4
def other : Op := swap 0 3
def turnMark : Op := swap 0 3
def backMark : Op := swap 5 3

abbrev step := nextPair (G := Op) weight

/-- The stream is specified on two incoming boundaries only. -/
def world (x : Op) (s t : Nat → Op) : Net Op :=
  generate step (leading together (leading c s)) (leading x t)

theorem tile (x : Op) (s t : Nat → Op) (i j : Nat) :
    out (world x s t) i j =
      step ((world x s t).h i j) ((world x s t).v i j) := rfl

/-- Local consequences of the support cost, no case distinction on the
clock or the participating waves in the evolution. -/
theorem horizontal {p q : Op} (ne : p ≠ q) (le : weight q ≤ weight p) :
    step p q = (p, carry p q) := by
  simp [step, nextPair, ne, solve, le]

theorem vertical {p q : Op} (lt : weight p < weight q) :
    step p q = (carry q p, q) := by
  have ne : p ≠ q := fun e => lt.ne (congrArg weight e)
  simp [step, nextPair, ne, solve, Nat.not_le.mpr lt]

theorem heavy {u : Op} (lt : weight u < weight together) :
    step together u = (together, carry together u) :=
  horizontal (fun eq => lt.ne (congrArg weight eq.symm)) lt.le

theorem feed {x : Op} (hx : weight x = 3) (s : Nat → Op) {t : Nat → Op}
    (ht : Common d t) (j : Nat) :
    (world x s t).h 0 j = together ∧
    (world x s t).v 1 j = carry together (leading x t j) := by
  have low (n : Nat) : weight (leading x t n) < weight together := by
    rw [sizes.1]
    cases n with
    | zero => rw [leading, hx]; decide
    | succ n =>
      rw [leading]
      rcases ht n with e|e
      · rw [e]; simp [weight]
      · rw [e, sizes.2.2.2.2]; decide
  have law (n : Nat) (p : (world x s t).h 0 n = together) :
      out (world x s t) 0 n = (together, carry together (leading x t n)) := by
    rw [tile, p]
    exact heavy (low n)
  have h (n : Nat) : (world x s t).h 0 n = together := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Prod.fst (law n ih)
  exact ⟨h j, congrArg Prod.snd (law j (h j))⟩

theorem write_at {x : Op} (hx : weight x = 3) (s : Nat → Op) {t : Nat → Op}
    (ht : Common d t) :
    out (world x s t) 1 0 = (carry (carry together x) c, carry together x) := by
  rw [tile, (feed hx s ht 0).2, leading]
  change step c _ = _
  exact vertical (by rw [weight_invariant, hx, sizes.2.1]; decide)

theorem forward_clear : Commute z (carry together turn) ∧ Commute z (carry together turn⁻¹) := by
  simp only [commute_iff_eq]
  constructor <;> apply Equiv.ext <;> intro i <;> fin_cases i <;> rfl

theorem yz : step turnMark y = (turnMark,z) ∧ step backMark y = (backMark,y) ∧
    step z y = (z,other) ∧ step z other = (z,y) := by
  have compute (p q : Op) (ne : p ≠ q) (eq : weight p = 2) (eq' : weight q = 2) :
      step p q = (p, carry p q) := horizontal ne (by omega)
  have wy : weight y = 2 := Perm.card_support_swap (by decide : (0 : M) ≠ 4)
  have wz : weight z = 2 := Perm.card_support_swap (by decide : (3 : M) ≠ 4)
  have wa : weight turnMark = 2 := Perm.card_support_swap (by decide : (0 : M) ≠ 3)
  have wb : weight backMark = 2 := Perm.card_support_swap (by decide : (5 : M) ≠ 3)
  have na : turnMark ≠ y := fun e =>
    (by decide : (3 : M) ≠ 4) (congrArg (fun p : Op => p 0) e)
  have nb : backMark ≠ y := fun e =>
    (by decide : (0 : M) ≠ 4) (congrArg (fun p : Op => p 0) e)
  have ny : z ≠ y := fun e =>
    (by decide : (0 : M) ≠ 4) (congrArg (fun p : Op => p 0) e)
  have nt : z ≠ other := fun e =>
    (by decide : (0 : M) ≠ 3) (congrArg (fun p : Op => p 0) e)
  rw [compute _ _ na wa wy, compute _ _ nb wb wy, compute _ _ ny wz wy, compute _ _ nt wz wa]
  exact ⟨congrArg (Prod.mk turnMark) (swap_apply_apply turnMark 0 4).symm,
    congrArg (Prod.mk backMark) (swap_apply_apply backMark 0 4).symm,
    congrArg (Prod.mk z) (swap_apply_apply z 0 4).symm,
    congrArg (Prod.mk z) (swap_apply_apply z 0 3).symm⟩

/-- Restrict the one solution; there is no reinitialization at the cut. -/
def tailNet (w : Net Op) : Net Op :=
  ⟨fun i j => w.h (i+2) (j+1), fun i j => w.v (i+2) (j+1)⟩

def train (u : Op) (t : Nat → Op) (j : Nat) := if t j = 1 then 1 else u

structure Region (w : Net Op) (s t : Nat → Op) : Prop where
  south : ∀ i, w.h i 0 = s i
  west : ∀ j, w.v 0 j = t j
  law : ∀ i j, out w i j = step (w.h i j) (w.v i j)

theorem downstream {x m u : Op} (hx : weight x = 3) (clear : Commute z (carry together x))
    (hm : carry (carry together x) c = m) (read : step m y = (m,u))
    {s t : Nat → Op} (hs : Common z s) (ht : Common d t) :
    Region (tailNet (world x s t)) s (train u t) := by
  let w := world x s t
  have written : out w 1 0 = (m, carry together x) := by
    rw [← hm]
    exact write_at hx s ht
  have pass (i : Nat) (arr : w.v (i+2) 0 = carry together x) :
      out w (i+2) 0 = (s i, carry together x) := by
    rw [tile, arr]
    change step (s i) _ = _
    rcases hs i with h|h
    · rw [h]; exact next_h_empty _ _
    · rw [h, vertical (by rw [weight_invariant, hx]; decide), (fixed _ _).mpr clear.symm]
  have across (i : Nat) : w.v (i+2) 0 = carry together x := by
    induction i with
    | zero => exact congrArg Prod.snd written
    | succ i ih => exact congrArg Prod.snd (pass i ih)
  have test (j : Nat) (mem : w.h 1 (j+1) = m) :
      out w 1 (j+1) = (m, train u t j) := by
    rw [tile, mem, (feed hx s ht (j+1)).2, leading, train]
    rcases ht j with h|h
    · rw [h, if_pos rfl]
      simp [carry, step, next_v_empty]
    · have non : d ≠ 1 := fun e =>
        (by decide : (5 : M) ≠ 0) (congrArg (fun p : Op => p 0) e)
      rw [h, if_neg non, marks.2.2.2]
      exact read
  have mem (j : Nat) : w.h 1 (j+1) = m := by
    induction j with
    | zero => exact congrArg Prod.fst written
    | succ j ih => exact congrArg Prod.fst (test j ih)
  exact ⟨fun i => congrArg Prod.fst (pass i (across i)),
    fun j => congrArg Prod.snd (test j (mem j)), fun _ _ => rfl⟩

end Contact.Square.Six
