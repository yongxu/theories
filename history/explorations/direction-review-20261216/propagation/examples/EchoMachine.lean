import ExactTurns
import Mathlib.Data.Fintype.Pigeonhole

/-! A passive deterministic receiver, with no input
between completed returns. A simultaneous-arrival symbol may be
handled arbitrarily since the separating examples have no ties. -/
namespace Radar.Radiation.Signal.Memory
noncomputable section
open Filter Topology Set Menu Counting

variable {s t u v w y : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

variable {M : ℝ} {b N L T : ℕ}

variable {Z : Type*}

structure Device (Z : Type*) where
  init : Z
  red : Z → Z
  blue : Z → Z
  both : Z → Z
  result : Z → Option Bool

def readThrough (a : Device Z) (k : ℕ → ℕ) : ℕ → Z
  | 0 => a.init
  | n+1 => a.blue (a.red^[k n] (readThrough a k n))

def PeriodicAfter (f : Z → Z) (T L : ℕ) :=
  ∀ i ≥ T, f^[i+2*L] = f^[i]

theorem flat_tail (f : Z → Z) {p q : ℕ} (i : p < q) (h : f^[p] = f^[q]) :
    ∃ T L, 32 ≤ L ∧ PeriodicAfter f T L := by
  let w := q-p
  have k (m : ℕ) : f^[p+m*w] = f^[p] := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,Function.iterate_add,ih,
        ← Function.iterate_add,show p+w=q by unfold w;omega]
      exact h.symm
  refine ⟨p,32*w,by unfold w;omega,fun n j => ?_⟩
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le j
  rw [show p+b+2*(32*w) = p+64*w+b by omega,Function.iterate_add,k,
    ← Function.iterate_add]

theorem periodic [Finite Z] (f : Z → Z) : ∃ T L, 32 ≤ L ∧ PeriodicAfter f T L := by
  obtain ⟨p,q,h,k⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n])
  rcases lt_or_gt_of_ne h with i|i
  · exact flat_tail f i k
  exact flat_tail f i k.symm

theorem blind (a : Device Z) (p : PeriodicAfter a.red T L) (k : ℕ → ℕ)
    (g : ∀ j < N, T ≤ k j) :
    readThrough a k N = readThrough a (fun j => k j+2*L) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [readThrough,readThrough,p _ (g N (Nat.lt_succ_self _)),
      ih (fun j i => g j (Nat.lt_succ_of_lt i))]

end
end Radar.Radiation.Signal.Memory
