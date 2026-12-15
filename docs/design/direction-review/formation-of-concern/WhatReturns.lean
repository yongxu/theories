import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! When is the current observation enough for a repeated action?
A repeatable experiment, not an assumption that the observer has the
right to run it. No group of materials or binary observations required. -/
set_option autoImplicit false
namespace Concern.Arrangements.Return
open Function
variable {W X : Type*} {F : W → W} {read : W → X} {s : W}

/-- If a first change appears to settle forever, a return must
expose two reachable occurrences of the same reading with different
successors. The later occurrence precedes the given return. -/
theorem splitBefore {n : ℕ} (returns : F^[n+1] s = s)
    (first : read s ≠ read (F s)) (stays : read (F (F s)) = read (F s)) :
    ∃ i, 0 < i ∧ i < n ∧ read (F^[i+1] s) = read (F s) ∧
      read (F^[i+2] s) ≠ read (F (F s)) := by
  by_contra no
  have steady (i : ℕ) (bound : i ≤ n) : read (F^[i+1] s) = read (F s) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have earlier := ih (by omega)
      by_cases zero : i = 0
      · subst i
        exact stays
      have next : read (F^[i+2] s) = read (F (F s)) := by
        by_contra ne
        exact no ⟨i,by omega,by omega,earlier,ne⟩
      exact next.trans stays
  exact first ((congrArg read returns).symm.trans (steady n le_rfl))

theorem finiteSplit [Finite W] (rev : Injective F)
    (first : read s ≠ read (F s)) (stays : read (F (F s)) = read (F s)) :
    ∃ i, 0 < i ∧ read (F^[i+1] s) = read (F s) ∧
      read (F^[i+2] s) ≠ read (F (F s)) := by
  obtain ⟨n,hn,p⟩ := rev.mem_periodicPts s
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    obtain ⟨i,h,_,eq,ne⟩ := splitBefore (n:=n) p first stays
    exact ⟨i,h,eq,ne⟩

/-- A fixed visible update, even just along this forward orbit,
forbids keeping the changed reading. On a bit it forces a flip back. -/
theorem completeReading [Finite W] (rev : Injective F) (visible : W → Bool)
    (first : visible s = false) (lit : visible (F s) = true)
    (predict : ∀ i : ℕ, visible (F^[i+1] s) = true →
      visible (F^[i+2] s) = visible (F (F s))) :
    visible (F (F s)) = false := by
  by_contra wrong
  have diff : visible s ≠ visible (F s) := by simp [first,lit]
  have stays : visible (F (F s)) = visible (F s) := by simpa [lit] using wrong
  obtain ⟨i,_,eq,ne⟩ := finiteSplit rev diff stays
  exact ne (predict i (eq.trans lit))

/-- Without recurrence even a bijection can keep the new reading
forever along the observed trajectory. -/
theorem escape :
    let shift : ℤ → ℤ := fun i => i + 1
    let read : ℤ → Bool := fun i => decide (0 < i)
    Bijective shift ∧ read 0 = false ∧ ∀ i : ℕ, read (shift^[i+1] 0) = true := by
  let shift : ℤ → ℤ := fun i => i + 1
  have iter (i : ℕ) : shift^[i] 0 = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',ih]; simp [shift]
  refine ⟨⟨fun x y h => add_right_cancel h, fun y => ⟨y - 1,sub_add_cancel y 1⟩⟩,rfl,?_⟩
  intro i
  change decide (0 < shift^[i+1] 0) = true
  rw [iter]
  simp

/-- A two-cycle under one law and a different second step under
the other need at least four states if the first law is injective
and changes every state. No assumption that the fourth is reachable
under these actions alone. -/
theorem fourth {x y z : W} (rev : Injective F) (moves : ∀ t, F t ≠ t)
    (xy : F x = y) (yx : F y = x) (zx : z ≠ x) (zy : z ≠ y) :
    ∃ w, w ≠ x ∧ w ≠ y ∧ w ≠ z :=
  ⟨F z,fun e => zy (rev (e.trans yx.symm)),fun e => zx (rev (e.trans xy.symm)),moves z⟩

end Concern.Arrangements.Return
