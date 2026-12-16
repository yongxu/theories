import RelayField
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Support

namespace Contact.Square
open Equiv
variable {M : Type*} [Fintype M] [DecidableEq M]

def weight (u : Perm M) : Nat := u.support.card

theorem weight_invariant : Invariant (weight (M := M)) :=
  fun _ _ => Perm.card_support_conj

/-- Distinct permutations cannot induce identical transformations of every
two-mode exchange when a third mode is available. -/
theorem probes_determine (more : ∀ i j : M, ∃ k, k ≠ i ∧ k ≠ j)
    (u v : Perm M) (same : ∀ z, weight z ≤ 2 → carry u z = carry v z) : u = v := by
  let d := v⁻¹ * u
  suffices e : d = 1 from inv_mul_eq_one.mp e |>.symm
  apply Equiv.ext
  intro i
  change d i = i
  by_contra ne
  obtain ⟨k,ki,kd⟩ := more i (d i)
  have low : weight (swap i k) ≤ 2 := (Perm.card_support_swap ki.symm).le
  have e : Commute d (swap i k) := by
    by_contra nc
    exact (distinct_iff u v _).mpr nc (same _ low)
  have eq := congrArg (fun f : Perm M => f i) e.eq
  change d (swap i k i) = swap i k (d i) at eq
  rw [swap_apply_left, swap_apply_of_ne_of_ne ne kd.symm] at eq
  exact ki (d.injective eq)

/-- No externally chosen reporting function. The outward change itself
determines the retained operation, given a sufficiently varied incoming stream. -/
theorem record_iff (more : ∀ i j : M, ∃ k, k ≠ i ∧ k ≠ j)
    {b c x y : Perm M} {k : Nat} {t : Nat → Perm M} {w w' : Net (Perm M)}
    (p : Evolves weight (pair b c k) (leading x t) w)
    (q : Evolves weight (pair b c k) (leading y t) w')
    (px : Band weight b c x t k) (py : Band weight b c y t k)
    (rich : ∀ z, weight z ≤ 2 → ∃ n, t n = z)
    (i : Nat) (hi : k < i) :
    (∀ n, w.v i (n+1) = w'.v i (n+1)) ↔ w.h k 1 = w'.h k 1 := by
  rw [(imprint p weight_invariant px).1, (imprint q weight_invariant py).1]
  constructor
  · intro test
    apply probes_determine more
    intro z low
    obtain ⟨n, hn⟩ := rich (carry b⁻¹ z) (by rw [weight_invariant]; exact low)
    have e := test n
    rw [delivered p weight_invariant px i n hi, delivered q weight_invariant py i n hi,
      hn, ← compose b b⁻¹, mul_inv_cancel] at e
    simpa [carry] using e
  · intro e n
    rw [delivered p weight_invariant px _ _ hi, delivered q weight_invariant py _ _ hi, e]

/-- A finite collection of probes suffices. Afterwards the input is empty. -/
theorem finite_train (M : Type*) [Fintype M] [DecidableEq M] :
    ∃ (t : Nat → Perm M) (N : Nat), (∀ k, weight (t k) ≤ 2) ∧
    (∀ z, weight z ≤ 2 → ∃ n < N, t n = z) ∧ ∀ n ≥ N, t n = 1 := by
  let E := {z : Perm M // weight z ≤ 2}
  let N := Fintype.card E
  let e : E ≃ Fin N := Fintype.equivFin E
  let t : Nat → Perm M := fun n => if h : n < N then (e.symm ⟨n,h⟩).val else 1
  refine ⟨t, N, fun k => ?_, fun z hz => ?_, fun n hn => ?_⟩
  · unfold t
    split
    next h => exact (e.symm ⟨k,h⟩).property
    · simp [weight]
  · let v : E := ⟨z,hz⟩
    refine ⟨(e v).val, (e v).isLt, ?_⟩
    simp [t, (e v).isLt, v]
  · exact dif_neg (Nat.not_lt.mpr hn)

end Contact.Square
