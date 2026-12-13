import SharedYield
import Revocable

/-!
Three readings of the very same family of allocations. The threshold
of a numerical question and the withdrawal may both be chosen after
the message was left. The earlier learned table is always available.
-/
namespace AmountPrice

open Dao.Core.Observation SharedYield
open NamedRecovery (Notice)
open Support (Mask)
open WenBridges.ExactSummaryIffFibers (daoFromWen)

variable {M C : Type} {n : Nat}

private theorem fibers (live : C → Fin n → Prop) (say : Fin n → M) :
    ExactSummary live say ↔ ∀ i j, say i = say j → ∀ c, live c i ↔ live c j :=
  daoFromWen _ _ _ _ _

def report (s whole : Mask) (say : Fin n → M) (i : Fin n) :=
  (NamedRecovery.learn whole (pair s i),say i)

/-- The learned result is present in the handoff but is constant
across the allocations, even if a second message is added. -/
theorem noHelp (s whole : Mask) (live : C → Fin n → Prop) (say : Fin n → M) :
    ExactSummary live (report s whole say) ↔ ExactSummary live say := by
  rw [fibers,fibers]
  constructor
  · intro h i j same
    exact h i j (Prod.ext (blind s whole i j) same)
  · intro h i j same
    exact h i j (congrArg Prod.snd same)

def sign (s : Mask) (c : Notice Bool × Mask) (i : Fin n) :=
  0 < value s i c.1 c.2

def persists (s : Mask) (c : Notice Bool × Mask) (i : Fin 50) :=
  lasts s i c.1 c.2

def price (s : Mask) (c : Notice Bool × Mask × Nat) (i : Fin n) :=
  c.2.2 ≤ value s i c.1 c.2.1

theorem zeroBits (s whole : Mask) (n : Nat) :
    ExactSummary (sign s) (report s whole (fun _ : Fin n => ())) := by
  rw [noHelp,fibers]
  exact fun i j _ c => identical s i j c.1 c.2

theorem persistsIff (s : Mask) (say : Fin 50 → M) :
    ExactSummary (persists s) say ↔ ∀ i j, say i = say j → high i = high j := by
  rw [fibers]
  constructor
  · intro h i j eq
    have a (k : Fin 50) : persists s (id,s) k ↔ high k = true := by
      rw [persists,pay]
      have sub : s ⊆ s := fun _ mem => mem
      cases high k <;> simp [sub]
    exact Bool.eq_iff_iff.mpr ((a i).symm.trans ((h i j eq (id,s)).trans (a j)))
  · intro h i j eq c
    rw [persists,persists,pay,pay,h i j eq]

theorem oneBit (s whole : Mask) (M : Type) [Fintype M] :
    (∃ say : Fin 50 → M, ExactSummary (persists s) (report s whole say)) ↔
      2 ≤ Fintype.card M := by
  have all : Function.Surjective high := by
    intro b
    cases b
    · exact ⟨0,by decide⟩
    · exact ⟨49,by decide⟩
  simp only [noHelp]
  simpa using Revocable.alphabet (M := M) (persists s) high all (persistsIff s)

theorem priceIff (s : Mask) (say : Fin n → M) :
    ExactSummary (price s) say ↔ ∀ i j, say i = say j → id i = id j := by
  rw [fibers]
  constructor
  · intro h i j eq
    have le (k : Nat) := h i j eq (id,s,k)
    simp only [price,withdrawB] at le
    have a := (le (i.val+1)).mp (Nat.le_refl _)
    have b := (le (j.val+1)).mpr (Nat.le_refl _)
    exact Fin.ext (by dsimp; omega)
  · intro h i j eq _
    have same : i = j := h i j eq
    rw [same]

/-- With total n+1 in positive integral units, exactly n messages are
needed for all later threshold, mask and notice questions. -/
theorem arbitrary (s whole : Mask) (n : Nat) (M : Type) [Fintype M] :
    (∃ say : Fin n → M, ExactSummary (price s) (report s whole say)) ↔
      n ≤ Fintype.card M := by
  simp only [noHelp]
  simpa using Revocable.alphabet (M := M) (price s) (id : Fin n → Fin n)
    Function.surjective_id (priceIff s)

#print axioms noHelp
#print axioms zeroBits
#print axioms persistsIff
#print axioms oneBit
#print axioms priceIff
#print axioms arbitrary

end AmountPrice
