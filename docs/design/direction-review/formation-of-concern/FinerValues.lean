import AgainstWaiting
import AThirdChoice

/- Charges remain exactly the posted integers. A value is measured in
   1/m units, so the program subtracts m times the posted charge.
   We do not give the program any new intermediate prices. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Inquiry

variable {S X : Type} [DecidableEq X] {r : Log S X}

def finer (c : S → Nat) (r : Log S X) : Prop :=
  ∃ m : Nat, 0 < m ∧ ∃ u, explains (byPrice fun s => c s * m) u r

theorem finer_iff (c : S → Nat) (v : valid r) (o : once r) :
    finer c r ↔ ¬ obstruction c r := by
  constructor
  · rintro ⟨m,pos,u,fits⟩
    apply (byRank_iff c v o).mp
    exact ⟨u,_,fun _ _ => Nat.mul_le_mul_right_iff pos,fits⟩
  · intro no
    exact ⟨r.length + 1,Nat.succ_pos _,realizes c v o no⟩

/-- A finite grid suffices even though the allowed denominator has no
    fixed upper bound. Combined with refutes, finer values cannot repair
    an ordinal obstruction. -/
theorem fixedGrid (c : S → Nat) (v : valid r) (o : once r) :
    finer c r ↔ testPrices (byPrice (spread r c)) r = true := by
  rw [testPrices_iff,← refusal_iff v o]
  exact ⟨fun h => realizes _ v o ((finer_iff c v o).mp h),
    fun h => ⟨r.length + 1,Nat.succ_pos _,h⟩⟩

/-- For a log with n purchases, retain only the two posted charges 0 and
    1. Give latent values resolution 1/n if n > 0. -/
theorem binaryPrice (v : valid r) (o : once r) :
    ∃ m : Nat, 0 < m ∧ ∃ u, ∀ s l a, (s,l,a) ∈ r →
      ∃ c : Nat, c ≤ 1 ∧ choose u (fun _ => c * m) l = a := by
  obtain ⟨u,fit⟩ := twoLevels v o
  by_cases empty : (purchases r).length = 0
  · refine ⟨1,by decide,u,fun s l a e => ⟨0,by decide,?_⟩⟩
    simpa only [empty,ite_self,Nat.zero_mul] using fit s l a e
  · refine ⟨(purchases r).length,Nat.pos_of_ne_zero empty,u,?_⟩
    intro s l a e
    cases a with
    | none =>
      exact ⟨1,Nat.le_refl _,by simpa using fit s l none e⟩
    | some x =>
      exact ⟨0,Nat.zero_le _,by simpa using fit s l (some x) e⟩

namespace Three
open Day Good

/-- Opposite to positionMatters with exactly the same actual prices,
    now using 1/2 units for value. -/
theorem half (p : Nat) :
    ∃ u, run (offers true) (buys u (fee (2*(p+1)) 0 0 (2*p))) 3 first [] = path true := by
  rw [costs_iff]
  simp [limit]; omega

/-- No amount of subdivision repairs equality of first and last costs. -/
theorem sameStillFails (p m : Nat) (back : Bool) :
    ¬ ∃ u, run (offers back) (buys u (fee (m*p) 0 0 (m*p))) 3 first [] = path back :=
  tiedPrices back (m*p)

end Three
#print axioms finer_iff
#print axioms binaryPrice
#print axioms Three.half
end OrbitAudit.Stock.Inquiry
