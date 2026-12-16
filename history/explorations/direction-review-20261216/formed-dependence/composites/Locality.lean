import Build

namespace Composite
variable {G : Type*} [Group G] [DecidableEq G] {s : State G} {x y u v : G}

/-- Flips commute. Interactions that supply a missing input do not. -/
theorem creates_order (on : enabled s x y) (miss : x*y ∉ s) :
    step (step s x y) x (x*y) ≠ step (step s x (x*y)) x y := by
  obtain ⟨off,active,_⟩ := starts on miss
  rw [show step s x (x*y) = s by rw [step,if_neg off]]
  exact ((forced active).mp rfl).1

theorem independent (p : enabled s x y) (q : enabled s u v)
    (a : u ≠ x*y) (b : v ≠ x*y) (c : x ≠ u*v) (e : y ≠ u*v) :
    step (step s x y) u v = step (step s u v) x y := by
  have first : step s x y = flip (x*y) s := if_pos p
  have second : step s u v = flip (u*v) s := if_pos q
  rw [first,disjoint_flip _ a b,second,disjoint_flip _ c e,first,interchange]

namespace Two
variable {d : Two G} (fr : d.Free)
include fr

omit [DecidableEq G] in
theorem Free.incompatible {i j : Nat} (lt : i < j) :
    d.f j * d.f i ≠ d.f i * d.f j := by
  have pair : d.f j * d.f i = d.r^(j-i) := by
    have split : d.f j = d.r^(j-i)*d.f i := by
      rw [f,f,← mul_assoc,← pow_add,Nat.sub_add_cancel lt.le]
    rw [split,mul_assoc,self,mul_one]
  intro h
  have eq : d.r^(j-i+(j-i)) = d.r^0 := by
    rw [pow_zero,pow_add,← pair,mul_assoc,← mul_assoc (d.f i),← h,
      mul_assoc (d.f j),self,mul_one,self]
  have bad := fr eq
  omega

/-- No distance along the preparation sequence protects the first item
from the last. All its distinct f-products can interact pairwise. -/
theorem Free.clique (P : Finset Nat) {i j k : Nat} (lt : i < j) (lim : j ≤ k+1) :
    enabled (d.stage P k) (d.f j) (d.f i) := by
  have mem := (fr.ready P k).2.2.1
  exact ⟨(mem j).mpr lim,(mem i).mpr (by omega),fr.incompatible lt⟩

end Two
end Composite
