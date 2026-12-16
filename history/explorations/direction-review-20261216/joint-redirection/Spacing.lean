import CleanExit
import Mathlib.Algebra.GCDMonoid.Finset

/-!
Which original marks can together replace A? A common divisor of all
available exponents constrains even unrestricted multiplication. For
sufficiency we must additionally respect actual contact and avoid
temporaries whose presence differs from one history to another.
-/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset
universe u
variable {G : Type u} [Group G] {d : Two G} {P : Finset Nat}

def spacing (P : Finset Nat) := P.gcd (fun i => i+2)

def lattice (d : Two G) (m : Nat) (x : G) :=
  ∃ j : ℤ, (m : ℤ) ∣ j ∧ (x = d.r^j ∨ x = d.r^j * d.b)

theorem mirror (d : Two G) (i : ℤ) : d.b*d.r^i = (d.r^i)⁻¹*d.b := by
  have a : d.a⁻¹ = d.a := inv_eq_of_mul_eq_one_right d.aa
  have b : d.b⁻¹ = d.b := inv_eq_of_mul_eq_one_right d.bb
  have h : SemiconjBy d.b d.r d.r⁻¹ := by
    change d.b*d.r = d.r⁻¹*d.b
    rw [Two.r,mul_inv_rev,a,b,← mul_assoc,d.bb,mul_assoc,d.bb,mul_one,one_mul]
  have eq := h.zpow_right i
  rw [inv_zpow] at eq
  exact eq

theorem multiply {x y : G} {n : Nat} (a : lattice d n x) (b : lattice d n y) :
    lattice d n (x*y) := by
  obtain ⟨i,u,rfl|rfl⟩ := a <;> obtain ⟨j,v,rfl|rfl⟩ := b
  · exact ⟨i+j,Int.dvd_add u v,.inl (zpow_add ..).symm⟩
  · exact ⟨i+j,Int.dvd_add u v,.inr (by rw [zpow_add,mul_assoc])⟩
  · exact ⟨i-j,Int.dvd_sub u v,.inr (by rw [zpow_sub,mul_assoc,mirror,mul_assoc])⟩
  · refine ⟨i-j,Int.dvd_sub u v,.inl ?_⟩
    rw [zpow_sub,← mul_assoc,mul_assoc _ d.b,mirror,mul_assoc _ _ d.b,mul_assoc _ d.b,
      d.bb,mul_one]

theorem noPeriod (fr : d.Free) (i : ℤ) (eq : d.r^i = 1) : i = 0 := by
  cases i with
  | ofNat n =>
    change d.r^(n : ℤ) = 1 at eq
    rw [zpow_natCast] at eq
    have hn := fr (eq.trans (pow_zero d.r).symm)
    subst n
    rfl
  | negSucc n =>
    rw [zpow_negSucc,inv_eq_one] at eq
    have hn := fr (eq.trans (pow_zero d.r).symm)
    omega

theorem blocks [DecidableEq G] (fr : d.Free)
    (has : Residue.generated ((d.home P).erase d.a) d.a) : spacing P = 1 := by
  have base : ∀ x ∈ (d.home P).erase d.a, lattice d (spacing P) x := by
    intro x m
    obtain ⟨ne,h⟩ := mem_erase.mp m
    rw [Two.home,mem_union,Two.seed,mem_insert,mem_singleton] at h
    rcases h with (eq|rfl)|rest
    · exact (ne eq).elim
    · exact ⟨0,dvd_zero _,.inr (by simp)⟩
    · obtain ⟨i,im,rfl⟩ := mem_image.mp rest
      have dv : spacing P ∣ (i+2) := gcd_dvd (f := fun i => i+2) im
      exact ⟨((i+2 : Nat):ℤ),Int.natCast_dvd_natCast.mpr dv,.inl (by rw [zpow_natCast];rfl)⟩
  obtain ⟨i,dv,eq|eq⟩ := has _ base (fun _ _ a b _ => multiply a b)
  · exfalso
    have clash : d.r*d.a ≠ d.a*d.r := by simpa using fr.clash 0
    exact clash (by rw [eq];exact (Commute.refl d.r).zpow_right i)
  · have one : d.r^(i+1) = 1 := by
      rw [zpow_add,zpow_one,Two.r,← mul_assoc,← Two.r,← eq,d.aa]
    have neg := noPeriod fr _ one
    have uniq : (spacing P : ℤ) ∣ (1 : Nat) := by
      have h := Int.dvd_sub (Int.dvd_zero _) dv
      rw [show 0-i = 1 by omega] at h
      exact h
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp uniq)

end JointDecision.Hidden
