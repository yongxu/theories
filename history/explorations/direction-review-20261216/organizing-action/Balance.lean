import Dao.Core.Continuation

/-! The arithmetic of opposite returns. Reuse the kernel's constructive
Bézout certificate, and check that its fuel bound yields Nat.gcd. -/
set_option autoImplicit false
namespace Organizing.Balance
open Dao.Core.Composition

theorem gcdBridge (fuel a b : Nat) (h : a + b ≤ fuel) :
    euclidGcd fuel a b = Nat.gcd a b := by
  induction fuel generalizing a b with
  | zero =>
    have u : a = 0 := by omega
    have v : b = 0 := by omega
    rw [u,v]; rfl
  | succ n ih =>
    cases a with
    | zero => simp [euclidGcd]
    | succ a =>
      cases b with
      | zero => simp [euclidGcd]
      | succ b =>
        rw [euclidGcd]
        split
        · exact (ih _ _ (by omega)).trans (Nat.gcd_sub_self_right (by omega))
        · exact (ih _ _ (by omega)).trans (Nat.gcd_sub_self_left (by omega))

/-- An unsigned count of each of the two returns, before specifying any
ordering. The sign of activity will force the order. -/
def Span (a b : Nat) (x : Int) :=
  ∃ m n : Nat, x = (↑(m*a) : Int) - ↑(n*b)

variable {a b : Nat} {x y : Int}

theorem Span.add (h : Span a b x) (k : Span a b y) : Span a b (x+y) := by
  obtain ⟨i,j,hi⟩ := h
  obtain ⟨m,n,hm⟩ := k
  exact ⟨i+m,j+n,by rw [Nat.add_mul,Nat.add_mul]; omega⟩

theorem Span.scale (h : Span a b x) (m : Nat) : Span a b (m*x) := by
  induction m with
  | zero => exact ⟨0,0,by simp⟩
  | succ m ih => simpa [Int.add_mul] using ih.add h

theorem Span.neg (ha : 0 < a) (hb : 0 < b) (h : Span a b x) : Span a b (-x) := by
  have na : Span a b (-(a : Int)) := by
    refine ⟨b-1, a, ?_⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    rw [Nat.succ_sub_one, Nat.mul_comm a, Nat.succ_mul]; omega
  have pb : Span a b b := by
    refine ⟨b, a-1, ?_⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    rw [Nat.succ_sub_one, Nat.mul_comm b, Nat.succ_mul]; omega
  obtain ⟨m,n,rfl⟩ := h
  have e := (na.scale m).add (pb.scale n)
  rw [Int.mul_neg] at e
  simp only [Int.natCast_mul]
  exact (show -(↑m * (a : Int) - ↑n * ↑b) = -(↑m * (a : Int)) + ↑n * ↑b by omega).symm ▸ e

theorem span_iff (ha : 0 < a) (hb : 0 < b) :
    Span a b x ↔ (↑(Nat.gcd a b) : Int) ∣ x := by
  constructor
  · rintro ⟨m,n,rfl⟩
    simp only [Int.natCast_mul]
    exact Int.dvd_sub
      (Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left ..)))
      (Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right ..)))
  · have g : Span a b (Nat.gcd a b) := by
      obtain ⟨m,n,e⟩ := bezoutEuclidGcd (a+b) a b (Nat.le_refl _)
      rw [gcdBridge _ _ _ (Nat.le_refl _)] at e
      cases e with
      | inl e => exact ⟨m,n,by omega⟩
      | inr e =>
        have ng : Span a b (-(↑(Nat.gcd a b) : Int)) := ⟨m,n,by omega⟩
        simpa using ng.neg ha hb
    rintro ⟨k,rfl⟩
    rw [Int.mul_comm]
    cases k with
    | ofNat n => exact g.scale n
    | negSucc n =>
      rw [Int.negSucc_eq,Int.neg_mul]
      exact (g.scale (n+1)).neg ha hb

end Organizing.Balance
