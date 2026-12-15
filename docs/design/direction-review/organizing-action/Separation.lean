import Loop

/-! When do spontaneous responses distinguish as much as every
possible external continuation? Includes the boundary case gcd = 2. -/
set_option autoImplicit false
namespace Organizing.Ports

variable {a b : Nat} {R : Return}

def ReadsAll (R : Return) :=
  ∀ h k, (∀ n, role (cycle R h n) = role (cycle R k n)) →
    Dao.Core.Continuation.Same add ask h k

private theorem cut {g : Nat} (pos : 0 < g) (small : g ≤ 2) {x y : Int} (lt : x < y) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ (g : Int) ∣ z := by
  have cases : g = 1 ∨ g = 2 := by omega
  rcases cases with rfl|rfl
  · exact ⟨x,Int.le_refl _,Int.le_of_lt lt,x,by simp⟩
  · exact ⟨2*((x+1)/2),by omega,by omega,(x+1)/2,rfl⟩

private theorem misses {g : Nat} (large : 2 < g) :
    ∀ z : Int, 1 ≤ z → z ≤ 2 → ¬ (g : Int) ∣ z := by
  rintro z l r ⟨k,rfl⟩
  by_cases pos : 0 < k
  · have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg g)
    rw [Int.mul_one] at h
    omega
  · have h := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg g)
      (show k ≤ 0 by omega)
    omega

theorem readsAll_iff (e : Opposing R a b) (ha : 0 < a) (hb : 0 < b) :
    ReadsAll R ↔ Nat.gcd a b ≤ 2 := by
  constructor
  · intro h
    by_cases large : 2 < Nat.gcd a b
    · obtain ⟨p,hp⟩ := prepare 1
      obtain ⟨q,hq⟩ := prepare 2
      have obs := (distinction e ha hb (h:=p) (k:=q) (by omega)).mpr
        (by rw [hp,hq]; exact misses large)
      have bad := (old p q).mp (h p q obs)
      omega
    · omega
  · intro small
    have bound : ∀ p q, (∀ n, role (cycle R p n) = role (cycle R q n)) →
        ¬ net p < net q := by
      intro p q obs lt
      obtain ⟨z,l,r,d⟩ := cut (Nat.gcd_pos_of_pos_left _ ha) small lt
      exact (distinction e ha hb lt).mp obs z l r d
    intro h k obs
    apply (old h k).mpr
    have l := bound h k obs
    have r := bound k h (fun n => (obs n).symm)
    omega

end Organizing.Ports
