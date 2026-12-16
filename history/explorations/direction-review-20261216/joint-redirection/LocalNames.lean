import FromThePair

/-! For the intervening-contact family, the optimal names can be
computed from just two finite differences. This does not use choice
of an orbit representative or a supplied reference history. -/
set_option autoImplicit false
namespace JointDecision.Raw.Four
open Division Reports

def number (q : ℤ) (i : Bool) (t : Trace) :=
  if i then lateChange t / factor q - 1 else early t

variable {q : ℤ} {D : Type}

theorem byNumber (big : 2 ≤ q) (code : ℤ → D)
    (skip : ∀ u v, code (u - q*v) = code u)
    (next : ∀ u, code u ≠ code (u-1)) :
    ∀ h, (∃ k, ∀ i, code (number q i (Reports.read (observed q) i h)) = k) ↔ yes h := by
  rintro ⟨v,x⟩
  have norm (x : ℤ) :
      number q true (observed q true v x) = v fromA - q * v middle + x - 1 := by
    simp [number,right,Int.mul_ediv_cancel _ (nonzero big)]
  have l (x : ℤ) : number q false (observed q false v x) = v fromA :=
    left q v x
  cases x
  · simp only [Reports.read,yes,Bool.forall_bool,Bool.false_eq_true,if_false,l,norm,add_zero]
    refine ⟨fun ⟨k,e,r⟩ => ?_,False.elim⟩
    rw [show v fromA - q*v middle - 1 = (v fromA - 1) - q*v middle by omega,skip] at r
    exact next _ (e.trans r.symm)
  · simp [Reports.read,yes,Bool.forall_bool,l,norm,skip]

theorem evenCode (even : q % 2 = 0) (u v : ℤ) : parity (u - q*v) = parity u := by
  simp [parity,Int.sub_emod,Int.mul_emod q,even]

theorem neighbor (u : ℤ) : parity u ≠ parity (u-1) :=
  fun eq => by have := opposite eq;omega

def code (q u : ℤ) := Reports.three (u % q)

theorem skip (q u v : ℤ) : code q (u-q*v) = code q u := by
  rw [code,code,Int.sub_mul_emod_self_left]

theorem neighborThree (big : 2 ≤ q) (u : ℤ) : code q u ≠ code q (u-1) := by
  have h : 0 ≤ u % q := Int.emod_nonneg _ (by omega)
  have lt : u % q < q := Int.emod_lt_of_pos _ (by omega)
  by_cases zero : u % q = 0
  · have ne : (u-1) % q ≠ 0 := by
      rw [← Int.emod_sub_emod,zero,zero_sub]
      intro eq
      have h := Int.dvd_of_emod_eq_zero eq
      have one : q ∣ 1 := by simpa using dvd_neg.mp h
      exact (by have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) one;omega)
    simp [code,Reports.three,zero,ne]
  · have e : (u-1) % q = u % q - 1 := by
      rw [← Int.emod_sub_emod]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [code,code,e,Reports.three,if_neg zero,Reports.three]
    split
    · simp
    · exact fun eq => neighbor _ (Option.some.inj eq)

end JointDecision.Raw.Four
