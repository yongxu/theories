import Positions

/-! A sharp upper bound. With only two additive records and binary
input, joint identifiability suffices for three names, even if each
side can send at most one name. The construction is by choice; the
bound concerns information, not the cost of learning a code. -/
set_option autoImplicit false
namespace JointDecision.Reports

variable {V M K : Type} [AddCommGroup V] [AddCommGroup M]
  {f : Maps V M} {v w : V}

def parity (x : ℤ) := decide (x % 2 = 0)
def three (x : ℤ) : Option Bool := if x = 0 then none else some (parity x)

theorem opposite {x y : ℤ} (h : parity x = parity y) : x % 2 = y % 2 := by
  by_cases a : x % 2 = 0 <;> by_cases b : y % 2 = 0 <;>
    first | omega | simp [parity,a,b] at h

theorem forced (h : linear f) (p : cross f v w 1)
    (sep : ¬ hidden f 1) : three (pos f v) ≠ three (pos f w) := by
  intro eq
  by_cases z : pos f w = 0
  · have q : pos f v = 0 := by
      by_contra nz
      simp [three,z,nz] at eq
    have u := (positions h p).2.2
    simp only [z,q,zero_add,sub_zero] at u
    exact sep u
  · have length := step h p z
    by_cases e : pos f v = 0
    · simp [three,e,z] at eq
    · rw [three,three,if_neg z,if_neg e] at eq
      have := opposite (Option.some.inj eq)
      omega

omit [AddCommGroup V] [AddCommGroup M] in
theorem detectable (win : coordinated (read f) yes K) : ¬ hidden f 1 := by
  obtain ⟨n,colors⟩ := canName.mp win
  rintro ⟨v,p⟩
  exact colors v v p rfl

theorem threeEnough (h : linear f) :
    single (read f) yes (Option Bool) ↔ ¬ hidden f 1 := by
  refine ⟨fun win => detectable (singleCan win),fun sep => ?_⟩
  apply sendOne (name := fun v => three (pos f v))
  · exact fun _ _ p => forced h p sep
  · exact fun _ _ _ eq => congrArg three (noChange h (h.share eq))

theorem bound (h : linear f) :
    coordinated (read f) yes (Option Bool) ↔ ¬ hidden f 1 :=
  ⟨detectable,fun sep => singleCan ((threeEnough h).mpr sep)⟩

end JointDecision.Reports
