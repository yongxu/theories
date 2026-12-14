import OpenOne

/-! With shared inheritance, each end can pass one signed unit of a
common component to a child. The two children have unit contact gain
in absolute value, regardless of all the old cancellations. -/
set_option autoImplicit false
namespace JointDecision.Field.Cut
open Division
variable {I K : Type} [Fintype K] {s : Stock I K} {b : I → Bool} {i j : I} {k : K}

def UnitGain (z : ℤ) := z = 1 ∨ z = -1

theorem piece (nz : s i k ≠ 0) :
    ∃ t : Stock (Option I) (Option K), Event s i t ∧ Meets t none (some i) ∧
      (t none none = 0 ∨ t none none = 1) ∧
      UnitGain (t none (some k)) ∧ (∀ r, r ≠ k → t none (some r) = 0) := by
  classical
  let u (r : K) := if r = k then if 0 < s i k then (1 : ℤ) else -1 else 0
  let c : ℤ := if s i k = u k then 1 else 0
  let t : Stock (Option I) (Option K)
    | none,none => c
    | none,some r => u r
    | some j,none => if j = i then -c else 0
    | some j,some r => if j = i then s i r - u r else s j r
  refine ⟨t,⟨⟨?_,?_⟩,?_⟩,?_,?_,?_,?_⟩
  · intro j ne
    funext r
    cases r <;> simp [t,ne,extend]
  · rintro (_|r) <;> simp [t,extend]
  · intro r
    by_cases e : r = k
    · subst r
      by_cases pos : 0 < s i k <;> simp [t,u,pos] <;> omega
    · simp [t,u,e]
  · refine ⟨by simp,?_⟩
    have val : gain (t none) (t (some i)) = -(c * -c + u k * (s i k - u k)) := by
      rw [gain,Fintype.sum_option]
      rw [Finset.sum_eq_single k]
      · simp [t]
      · intro r _ nr; simp [t,u,nr]
      · simp
    rw [val]
    have nonzero : u k ≠ 0 := by by_cases h : 0 < s i k <;> simp [u,h]
    by_cases same : s i k = u k
    · simp [c,same]
    · simp [c,same,nonzero,sub_eq_zero]
  · by_cases same : s i k = u k <;> simp [t,c,same]
  · by_cases pos : 0 < s i k <;> simp [t,u,pos,UnitGain]
  · intro r ne; simp [t,u,ne]

theorem openTwo (off : b i ≠ b j) (nz : s i k * s j k ≠ 0) :
    Reach .sharing UnitGain s b 2 := by
  classical
  have ne : j ≠ i := fun same => off (congrArg b same.symm)
  obtain ⟨t,e,_,_,a,_⟩ := piece (left_ne_zero_of_mul nz)
  have nz' : t (some j) (some k) ≠ 0 := by
    rw [e.away j ne]; exact right_ne_zero_of_mul nz
  obtain ⟨u,f,_,_,c,other⟩ := piece nz'
  have g : gain (u none) (u (some none)) = -(u none (some (some k)) * t none (some k)) := by
    rw [f.away none (by simp),gain,Fintype.sum_option,extend,mul_zero,zero_add]
    congr 1
    refine Finset.sum_eq_single (some k) ?_ (by simp)
    intro r _ nr
    rw [other r nr,zero_mul]
  have good : UnitGain (gain (u none) (u (some none))) := by
    rw [g]
    rcases a with l|l <;> rcases c with h|h <;> simp [UnitGain,l,h]
  have hit : Meets u none (some none) := ⟨by simp,by unfold UnitGain at good;omega⟩
  exact .divide e (by intro h;cases h)
    (.divide f (by intro h;cases h) (.hit (i := none) (j := some none) off.symm hit good))

theorem exactlyTwoAvailable (s : Stock I K) (b : I → Bool) :
    Reach .sharing UnitGain s b 2 ↔ ∃ n, Reach .sharing (fun _ => True) s b n := by
  rw [possible]
  constructor
  · intro h bar; exact never bar _ _ _ h
  · intro no
    unfold Divides at no
    push Not at no
    obtain ⟨i,j,ne,k,bad⟩ := no
    exact openTwo ne (by simpa using bad : s i k * s j k ≠ 0)

end JointDecision.Field.Cut
