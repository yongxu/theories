import Intervening

/-! All hidden multiples can be computed from the encounter strengths.
An even and an odd example have identical initial contact patterns
and follow the very same directed schedule. -/
set_option autoImplicit false
namespace JointDecision.Raw.Four
open Division Reports
variable {q : ℤ}

theorem obstruct (q : ℤ) : edge (observed q) := by
  let z : Values J := fun _ => 0
  let u := spike fromA (-1)
  exact ⟨z,u,z,leftSame _ _ _,rightSame _ _ _ _
    (by simp [u,z,spike,show last ≠ fromA by decide])
    (by simp [u,z,spike,show middle ≠ fromA by decide])⟩

theorem missing (big : 2 ≤ q) (x : ℤ) : hidden (observed q) x ↔ q ∣ x := by
  constructor
  · rintro ⟨v,w,l,r⟩
    have a := congrArg early l
    have c := congrArg lateChange r
    rw [left,left] at a
    rw [right,right,a,add_zero] at c
    have e := mul_right_cancel₀ (nonzero big) c
    exact ⟨v middle - w middle,by rw [mul_sub];omega⟩
  · rintro ⟨t,rfl⟩
    let v : Values J := fun _ => 0
    let w : Values J := spike middle (-t)
    have eq : observed q false v 0 = observed q false w 0 := by
      have atFirst (u : Values J) (j : Nat) :
          reads (family q) u prior first j = if j = 0 then u first else u first + u fromA := by
        match j with
        | 0 | 1 | _+2 =>
          simp [reads,prior,play,effect,(by decide : first ≠ fromA),fromFirst]
      have lastOld (u : Values J) :
          play (family q) u prior first = u first + u fromA := atFirst u 2
      have off : w first = v first := by simp [w,v,spike,show first ≠ middle by decide]
      have on : w fromA = v fromA := by simp [w,v,spike,show fromA ≠ middle by decide]
      apply Prod.ext
      · funext j; simp [observed,watch,trace,atFirst,off,on]
      · funext j
        cases j <;> simp [observed,watch,trace,reads,afterInput,zero,play,effect,
          lastOld,off,on,(by decide : first ≠ last)]
    refine ⟨v,w,(leftSame _ _ _).trans eq,rightSame _ _ _ _ ?_ ?_⟩
    · simp [w,v,spike,show last ≠ middle by decide]
    · simp [w,v,spike,show fromA ≠ middle by decide]

theorem visible (big : 2 ≤ q) : ¬ hidden (observed q) 1 := by
  rw [missing big]
  intro dvd
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) dvd
  omega

theorem names (big : 2 ≤ q) :
    ¬ coordinated (Reports.read (observed q)) yes Unit ∧
    (coordinated (Reports.read (observed q)) yes Bool ↔ q % 2 = 0) ∧
    single (Reports.read (observed q)) yes (Option Bool) := by
  have h := additive q
  have e := obstruct q
  refine ⟨?_,?_,(threeEnough h).mpr (visible big)⟩
  · intro ok
    obtain ⟨v,w,bad⟩ := e
    obtain ⟨n,good⟩ := canName.mp ok
    exact good v w bad (Subsingleton.elim _ _)
  · rw [exactTwo h,or_iff_right (not_not.mpr e)]
    constructor
    · exact fun no => no q ((missing big _).mpr (dvd_refl q))
    · intro even x hx
      obtain ⟨k,rfl⟩ := (missing big _).mp hx
      rw [Int.mul_emod,even,zero_mul,Int.zero_emod]

end JointDecision.Raw.Four
