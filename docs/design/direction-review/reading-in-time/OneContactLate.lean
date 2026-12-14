import LeaveOneOut

/-! The decoder needs the right starting point. The very same local
number can retain a correct old answer and a correct revised answer. -/
set_option autoImplicit false
namespace InTime.WhoActs
open Division JointDecision.Attempts Composite
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {i j : I}
  {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h : Past}

/-- The first sender objects immediately AFTER sending. Both directions
are then used, any number of times. Leave only the first recipient.
Starting the decoder one encounter too early undoes the exit. -/
theorem oneLate (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 10 ≤ gain (s i) (s j)) (v : Values I) (sum : v i + v j = 1)
    (L : Division.Plan I) (inside : internalTo i j L) (both : (i,j) ∈ L ∧ (j,i) ∈ L)
    {a b : JointDecision.Attempts.Plan G} (back : restore d h b) :
    let s' := pay s i j
    let w := writeBoth (pass s v i j) i j (true,false)
    let z := exchange s' w L j
    let g := gain (s i) (s j)
    let g' := gain (s' i) (s' j)
    Allowed s ((i,j)::L) ∧ readAfter g z = 1 ∧ readAfter g' z = 4 ∧
    ¬ mandate d h (true,false) (actFrom g a b z) ∧ actFrom g' a b z = none := by
  intro s' w z g g'
  have step : g' = g*(g-1)^2 := nextGain ne opp
  have more : 10 ≤ g' := by rw [step]; exact big.trans (growsAt (by omega : 4 ≤ g)).le
  have total : w i + w j = 4 := by
    unfold w
    rw [written ne, amount ne, sum]
    decide
  have o : ∀ k, s' i k + s' j k = 0 := fun k => (paid ne k).trans (opp k)
  have ok : fits g' (w i + w j) := by rw [total]; unfold fits; omega
  obtain ⟨yes,_,fresh⟩ := readAtEither ne o ((by decide : (4 : ℤ) ≤ 10).trans more) w L inside both ok
  rw [total] at fresh
  change readAfter g' z = 4 at fresh
  have old : readAfter g z = 1 := by
    have dv : g-1 ∣ g' := by rw [step,sq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have keep : g-1 ∣ z - w j :=
      (later ne o ((by decide : (2 : ℤ) ≤ 10).trans more) dv w L inside).2 j
    have start : g-1 ∣ w j - 1 := by
      refine ⟨v i, ?_⟩
      simp [w,writeBoth,request,adjust,spike,ne.symm,pass,effect,g]
      rw [show v j = 1 - v i by omega]
      ring
    have b4 : 4 ≤ g := (show (4 : ℤ) ≤ 10 by decide).trans big
    refine readMark (n := 0) b4 (by unfold fits; omega) ⟨by simp,?_⟩
    rw [level, ← sub_add_sub_cancel z (w j) 1]
    exact dvd_add keep start
  refine ⟨⟨⟨ne,by omega⟩,yes⟩,old,fresh,?_,by simp [actFrom,fresh]⟩
  simpa [mandate,actFrom,old] using changesScene back

end InTime.WhoActs
