import SameSmallMark

/-! Remove the free allocation used to impersonate a centre from
a leaf. Which part of the two early readings is constrained? -/
set_option autoImplicit false
namespace InTime.LastCrossing
open Division.Return.CommonField SharedDecision AtTheReceiver JointDecision.Raw.Four
noncomputable section
variable {τ : Release} {n : ℕ} {i : Places} {v : Places → Bool}

theorem positive (time : fits false τ n) (j : Places) : 0 < τ j := by
  simp only [fits,Bool.false_eq_true,if_false,Division.Demo.a,Division.Demo.b,Division.Demo.m] at time
  rcases j with _|(_|⟨⟨⟩⟩)
  · exact time.1
  · exact Nat.lt_of_succ_le (Nat.le_trans (by decide : 1 ≤ 2) time.2.1)
  exact time.2.2.1

theorem firstValue (way : Bool) (u : Shares) (time : fits false τ n) (quiet : v i ≠ true) :
    let r := family (lastStock way) middle u
    atStep (localView r τ n v i) 1 =
      if i = middleHere then (∑ j, r.data j) else r.data middleHere + 2 * r.data i := by
  intro r
  have one : 1 ≤ n := by have := length ((window ..).mpr time).1;omega
  have start :
      Division.Return.CommonField.run r.rows r.data τ (notes v) 0 = r.data := by
    funext j;simp [Division.Return.CommonField.run,entry,ne_of_gt (positive time j)]
  have z : notes v i = 0 := by simp [notes,WhoActs.request,quiet]
  rw [observed r v i one,recent]
  change Division.Return.CommonField.next r.rows
    (Division.Return.CommonField.run r.rows r.data τ (notes v) 0) i + entry τ (notes v) 1 i +
    2 * Division.Return.CommonField.run r.rows r.data τ (notes v) 0 i = _
  rw [start,entry,z,ite_self,add_zero]
  by_cases im : i = middleHere
  · subst i
    rw [if_pos rfl]
    have a := centre (shape (goneAtD way) u) r.data
    rw [(fromDivision way u).2] at a
    exact a
  rw [if_neg im,leaf (shape (goneAtD way) u) im]

theorem terminal (way : Bool) (u : Shares) (time : fits false τ n) (quiet : v i ≠ true) :
    let r := family (lastStock way) middle u
    atStep (localView r τ n v i) n = (∑ j, r.data j) + ∑ j, notes v j := by
  intro r
  have on := ((window ..).mpr time).1
  have big : firstRead middleHere i ≤ n :=
    (validFirst false i).1.trans ((validFirst false i).2.trans (length on))
  rw [observed r v i le_rfl]
  exact wholeSum way u τ quiet big (fun j _ => on i j)

theorem silentAtTwo (way : Bool) (u : Shares) (time : fits false τ n) (i : Places)
    (no : ¬∃ j, v j = true) :
    let r := family (lastStock way) middle u
    atStep (localView r τ n v i) 2 = atStep (localView r τ n v i) n := by
  intro r
  have off : v i ≠ true := fun y => no ⟨i,y⟩
  have big := (validFirst true i).1.trans (validFirst true i).2
  rw [terminal way u time off,observed r v i (length ((window ..).mpr time).1)]
  exact wholeSum way u τ off big (fun j y => (no ⟨j,y⟩).elim)

end
end InTime.LastCrossing
