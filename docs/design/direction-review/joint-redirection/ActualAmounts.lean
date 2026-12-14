import LastUse

/-! Read the amounts of all realized transmissions on one legal list.
No amounts on unchosen branches are counted. Inputs, order and labels
are identical on the two sides of a comparison. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype K] [DecidableEq I] {s t : Stock I K}
    {l : List (Move I)} {v z : Values I}

def amounts (s : Stock I K) (v : Values I) : List (Move I) → List ℤ
  | [] => []
  | .input i x :: l => amounts s (adjust v i x) l
  | .keep i j :: l => v i * gain (s i) (s j) ::
      amounts (retain s i j) (Division.send s v i j) l
  | .spend i j :: l => v i * gain (s i) (s j) ::
      amounts (pay s i j) (pass s v i j) l

theorem Quiet.empty (h : Quiet s) (r : Runs s v l t z) : ∀ u, amounts s u l = [] := by
  induction r with
  | stop => intro u;rfl
  | keep hit _ => exact (h _ ⟨_,hit⟩).elim
  | spend hit _ => exact (h _ ⟨_,hit⟩).elim
  | input _ ih => intro u;rw [amounts,ih h]

theorem LastUse.real (h : LastUse s) (r : Runs s v l t z) :
    (∀ u, amounts s u l = []) ∨ ∃ i, active s i ∧ ∀ u w : Values I,
      u i = w i → amounts s u l = amounts s w l := by
  induction r with
  | stop => exact .inl fun _ => rfl
  | keep hit rr =>
    have off := (h _ _ hit).1.empty rr
    exact .inr ⟨_,⟨_,hit⟩,fun u w eq => by rw [amounts,amounts,off,off,eq]⟩
  | spend hit rr =>
    have off := (h _ _ hit).2.empty rr
    exact .inr ⟨_,⟨_,hit⟩,fun u w eq => by rw [amounts,amounts,off,off,eq]⟩
  | @input s v i x l t z _ ih =>
    rcases ih h with e|⟨k,on,apply⟩
    · exact .inl fun _ => by rw [amounts,e]
    · refine .inr ⟨k,on,fun u w eq => ?_⟩
      rw [amounts,amounts]
      exact apply _ _ (by rw [adjust,adjust,eq])

/-- No single realized list, even with both contact laws and arbitrary
additional inputs, necessarily shows the change in the amounts it sent.
The resulting local value at the receiver is a different observation. -/
theorem LastUse.mask (h : LastUse s) (r : Runs s v l t z) {E : Type} {u : E → Values I}
    (solo : ∀ i, active s i → ∃ w, v i = u w i) (fallback : E) :
    ∃ w z', Runs s (u w) l t z' ∧ amounts s v l = amounts s (u w) l := by
  rcases h.real r with e|⟨i,on,f⟩
  · obtain ⟨z',g⟩ := r.sameStock (u fallback)
    exact ⟨_,_,g,by rw [e,e]⟩
  · obtain ⟨w,eq⟩ := solo i on
    obtain ⟨z',g⟩ := r.sameStock (u w)
    exact ⟨_,_,g,f _ _ eq⟩

end JointDecision.Field
