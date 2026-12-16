import SameFirstReadings

/-! Necessity for arbitrary rules, including rules that retain every
previous reading. With no role information a required alternative
past may be at a different place. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open SharedDecision AtTheReceiver JointDecision.Raw.Four JointDecision.Field
open Division.Return.CommonField Composite JointDecision.Attempts

noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {strict same : Bool} {c : ℤ} {τ : Release} {n : ℕ} {f : Rule Places G n}

theorem unavoidable (fr : d.Free) (ne : p ≠ q)
    (uniform : same = true → anonymous f) (ok : answers strict d p q c τ f) :
    clear strict same c τ := by
  intro i votes quiet all way e old refuse route other eq
  let j := if same then Division.Demo.a else i
  have whereAt : firstRead middleHere j = firstFor same i := by cases same <;> rfl
  have policy : f i = f j := by
    by_cases y : same = true
    · exact uniform y i j
    simp [j,y]
  let a := changed d p q way e 0 (if old then c else 0)
  let v := portion a middle 0
  let u := portion v none 0
  let b := changed d p q route other 0 (if false then c else 0)
  have left : inherits a middle v := anyShare ..
  have right : inherits v none u := anyShare ..
  have sum : (∑ z, (family (lastStock way) middle u).data z) + ∑ z, notes votes z = b middle := by
    rw [SharedDecision.total left right]
    unfold a b
    rw [signed fr ne,signed fr ne]
    simp only [Bool.false_eq_true,if_false,
      show arriving route 0 = 0 by simp [arriving],add_zero]
    exact eq
  obtain ⟨l,t,x,y,path⟩ := mimic way route u τ votes i j quiet
    (whereAt ▸ (validFirst same i).1) (by rw [whereAt];exact all) b sum
  have now (k : Places) : τ k ≤ n := by simpa [distance] using deadline ok k k
  have history :
      localView (family (lastStock way) middle u) τ n votes i =
      localView (family (lastStock route) middle t) τ n (noneRaised Places) j := by
    apply Prod.ext
    · simp [SharedDecision.localView,now,quiet,noneRaised]
    funext k
    exact path k.val
  have actual := ok way e old 0 v u left right votes i
  dsimp only at actual
  rw [history,policy] at actual
  exact twoDemands actual refuse (ok route other false 0 l t x y (noneRaised Places) j)
    (by simp [refused,noneRaised])

theorem whenPossible (fr : d.Free) (ne : p ≠ q) :
    (∃ f : Rule Places G n, (same = true → anonymous f) ∧ answers strict d p q c τ f) ↔
    inReach τ n ∧ clear strict same c τ := by
  refine ⟨fun ⟨_,uniform,ok⟩ => ⟨deadline ok,unavoidable fr ne uniform ok⟩,?_⟩
  rintro ⟨on,sep⟩
  exact ⟨_,by rintro rfl _ _;rfl,works fr ne on sep⟩

end
end InTime.LastCrossing
