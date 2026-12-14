import ReadTheLastTwo
import WhoseActCanCount
import DesignatedPlace

/-! Observations are the successive local integers and the site's own
opinion if formed by the deadline. Use a single decoder at any place
which can be reached from every release; no source label is read. -/
set_option autoImplicit false
namespace InTime.SharedDecision
open Division.Return.CommonField JointDecision.Attempts Composite WhoActs

variable {I K : Type} [Fintype I] [Fintype K] {r : Situation I K}
    {τ : I → ℕ} {n : ℕ} {m i a : I}
    {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h p q : Past}

def localView (r : Situation I K) (τ : I → ℕ) (n : ℕ) (v : I → Bool) (i : I) : View n :=
  (if τ i ≤ n then some (v i) else none,
    fun k => Division.Return.CommonField.run r.rows r.data τ (notes v) k.val i)

def readHere (d : Two G) (p q : Past) (degree : ℤ) (info : View n) :=
  if info.1 = some true then none else
  interpret d p q (info.2 (Fin.last n) + degree * info.2 ⟨n-1,by omega⟩)

/-- No assumption about which of the two paths brought the old
feedback to the parent. The case of no hits is excluded. -/
def inherited (r : Situation I K) (p q h : Past) :=
  (((∑ i, r.data i) = -1 ∨ (∑ i, r.data i) = 0) ∧ h = p) ∨
    ((∑ i, r.data i) = 1 ∧ h = q)

variable [DecidableEq I]

theorem blindBefore (hub : Division.Return.Hub r.rows m) (τ : I → ℕ) (n : ℕ) :
    shutOut (localView r τ n) (informed m τ n) := by
  intro i late
  unfold informed at late
  push Not at late
  obtain ⟨a,l⟩ := late
  refine ⟨only a,⟨a,by simp [only]⟩,?_⟩
  apply Prod.ext
  · by_cases ia : i = a
    · subst i;simp [distance] at l;simp [localView,not_le.mpr l]
    simp [localView,only,noneRaised,ia]
  funext k
  exact notHere (a := a) hub (by intro j ja; simp [notes,only,noneRaised,ja])
    k.val i (by omega)

theorem informedActs (fr : d.Free) (hub : Division.Return.Hub r.rows m) (reg : regular r.rows m)
    (past : inherited r p q h) (v : I → Bool) (time : informed m τ n i) :
    valid d h v (readHere d p q (Division.Return.size (r.rows m)) (localView r τ n v i)) := by
  have own : τ i ≤ n := by simpa [distance] using time i
  by_cases veto : v i = true
  · have e : (localView r τ n v i).1 = some true := by simp [localView,own,veto]
    rw [readHere,if_pos e]
    exact ⟨i,veto⟩
  have quiet : notes v i = 0 := by simp [notes,request,veto]
  have no : (localView r τ n v i).1 ≠ some true := by simp [localView,own,veto]
  rw [readHere,if_neg no]
  change valid d h v (interpret d p q (recent r.rows r.data τ (notes v) _ n i))
  rw [receives hub reg r.data time quiet]
  by_cases any : ∃ j, v j = true
  · have low := atLeastThree v any
    have base : -1 ≤ ∑ i, r.data i := by
      rcases past with ⟨(x|x),_⟩|⟨x,_⟩ <;> omega
    rw [interpret,if_neg (by omega),if_neg (by omega)]
    exact any
  have silent : v = noneRaised I := by
    funext j
    exact Bool.eq_false_iff.mpr fun e => any ⟨j,e⟩
  have z : ∑ j, notes v j = 0 := by simp [silent,notes,noneRaised,request]
  rw [z,add_zero]
  rcases past with ⟨(x|x),rfl⟩|⟨x,rfl⟩ <;> rw [x] <;>
    exact Or.inl ⟨silent,restores fr _⟩

end InTime.SharedDecision
