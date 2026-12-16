import SpeakInTime

/-!
One shared rule. No per-place policy, identity test, clock reading
other than the final deadline, or prior allocation enters the decision.
-/
set_option autoImplicit false
namespace InTime.SharedDecision
open JointDecision.Attempts Composite WhoActs Finset
open Division.Return.Inward
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
    {r : Situation I K} {m : I} {s : ℕ → I × I} {τ : I → ℕ} {n : ℕ}
    {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q h : Past}

omit [DecidableEq I] in
theorem atLeastThree (v : I → Bool) (yes : ∃ i, v i = true) :
    3 ≤ ∑ i, notes v i := by
  obtain ⟨a,ok⟩ := yes
  have low (i : I) : 0 ≤ notes v i := by simp [notes,request];split <;> decide
  have one : notes v a = 3 := by simp [notes,request,ok]
  have bound := single_le_sum (f := notes v) (fun i _ => low i) (mem_univ a)
  omega

def useTotal (d : Two G) (p q : Past) (x : ℤ) :=
  if x = -1 then some (restoreOne d p) else if x = 1 then some (restoreOne d q) else none

def act (I : Type) (d : Two G) (p q : Past) (n : ℕ) : Rule I G n :=
  fun _ info => useTotal d p q (info.2 (Fin.last n))

omit [Fintype I] [DecidableEq G] in
theorem how (d : Two G) (p q : Past) (r : Situation I K) (s : ℕ → I × I)
    (τ : I → ℕ) (n : ℕ) (v : I → Bool) (i : I) :
    decides (act I d p q n) r s τ v i =
      useTotal d p q ((Division.Return.Inward.run r s τ (notes v) n).data i) := rfl

def eitherCase (r : Situation I K) (p q h : Past) :=
  ((∑ i, r.data i) = -1 ∧ h = p) ∨ ((∑ i, r.data i) = 1 ∧ h = q)

theorem enough (fr : d.Free) (hub : Division.Return.Hub r.rows m) (cases : eitherCase r p q h)
    (opportunity : timely s m τ n) :
    respects d h (decides (act I d p q n) r s τ) := by
  have rest (v : I → Bool) (i : I) (im : i ≠ m) :
      decides (act I d p q n) r s τ v i = none := by
    rw [how,(allHere hub opportunity.2 opportunity.all (notes v)).2 i im];rfl
  have normal : ∑ i : I, notes (noneRaised I) i = 0 := by simp [notes,noneRaised,request]
  constructor
  · refine ⟨m,restoreOne d h,?_,restores fr h,rest _⟩
    rw [how,(allHere hub opportunity.2 opportunity.all _).1,normal,add_zero]
    rcases cases with ⟨z,rfl⟩|⟨z,rfl⟩ <;> rw [z] <;> rfl
  · intro v object
    left
    intro i
    by_cases im : i = m
    · subst i
      have lo := atLeastThree v object
      have base : -1 ≤ ∑ i, r.data i := by
        rcases cases with ⟨z,_⟩|⟨z,_⟩ <;> rw [z]
        decide
      rw [how,(allHere hub opportunity.2 opportunity.all _).1,useTotal,if_neg (by omega),if_neg (by omega)]
    exact rest v i im

/-- The same terminal decoder must work for every allocation and both
pasts, at every site. The lower bound above even allows full histories. -/
theorem exactWindow (fr : d.Free) {stock : Division.Stock I K}
    (hub : Division.Return.Hub stock m) (p q : Past) :
    (∃ g : ℤ → Option (Plan G), ∀ (v : Division.Values I) (h : Past),
      eitherCase (⟨stock,v⟩ : Situation I K) p q h →
      respects d h (decides (n := n) (fun _ info => g (info.2 (Fin.last n)))
        ⟨stock,v⟩ s τ)) ↔ timely s m τ n := by
  constructor
  · rintro ⟨g,works⟩
    let v := fun i : I => if i = m then (-1 : ℤ) else 0
    have base : eitherCase (⟨stock,v⟩ : Situation I K) p q p :=
      .inl ⟨by simp [v],rfl⟩
    exact required (r := ⟨stock,v⟩) hub (works v p base)
  · exact fun done => ⟨useTotal d p q,fun v _ cases =>
      enough fr (r := ⟨stock,v⟩) hub cases done⟩

end InTime.SharedDecision
