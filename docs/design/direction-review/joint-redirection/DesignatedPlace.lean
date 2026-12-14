import FromActualAttempts

/-!
Separate the question of who knows what to do from the question
of who may be told in advance to do it. Keep the same readings. -/
set_option autoImplicit false
namespace InTime.SharedDecision
open JointDecision.Attempts JointDecision.Raw.Four Composite AtTheReceiver
open Division.Return.Inward WhoActs
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {s : Schedule} {τ : Release} {n : ℕ} {way : Bool}

def interpret (d : Two G) (p q : Past) (x : ℤ) : Option (Plan G) :=
  if x = -1 ∨ x = 0 then some (restoreOne d p)
  else if x = 1 then some (restoreOne d q) else none

def assigned (d : Two G) (p q : Past) (n : ℕ) : Rule Places G n :=
  fun i info => if i = middleHere then interpret d p q (info.2 (Fin.last n)) else none

theorem assignedWorks (fr : d.Free) (ne : p ≠ q) (ok : timely s middleHere τ n) :
    handlesAll d p q way s τ (assigned d p q n) := by
  intro h past w v u left right
  let r := family (lastStock way) middle u
  have hub : Division.Return.Hub r.rows middleHere := shape (goneAtD way) u
  have base : (∑ i, r.data i) = lastValues d p q h way w middle := total left right _
  have here (votes : Places → Bool) :
      decides (assigned d p q n) r s τ votes middleHere =
      interpret d p q (lastValues d p q h way w middle + ∑ i, notes votes i) := by
    simp only [decides,assigned,view,Fin.val_last,if_true,(allHere hub ok.2 ok.all _).1,base]
  have away (votes : Places → Bool) (i : Places) (im : i ≠ middleHere) :
      decides (assigned d p q n) r s τ votes i = none := by simp [decides,assigned,im]
  have normal : ∑ i, notes (noneRaised Places) i = 0 := by simp [notes,noneRaised,request]
  change respects d h (decides (assigned d p q n) r s τ)
  constructor
  · refine ⟨middleHere,restoreOne d h,?_,restores fr h,away _⟩
    rw [here,normal,add_zero]
    rcases past with rfl|rfl
    · rw [firstTotal fr ne];cases way <;> rfl
    · rw [secondTotal fr ne];rfl
  intro votes any
  left
  intro i
  by_cases eq : i = middleHere
  · subst i
    have low := atLeastThree votes any
    rw [here]
    have bound : -1 ≤ lastValues d p q h way w middle := by
      rcases past with rfl|rfl
      · rw [firstTotal fr ne];cases way <;> decide
      · rw [secondTotal fr ne];decide
    have big : 1 < lastValues d p q h way w middle + ∑ i, notes votes i := by omega
    rw [interpret,if_neg (by omega),if_neg big.ne']
  exact away _ _ eq

theorem namedIff (fr : d.Free) (ne : p ≠ q) :
    (∃ f : Rule Places G n, handlesAll d p q way s τ f) ↔
      timely s middleHere τ n :=
  ⟨fun ⟨_,ok⟩ => needed ok,fun ok => ⟨_,assignedWorks fr ne ok⟩⟩

theorem bothRoutes (fr : d.Free) (ne : p ≠ q) (n : ℕ) :
    ∃ f : Rule Places G n, ∀ way s τ,
      handlesAll d p q way s τ f ↔ timely s middleHere τ n :=
  ⟨assigned d p q n,fun _ _ _ => ⟨needed,assignedWorks fr ne⟩⟩

end
end InTime.SharedDecision
