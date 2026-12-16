import WhoseDeadline
import AtTheFirstConflict
import ActingOnAPromise
import NothingToSpare

/-! A recipient of a specific positive request need not be told
the whole convention. But a bit never read during actual preparation
can still matter. This assertion concerns the concrete 'timed' scheme. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

def demanded (r : Terms) (g : Uses) := ∃ i, r (some i) ∧ family i g
def executes (r : Terms) (g : Uses) (plan : Plan M) :=
  g.val ⊆ finish (firstStock (timed r)) 2 plan ∧
  g.val ⊆ finish (secondStock (timed r)) 2 plan

theorem branches (r : Terms) :
    firstStock (timed r) = larger (usePositive r) ∧
    secondStock (timed r) = onMiss (deadline r) := delivered ..

theorem singleBit (s : Bool) (g : Uses) :
    ∃ plan, ∀ r, termsPossible r → usePositive r = s → demanded r g → executes r g plan := by
  by_cases contains : direction s ∈ g.val
  · obtain ⟨p,l,t⟩ := recover s g.property
    refine ⟨p,fun r ok value req => ?_⟩
    have slow : deadline r = false := by
      by_contra yes
      have no := availableSign ok (Bool.eq_true_of_not_eq_false yes)
      rw [value] at no
      obtain ⟨i,asked,inSet⟩ := req
      have e : (!i) = s := by
        have ne : i ≠ s := fun h => no (h ▸ asked)
        revert ne;cases i <;> cases s <;> decide
      exact inSet (e.symm ▸ contains)
    rw [executes,(branches r).1,(branches r).2,slow,value]
    exact ⟨l,t⟩
  obtain ⟨p,l,c,t⟩ := withoutClock s g.property contains
  refine ⟨p,fun r _ e _ => ?_⟩
  rw [executes,(branches r).1,(branches r).2,e]
  cases deadline r
  · exact ⟨l,t⟩
  exact ⟨l,c⟩

theorem noPlan (s : Bool) (p : Plan M)
    (h : pairAt (lastIndex s) ⊆ finish (larger (!s)) 2 p)
    (l : pairAt (lastIndex s) ⊆ finish alternative 2 p)
    (r : pairAt (lastIndex s) ⊆ finish (larger s) 2 p) : False := by
  apply noRoom (z := direction s) (by cases s <;> decide) (by cases s <;> decide)
    (by cases s <;> decide) (by cases s <;> decide) (by cases s <;> decide)
    (by cases s <;> decide) _ h l r
  cases s <;> decide

def slowOnly : Terms := fun m => m = some false

theorem asksInBoth : termsPossible slowOnly ∧ termsPossible bothFamilies ∧
    deadline slowOnly = false ∧ deadline bothFamilies = false ∧
    usePositive slowOnly = true ∧ usePositive bothFamilies = false ∧
    demanded slowOnly (eightUses 7) ∧ demanded bothFamilies (eightUses 7) := by
  have mem : family false (eightUses 7) := by unfold family;decide
  exact ⟨(proper _).mpr ⟨none,by simp [slowOnly]⟩,
    (proper _).mpr ⟨none,fun h => h rfl⟩,by simp [deadline,slowOnly],
    by simp [deadline,bothFamilies,exceptFor],by simp [usePositive,slowOnly],
    by simp [usePositive,bothFamilies,exceptFor],⟨false,rfl,mem⟩,
    ⟨false,by simp [bothFamilies,exceptFor],mem⟩⟩

/-- Same actual sequence in the miss case, same time request, same
purpose. In both versions the later plan must work on either origin. -/
theorem unrevealed :
    path (startWith false) 3 (timed slowOnly).give =
      path (startWith false) 3 (timed bothFamilies).give ∧
    ¬∃ p, executes slowOnly (eightUses 7) p ∧ executes bothFamilies (eightUses 7) p := by
  obtain ⟨_,_,a,b,c,d,_⟩ := asksInBoth
  constructor
  · simp only [timed,(asItHappens _ _).2,a,b]
  rintro ⟨p,h,k⟩
  rw [executes,(branches _).1,(branches _).2,a,c] at h
  rw [executes,(branches _).1,d] at k
  have sub : pairAt 7 ⊆ (eightUses 7).val := subset_union_left
  exact noPlan false p (sub.trans h.1) (sub.trans h.2) (sub.trans k.1)

end InTime.Arrivals.Remainder
