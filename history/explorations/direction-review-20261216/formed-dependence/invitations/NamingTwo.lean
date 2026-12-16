import NamingOne

/-! Distinguish a limit on information from a limit on proposals. Here
the private calculation is designed using the example, not learned. -/
namespace Composite.Invitation
variable {H : Type*} [Group H]

def secondName (x k : H) := x*(k*k)*x⁻¹

/-- Exactly two possible slots. A fresh child considers the square
of the right parent on its right, its conjugate on its left. -/
def choices (i : H) : Book H → Script H
  | [((x,k),true)] => [(i,k*k),(secondName x k,i)]
  | _ => []

theorem two_slots (i : H) (l : Book H) : (choices i l).length ≤ 2 := by
  unfold choices
  split <;> simp

theorem rename_mul (g a b : H) : rename g (a*b) = rename g a * rename g b := by
  simp [rename,mul_assoc]

theorem rename_second (g a b : H) :
    rename g (secondName a b) = secondName (rename g a) (rename g b) := by
  have h : rename g a⁻¹ = (rename g a)⁻¹ := by simp [rename,mul_assoc]
  simp only [secondName,rename_mul,h]

theorem no_privileged_index (g i : H) (l : Book H) :
    choices (rename g i) (relabel g l) =
    (choices i l).map (fun (a,b) => (rename g a,rename g b)) := by
  rcases l with _|⟨⟨⟨x,k⟩,b⟩,t⟩
  · rfl
  cases t
  · cases b
    · rfl
    · simp [relabel,choices,rename_mul,rename_second]
  · cases b <;> rfl

def permits (s : State H) (r : H → Book H) (p : Call H) :=
  enabled s p.1 p.2 ∧ ∃ i ∈ s, p ∈ choices i (r i)

end Composite.Invitation

namespace Composite.Possibility.Four.Echo
open Composite.Invitation Finset

private theorem direct_T : ∃ r, beforeX T = ((T,V),false)::r := by
  let earlier := firstW ++ [(U,T)] ++ measuredSteps [false,true,false]
  have e : past = earlier ++ (scanSteps ++ finishLesson) := rfl
  have c : run old earlier = scene true full := by
    unfold earlier
    rw [append,append,same_collection]
    change (collect (step (run old firstW) U T) _).2 = _
    rw [start.2.2.1,measured]
    rfl
  rw [beforeX,e,events_append,read_append,c]
  have out : events (scene true full) (scanSteps ++ finishLesson) =
      [((V,K),false),((V,K),true),((K,J),false),((K,J),true),
        ((T,V),false),((V,K),false),((V,K),true),((U,K),true)] := by decide
  rw [out]
  generalize readAt T [] _ = t
  exact ⟨_,rfl⟩

theorem J_proposes (e d : Bool) :
    choices J (notebook e d J) = [(J,M),(N,J)] := by
  rw [(full_records e d).1]
  decide

theorem alone (e d : Bool) :
    ∀ i ∈ (startAt d true).here, i ≠ J → choices i (notebook e d i) = [] := by
  obtain ⟨_,z,t,k⟩ := full_records e d
  obtain ⟨r,a⟩ := direct_T
  rw [exactly]
  intro i p n
  change i ∈ (insert (traceItem d) {T,U,K,J} : Scene).erase U at p
  simp only [mem_erase,mem_insert,mem_singleton] at p
  rcases p with ⟨b,h|h|h|h|h⟩ <;> subst i
  · rw [z]; rfl
  · rw [t,a]; rfl
  · exact (b rfl).elim
  · rw [k]; rfl
  · exact (n rfl).elim

/-- Both choices can be put forward at once. No serial search, no
feedback about an absent partner, no access to X's other contacts.
Only one offered pair actually has both participants. -/
theorem two_are_enough (e d : Bool) (p : Call G) :
    permits (startAt d true).here (notebook e d) p ↔ p = firstPair d := by
  have j := J_proposes e d
  have n := alone e d
  rw [exactly] at n ⊢
  constructor
  · rintro ⟨a,i,h,b⟩
    by_cases c : i = J
    · rw [c,j] at b
      simp only [List.mem_cons,List.not_mem_nil,or_false] at b
      rcases b with rfl|rfl <;> revert a <;> cases d <;> decide
    rw [n i h c] at b
    exact (List.not_mem_nil b).elim
  · rintro rfl
    refine ⟨?_,J,?_,?_⟩
    · cases d <;> decide
    · cases d <;> decide
    · rw [j]; cases d <;> decide

theorem both_options (e d : Bool) :
    let s := (startAt d true).here
    ∃ p, permits s (notebook e d) p ∧
      (∀ q, permits s (notebook e d) q → q = p) ∧ step s p.1 p.2 = insert (traceItem d) base := by
  refine ⟨firstPair d,(two_are_enough e d _).mpr rfl,fun q => (two_are_enough e d q).mp,?_⟩
  rw [exactly]
  cases d <;> decide

end Composite.Possibility.Four.Echo
