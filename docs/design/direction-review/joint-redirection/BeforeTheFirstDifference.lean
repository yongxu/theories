import AnUnplannedLoss

/-! Before the first different answer, an operation on z itself
can swap the two histories. This does not create information even
when z is allowed to disappear in one of them. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P : State G}
    {x y z : G} {p q : Plan G} {n : ℕ}

theorem continueHere (ok : fulfills P s z (n+1) (.ask x y p q)) :
    P ⊆ step s x y ∧ fulfills P (step s x y) z n (if enabled s x y then p else q) := by
  unfold fulfills finish at ok
  rw [path,run,keptDuring] at ok
  exact ⟨ok.2.2.initial,ok.1,ok.2.2⟩

theorem exposeMore (h : canExpose P s z n) : canExpose P s z (n+1) := by
  obtain ⟨L,k,a,b⟩ := h
  exact ⟨L,by omega,a,b⟩

theorem exposeBefore (out : z ∉ s) (h : canExpose P (step s x y) z n) :
    canExpose P s z (n+1) := by
  obtain ⟨L,k,a,b⟩ := h
  refine ⟨(x,y)::L,by rw [List.length_cons];omega,?_,?_⟩
  · rw [seen,mem_union];exact not_or.mpr ⟨out,a⟩
  exact fun blocked => b (fun w m => blocked _ (mem_union.mpr (.inr m)))

/-- The first distinguishing response has at least one more
attempt to follow on the side which missed it. Earlier common hits
may remove materials, or swap presence and absence of z. -/
theorem needsExposure (sub : P ⊆ s) (out : z ∉ s) (h : possibleWhile P s z n) :
    canExpose P s z n := by
  induction n generalizing s with
  | zero =>
    obtain ⟨p,a,_⟩ := h
    exact (out a.1).elim
  | succ n ih =>
    obtain ⟨p,a,b⟩ := h
    cases p with
    | stop => exact (out a.1).elim
    | ask x y p q =>
      obtain ⟨safeL,l⟩ := continueHere a
      obtain ⟨safeR,r⟩ := continueHere b
      by_cases on : enabled s x y
      · have other := enabledMore (subset_insert z s) on
        rw [if_pos on] at l;rw [if_pos other] at r
        by_cases product : x*y = z
        · have e : step s x y = insert z s := by
            rw [inserted on (fun m => out (product ▸ m)),product]
          have f : step (insert z s) x y = s := by
            rw [step,if_pos other,product,Composite.flip,if_pos (mem_insert_self ..),erase_insert out]
          rw [e] at l;rw [f] at r
          exact exposeMore (ih sub out ⟨p,r,l⟩)
        obtain ⟨eq,fresh⟩ := outOfWay out on product
        rw [eq] at r
        exact exposeBefore out (ih safeL fresh ⟨p,l,r⟩)
      rw [if_neg on,step,if_neg on] at l
      by_cases yes : enabled (insert z s) x y
      · have enough : n ≠ 0 := by
          rintro rfl
          exact out l.1
        exact ⟨[],by rw [List.length_nil];omega,out,unprotected yes on sub safeR⟩
      rw [if_neg yes,step,if_neg yes] at r
      exact exposeMore (ih sub out ⟨q,l,r⟩)

end JointDecision.Attempts.Futures
