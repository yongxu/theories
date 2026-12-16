import PlaceCount

/-! At most q binary checks of current silence on any admissible
visit. Their times may depend on every previous answer. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def Price (m q k n : Nat) :=
  Budget m k n ∧ 2*m+1 ≤ k+q ∧ 3*m ≤ n+q

def Fits (m q k n : Nat) (p : Bool → Plan) :=
  Exchange m k n (perform p) ∧ ∀ b, Affordable m q (p b)

theorem defer {m k n : Nat} {send : Sender} (ok : Exchange m k n send) :
    Exchange m n n send := by
  obtain ⟨_,paid,read,fixed,yes⟩ := ok
  refine ⟨Nat.le_refl _,paid,read,fixed,?_⟩
  intro h sm b
  rw [List.take_of_length_le (Nat.le_of_eq (paid h sm b).1)]
  exact stays _ fixed _ _ _ k (yes h sm b)

theorem discount {m q k n : Nat} {p : Bool → Plan} (ok : Fits m q k n p)
    (few : q < m) :
    2*m+1 ≤ k+q ∧ (k = n → 3*m ≤ k+q) := by
  have limits := any_bound ok.1
  obtain ⟨le,lower,even,_⟩ := limits
  obtain ⟨read,stable,yes⟩ := ok.1.2.2
  obtain ⟨b,no⟩ := exclude (p:=p) read stable yes
  obtain ⟨short,h,sm,eq⟩ := realized m q _ few (ok.2 b)
  obtain ⟨len,ends⟩ := ok.1.2.1 h sm b
  unfold perform at len ends
  rw [eq] at len ends
  obtain ⟨early,late⟩ := spend_at (m:=m) (k:=k) (p:=p b) (by omega) no
  rw [List.length_take] at early late
  refine ⟨by omega,?_⟩
  intro same
  have ret : ∀ g, outside (walk g ((fixedWord (p b)).take k)) = outside g := by
    intro g
    rw [List.take_of_length_le (by omega)]
    exact same_return h g _ (by omega) ends
  have bound := late ret
  omega

theorem price {m q k n : Nat} {p : Bool → Plan} (ok : Fits m q k n p) :
    Price m q k n := by
  have limits := any_bound ok.1
  refine ⟨limits,?_⟩
  by_cases few : q < m
  · have endVisit : Fits m q n n p := ⟨defer ok.1,ok.2⟩
    exact ⟨(discount ok few).1,(discount endVisit few).2 rfl⟩
  · unfold Budget at limits
    omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
