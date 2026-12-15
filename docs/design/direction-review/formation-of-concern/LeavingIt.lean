import AfterOneUse

/- When a nonempty offer may be declined, the outside option matters.
   Costs are offsets relative to declining, in common integer units.
   A tie with declining is resolved by declining. Among positive offers
   the very same collect as in SharedStock breaks ties by first position. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Inquiry

variable {X : Type}

def net (u cost : X → Nat) (z : X) : Nat := u z - cost z

def choose (u cost : X → Nat) (l : List X) : Option X :=
  if evalSet (net u cost) l = 0 then none else collect (net u cost) l

private theorem collect_full (u : X → Nat) (l : List X) :
    collect u l = none ↔ l = [] := by
  constructor
  · intro e
    have h := lawful (S := Unit) u () l
    unfold fixed at h
    rw [e] at h
    exact h
  · rintro rfl; rfl

theorem leave_iff (u cost : X → Nat) (l : List X) :
    choose u cost l = none ↔ ∀ y ∈ l, u y ≤ cost y := by
  unfold choose
  have zero : evalSet (net u cost) l = 0 ↔ ∀ y ∈ l, u y ≤ cost y := by
    rw [← Nat.le_zero,belowAll]
    simp [net,Nat.sub_eq_zero_iff_le]
  rw [← zero]
  split
  · exact iff_of_true rfl (by assumption)
  · rename_i h
    rw [collect_full]
    exact iff_of_false (by rintro rfl; exact h rfl) h

variable [DecidableEq X]

/-- Entries strictly before the first occurrence, including any repeated
    other labels. A second occurrence of x never competes with itself. -/
def earlier (x : X) : List X → List X
  | [] => []
  | z::zs => if z = x then [] else z::earlier x zs

theorem not_earlier (x : X) (l : List X) : x ∉ earlier x l := by
  induction l with
  | nil => simp [earlier]
  | cons z zs ih =>
    rw [earlier]; split
    · simp
    · rename_i ne
      simp [Ne.symm ne,ih]

private theorem greedy_iff (w : X → Nat) (l : List X) (x : X) :
    collect w l = some x ↔
      x ∈ l ∧ evalSet w l = w x ∧ (∀ z ∈ earlier x l, w z < w x) := by
  induction l with
  | nil => simp [collect]
  | cons a l ih =>
    rw [collect,earlier]
    change _ ↔ _ ∧ natMax (w a) (evalSet w l) = _ ∧ _
    by_cases eq : a = x
    · subst a
      by_cases h : evalSet w l ≤ w x
      · rw [if_pos h]
        have same : natMax (w x) (evalSet w l) = w x := by
          unfold natMax; split <;> omega
        simp [same]
      · rw [if_neg h,ih]
        have same : natMax (w x) (evalSet w l) = evalSet w l := if_pos (by omega)
        simp [same,show evalSet w l ≠ w x by omega]
    · rw [if_neg eq,List.forall_mem_cons,List.mem_cons,or_iff_right (Ne.symm eq)]
      split
      · rename_i win
        have no : some a ≠ some x := fun h => eq (Option.some.inj h)
        exact iff_of_false no (by
          rintro ⟨_,h,gt,_⟩
          unfold natMax at h
          split at h <;> omega)
      · rename_i lose
        have e : natMax (w a) (evalSet w l) = evalSet w l := if_pos (by omega)
        rw [ih,e]
        exact and_congr_right fun _ => and_congr_right fun h =>
          ⟨fun r => ⟨by omega,r⟩,And.right⟩

theorem take_iff (u cost : X → Nat) (l : List X) (x : X) :
    choose u cost l = some x ↔ x ∈ l ∧ 0 < net u cost x ∧
      (∀ y ∈ l, net u cost y ≤ net u cost x) ∧
      (∀ y ∈ earlier x l, net u cost y < net u cost x) := by
  have lower (hx : x ∈ l) : net u cost x ≤ evalSet (net u cost) l :=
    (belowAll ..).mp (Nat.le_refl _) x hx
  simp only [choose,← belowAll]
  split
  · rename_i zero
    exact iff_of_false (by simp) (by
      rintro ⟨hx,h,_⟩; have := lower hx; omega)
  · rename_i pos
    rw [greedy_iff]
    constructor
    · rintro ⟨hx,eq,first⟩; exact ⟨hx,by omega,by omega,first⟩
    · rintro ⟨hx,_,le,first⟩; exact ⟨hx,Nat.le_antisymm le (lower hx),first⟩

#print axioms leave_iff
#print axioms take_iff
end OrbitAudit.Stock.Inquiry
