import Contrary

/-! The first proposal and the one decision that can replace it.
The solution does not need to know whether the visitor changed. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

def proposal (odd : Bool) (xs : List Bool) :=
  firstChoice (xs.head?.getD false) odd

def offer (odd : Bool) (xs : List Bool) :=
  let c := proposal odd xs
  (contrary c none xs).getD c

theorem begins (odd : Bool) (xs ys : List Bool) (live : xs ≠ []) :
    proposal odd (xs ++ ys) = proposal odd xs := by
  cases xs <;> first | rfl | contradiction

theorem single_change (odd : Bool) (xs : List Bool) : Once (offer odd) xs := by
  intro l m r seen eq
  have nonempty : l++m ≠ [] := by simp [seen]
  rw [eq]
  simp only [offer,begins odd _ r nonempty,begins odd _ m seen]
  cases e : contrary (proposal odd l) none (l++m) with
  | some a => right; rw [maintains _ _ _ _ _ e]
  | none =>
    left
    cases a : contrary (proposal odd l) none l with
    | none => rfl
    | some b => rw [maintains _ _ _ _ _ a] at e; contradiction

variable {w : Work}

theorem earlier (h : H) (j : Nat) (d : H) (odd : Bool)
    (le : j ≤ size h) (agree : size h%2 = odd.toNat) :
    contrary (proposal odd (live h j d)) none (live h j d) = none := by
  apply no_false_alarm _ _ _ _ le
  intro a e
  obtain ⟨xs,x⟩ : ∃ xs, whole h j d = port h :: xs := by cases j <;> exact ⟨_,rfl⟩
  rw [proposal,live,x,e,prior,agree]
  cases odd <;> rfl

theorem test_rule (q : Window w) (i : Nat) (d e : H) (odd : Bool)
    (agree : size q.desk.ear%2 = odd.toNat) (enough : 2 ≤ count w) :
    let xs := signs q i d e
    let c := proposal odd xs
    contrary c none xs = if wire e = c then none else some (wire e) := by
  have heard : live q.desk.ear (q.early i) d ≠ [] := Author.received _ _ _
  simp only [supply,begins odd _ _ heard]
  exact check_later _ _ _ (earlier _ _ d _ (Nat.min_le_right ..) agree) (wire e) _ enough

theorem handles (w : Work) (odd : Bool) (enough : 2 ≤ count w) :
    Handles w odd.toNat (offer odd) := by
  rintro xs a ⟨q,i,d,e,agree,rfl,rfl⟩
  refine ⟨?_,single_change odd _⟩
  dsimp only [offer]
  rw [test_rule q i d e odd agree enough]
  split
  next eq => exact eq.symm
  next => rfl

/-- A reader announcing only after certainty can fail at the very
last pulse, because the same live prefix can be a complete old visit. -/
theorem no_final (w : Work) (two : count w = 2) (odd : Bool) (f : Reader)
    (fixed : Irrevocable f) :
    ¬ ∀ xs a, MayEnd w odd.toNat xs a → f xs = some a := by
  intro ok
  obtain ⟨left,right⟩ := nested w two false odd
  have a := ok _ _ left
  have b := ok _ _ right
  rw [fixed _ _ _ a] at b
  cases odd <;> contradiction

end Organizing.Ports.Drafts.Feedback.Arrival
