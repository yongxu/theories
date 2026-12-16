import Offer

/-! Why the one-change assumption matters. If two changes are
allowed, even the initial answer can be fixed independently of the
first sign and the old cost. This counts proposals, not pen events. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

def Twice (f : Propose) (xs : List Bool) :=
  ∀ l m r t : List Bool, l ≠ [] → xs = l++m++r++t →
    f l = f (l++m) ∨ f (l++m) = f (l++m++r) ∨ f (l++m++r) = f xs

/-- Start arbitrarily. Take the first repeat. Then accept one contrary
repeat. In this family that is enough to follow the latest visitor. -/
def second (initial : Bool) (xs : List Bool) :=
  match listen none xs with
  | none => initial
  | some b => (contrary b none xs).getD b

theorem only_twice (a : Bool) (xs : List Bool) : Twice (second a) xs := by
  intro l m r t _ eq
  rw [eq]
  cases h : listen none (l++m) with
  | none =>
    left
    cases e : listen none l with
    | none => simp [second,e,h]
    | some b => rw [latch _ _ _ _ e] at h; contradiction
  | some b =>
    have mid := latch _ _ r _ h
    have end' := latch _ _ t _ mid
    right
    simp only [second,h,mid,end']
    cases c : contrary b none (l++m++r) with
    | some x => right; rw [maintains _ _ _ _ _ c]
    | none =>
      cases z : contrary b none (l++m) with
      | none => left; rfl
      | some x => rw [maintains _ _ _ _ _ z] at c; contradiction

theorem same_first (c : Bool) (last : Option Bool) (xs : List Bool)
    (safe : contrary c last xs = none) (b : Bool) (heard : listen last xs = some b) :
    c = b := by
  induction xs generalizing last with
  | nil => contradiction
  | cons x xs ih =>
    rw [listen] at heard
    split at heard
    next e =>
      cases heard
      by_cases eq : b = c
      · exact eq.symm
      · rw [contrary,if_pos ⟨eq,e⟩] at safe; contradiction
    next ne =>
      rw [contrary,if_neg (fun h => ne h.2)] at safe
      exact ih _ safe heard

theorem twice_enough {w : Work} (initial : Bool) (q : Window w) (i : Nat) (d e : H)
    (wide : 2 ≤ count w) : second initial (signs q i d e) = wire e := by
  let h := q.desk.ear
  let odd := decide (size h%2 = 1)
  have p : size h%2 = odd.toNat := by
    unfold odd
    by_cases x : size h%2 = 1
    · simp [x]
    · simp [x]; omega
  let xs := live h (q.early i) d
  have old := earlier h (q.early i) d odd (Nat.min_le_right ..) p
  rw [supply,second,first_answer _ _ _ _ wide]
  change (contrary ((listen none xs).getD (wire e)) none
    (xs ++ List.replicate (count w) (wire e))).getD _ = _
  cases seen : listen none xs with
  | none =>
    have off := no_repeat (wire e) _ _ seen
    simp [check_later _ _ _ off _ _ wide]
  | some b =>
    have same : proposal odd xs = b := same_first _ _ _ old b seen
    change contrary (proposal odd xs) none xs = none at old
    rw [same] at old
    simp only [Option.getD_some,check_later _ _ _ old _ _ wide]
    split
    next eq => exact eq.symm
    next => rfl

end Organizing.Ports.Drafts.Feedback.Arrival
