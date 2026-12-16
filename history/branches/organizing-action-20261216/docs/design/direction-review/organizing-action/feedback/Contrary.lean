import ForkedEnd

/-! A common rule for both origins. Which repeat could refute the
draft? The earlier work can only repeat its own last correction. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

def contrary (c : Bool) : Option Bool → Reader
  | _, [] => none
  | last, b::xs =>
    if b ≠ c ∧ last = some b then some b else contrary c (some b) xs

theorem maintains (c : Bool) (last : Option Bool) : Irrevocable (contrary c last) := by
  intro xs ys b
  induction xs generalizing last with
  | nil => simp [contrary]
  | cons a xs ih =>
    rw [List.cons_append,contrary,contrary]
    split
    · exact id
    · exact ih _

theorem no_repeat (c : Bool) (last : Option Bool) (xs : List Bool)
    (silent : listen last xs = none) : contrary c last xs = none := by
  induction xs generalizing last with
  | nil => rfl
  | cons a xs ih =>
    rw [listen] at silent
    split at silent
    · contradiction
    next ne => rw [contrary,if_neg (fun e => ne e.2),ih _ silent]

def prior (b : Bool) (n : Nat) := firstChoice b (decide (n%2 = 1))

theorem next_prior {h : H} {b : Bool} (e : port h = some b) {c : Bool}
    (start : c = prior b (size h)) :
    (∀ a, port (spend h) = some a → c = prior a (size (spend h))) ∧
    (size (spend h) = 0 → some b = none ∨ some b = some c) := by
  have nz : size h ≠ 0 := mt (silent _).mpr (by rw [e]; simp)
  constructor
  · intro a read
    have active : size (spend h) ≠ 0 := mt (silent _).mpr (by rw [read]; simp)
    rw [spend_size] at active
    rw [spend_port _ (by omega),e,Option.map_some] at read
    cases read
    rw [spend_size,start]
    by_cases odd : size h%2 = 1
    · simp [prior,firstChoice,odd,show (size h-1)%2 ≠ 1 by omega]
    · simp [prior,firstChoice,odd,show (size h-1)%2 = 1 by omega]
  · intro z
    rw [spend_size] at z
    rw [start,show size h = 1 by omega]
    exact .inr rfl

theorem readable_visit (h : H) (j : Nat) (d : H) (last : Option Bool) (c : Bool)
    (fresh : Fresh h last) (budget : j ≤ size h) (low : size h ≤ j+1)
    (start : ∀ a, port h = some a → c = prior a (size h))
    (endMark : size h = 0 → last = none ∨ last = some c) :
    contrary c last (live h j d) = none := by
  induction j generalizing h last with
  | zero =>
    change contrary c last ((reports h d).filterMap id) = none
    rw [short_report _ _ low]
    by_cases z : size h = 0
    · rw [smallLog,if_pos (by unfold size at z; omega)]
      rcases endMark z with e|e <;> rw [e] <;> cases wire d <;> cases c <;> rfl
    have unit : size h = 1 := by omega
    have a : outside h = 1 ∨ outside h = -1 := by unfold size at unit; omega
    unfold Fresh at fresh
    rw [read_outside,unit] at start
    rw [read_outside] at fresh
    rcases a with e|e <;> rw [e] at start fresh ⊢
    · have pos : c = true := start true rfl
      rw [pos]
      rcases last with _|(_|_) <;> cases wire d <;> first | rfl | exact (fresh true rfl rfl).elim
    · have neg : c = false := start false rfl
      rw [neg]
      rcases last with _|(_|_) <;> cases wire d <;> first | rfl | exact (fresh false rfl rfl).elim
  | succ j ih =>
    obtain ⟨b,first⟩ := start_sign h
    have e := first (by omega)
    have k := next_prior e (start b e)
    rw [live,whole,repairs,drain_succ,e]
    change contrary c last (b :: live (spend h) j d) = _
    rw [contrary,if_neg (fun o => fresh _ e o.2)]
    exact ih _ _ (enters e) (by rw [spend_size];omega) (by rw [spend_size];omega) k.1 k.2

/-- This includes arbitrary attachment times relative to the visit.
The writer hears all j corrections from the new point of attachment. -/
theorem no_false_alarm (h : H) (j : Nat) (d : H) (c : Bool) (le : j ≤ size h)
    (start : ∀ a, port h = some a → c = prior a (size h)) :
    contrary c none (live h j d) = none := by
  by_cases low : size h ≤ j+1
  · exact readable_visit _ _ _ _ _ (by simp [Fresh]) le low start (by simp)
  apply no_repeat
  cases e : listen none (live h j d) with
  | none => rfl
  | some b =>
    have f := reopen h j le (site (!b))
    have same : live h j (site (!b)) = live h j d := by
      rw [live,live,identical _ _ (by omega) _ d]
    rw [same,latch _ _ _ _ e,site_wire] at f
    cases b <;> contradiction

theorem check_later (c : Bool) (last : Option Bool) (xs : List Bool)
    (off : contrary c last xs = none) (a : Bool) (k : Nat) (long : 2 ≤ k) :
    contrary c last (xs ++ List.replicate k a) = if a = c then none else some a := by
  induction xs generalizing last with
  | nil =>
    rw [List.nil_append]
    by_cases eq : a = c
    · subst a
      clear long off
      rw [if_pos rfl]
      induction k generalizing last with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,contrary,if_neg (by simp)]; exact ih _
    · rw [if_neg eq,show k = (k-2)+1+1 by omega,List.replicate_succ,List.replicate_succ,contrary]
      split
      · rfl
      · rw [contrary,if_pos ⟨eq,rfl⟩]
  | cons b xs ih =>
    rw [contrary] at off
    split at off
    · contradiction
    next ne => rw [List.cons_append,contrary,if_neg ne,ih _ off]

end Organizing.Ports.Drafts.Feedback.Arrival
