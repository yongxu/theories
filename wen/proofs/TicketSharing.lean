import Init

/-!
## From consuming a ticket to detecting a common option

A list slot is one ticket. Equal faces in different slots can each be taken.
Eligibility is fixed. A step may choose any eligible slot, paying for it by
removing that occurrence. The two separate questions start afresh, the joint
question passes on exactly what was left. Feasibility is existential over
paths, with no requirement to choose before the requests are known.

An independent model of §2 in docs/design/WEN-FROM-FEW.zh.md. This file
proves the criterion for any finite pile. It does not verify the interpreter.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace TicketSharing

universe u
variable {α : Type u} {a b : α → Bool} {s t : List α} {i j : Nat}

/-- Pick the head or pass over it to take a later ticket. -/
inductive Take (a : α → Bool) : List α → List α → Prop where
  | head {x xs} : a x = true → Take a (x :: xs) xs
  | later {x xs ys} : Take a xs ys → Take a (x :: xs) (x :: ys)

inductive Run (a : α → Bool) : Nat → List α → List α → Prop where
  | stop {s : List α} : Run a 0 s s
  | step {n : Nat} {s t u : List α} : Take a s t → Run a n t u → Run a (n+1) s u

def Can (a : α → Bool) (i : Nat) (s : List α) : Prop := ∃ t, Run a i s t

def Conflict (a : α → Bool) (i : Nat) (b : α → Bool) (j : Nat) (s : List α) : Prop :=
  Can a i s ∧ Can b j s ∧ ¬∃ t, Run a i s t ∧ Can b j t

def Shared (a b : α → Bool) (s : List α) : Prop :=
  ∃ x ∈ s, a x = true ∧ b x = true

def capacity (a : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => bif a x then (capacity a xs).succ else capacity a xs

theorem capacity_le_length (a : α → Bool) (s : List α) : capacity a s ≤ s.length := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [capacity]
    cases a x
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

private theorem Take.spends (h : Take a s t) : capacity a s = (capacity a t).succ := by
  induction h with
  | head ha => rw [capacity, ha]; rfl
  | @later x xs ys _ ih =>
    rw [capacity, capacity, ih]
    cases a x <;> rfl

theorem Run.balance (h : Run a i s t) : capacity a s = capacity a t + i := by
  induction h with
  | stop => rfl
  | step take _ ih => exact take.spends.trans (congrArg Nat.succ ih)

private theorem first (a : α → Bool) (s : List α) (h : 0 < capacity a s) :
    ∃ t, Take a s t := by
  induction s with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons x xs ih =>
    cases ha : a x with
    | true => exact ⟨xs, .head ha⟩
    | false =>
      rw [capacity, ha] at h
      obtain ⟨t, step⟩ := ih h
      exact ⟨x :: t, .later step⟩

/-- The count is derived from the transition rule and is attainable. -/
theorem can_iff : Can a i s ↔ i ≤ capacity a s := by
  constructor
  · rintro ⟨t, path⟩
    rw [path.balance]
    exact Nat.le_add_left _ _
  · induction i generalizing s with
    | zero => exact fun _ => ⟨s, .stop⟩
    | succ i ih =>
      intro hi
      obtain ⟨t, step⟩ := first a s (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
      rw [step.spends] at hi
      obtain ⟨u, path⟩ := ih (Nat.le_of_succ_le_succ hi)
      exact ⟨u, .step step path⟩

private theorem eligible_pos {x : α} (hx : x ∈ s) (ha : a x = true) :
    0 < capacity a s := by
  induction hx with
  | head => rw [capacity, ha]; exact Nat.succ_pos _
  | @tail y ys _ ih =>
    rw [capacity]
    cases a y
    · exact ih
    · exact Nat.succ_pos _

private theorem liftShared {x : α} (h : Shared a b s → Shared a b t) :
    Shared a b (x :: s) → Shared a b (x :: t) := by
  rintro ⟨y, hy, ok⟩
  cases hy with
  | head => exact ⟨x, .head _, ok⟩
  | tail _ mem =>
    obtain ⟨z, hz, both⟩ := h ⟨y, mem, ok⟩
    exact ⟨z, .tail _ hz, both⟩

/-- Either B has lost no capacity and all overlap survives, or an actual
shared ticket has been spent. This tracks A's choices, not a greedy policy. -/
private def Effect (a b : α → Bool) (s t : List α) : Prop :=
  (capacity b t = capacity b s ∧ (Shared a b s ↔ Shared a b t)) ∨
  (capacity b t < capacity b s ∧ Shared a b s)

private theorem Take.effect (b : α → Bool) (h : Take a s t) : Effect a b s t := by
  induction h with
  | @head x xs ha =>
    cases hb : b x with
    | true =>
      refine .inr ⟨?_, x, .head _, ha, hb⟩
      rw [capacity, hb]
      exact Nat.lt_succ_self _
    | false =>
      refine .inl ⟨?_, ?_, ?_⟩
      · rw [capacity, hb]; rfl
      · rintro ⟨y, hy, both⟩
        cases hy with
        | head => exact nomatch hb.symm.trans both.2
        | tail _ mem => exact ⟨y, mem, both⟩
      · exact fun ⟨y, mem, both⟩ => ⟨y, .tail _ mem, both⟩
  | @later x xs ys _ ih =>
    rcases ih with ⟨eq, same⟩ | ⟨lt, y, mem, both⟩
    · refine .inl ⟨?_, liftShared same.mp, liftShared same.mpr⟩
      rw [capacity, capacity, eq]
    · refine .inr ⟨?_, y, .tail _ mem, both⟩
      rw [capacity, capacity]
      cases b x
      · exact lt
      · exact Nat.succ_lt_succ lt

private theorem Run.effect (b : α → Bool) (path : Run a i s t) : Effect a b s t := by
  induction path with
  | stop => exact .inl ⟨rfl, Iff.rfl⟩
  | step step _ ih =>
    rcases step.effect b with ⟨eq, same⟩ | ⟨lt, common⟩
    · rcases ih with ⟨eq', same'⟩ | ⟨lt', common'⟩
      · exact .inl ⟨eq'.trans eq, same.trans same'⟩
      · exact .inr ⟨lt_of_lt_of_eq lt' eq, same.mpr common'⟩
    · refine .inr ⟨?_, common⟩
      rcases ih with ⟨eq', _⟩ | ⟨lt', _⟩
      · rw [eq']; exact lt
      · exact Nat.lt_trans lt' lt

theorem Conflict.shared (h : Conflict a i b j s) : Shared a b s := by
  obtain ⟨⟨t, path⟩, canB, clash⟩ := h
  rcases path.effect b with ⟨eq, _⟩ | ⟨_, common⟩
  · exact False.elim (clash ⟨t, path, can_iff.mpr (eq.symm ▸ can_iff.mp canB)⟩)
  · exact common

private theorem exhausted {m n : Nat} (h : n = m + n) : m = 0 := by
  induction n with
  | zero => exact h.symm
  | succ _ ih => exact ih (Nat.succ.inj h)

theorem Shared.atCapacity (h : Shared a b s) :
    Conflict a (capacity a s) b (capacity b s) s := by
  refine ⟨can_iff.mpr (Nat.le_refl _), can_iff.mpr (Nat.le_refl _), ?_⟩
  rintro ⟨t, path, canB⟩
  rcases path.effect b with ⟨_, same⟩ | ⟨lt, _⟩
  · obtain ⟨x, mem, ha, _⟩ := same.mp h
    exact Nat.ne_of_gt (eligible_pos mem ha) (exhausted path.balance)
  · exact Nat.not_le_of_lt lt (can_iff.mp canB)

/-- Hiding the counts in 争 yields exactly 同票. -/
theorem shared_iff_conflict :
    Shared a b s ↔ ∃ i j, 0 < i ∧ 0 < j ∧ Conflict a i b j s := by
  constructor
  · rintro ⟨x, mem, ha, hb⟩
    exact ⟨_, _, eligible_pos mem ha, eligible_pos mem hb,
      Shared.atCapacity ⟨x, mem, ha, hb⟩⟩
  · exact fun ⟨_, _, _, _, clash⟩ => clash.shared

/-- The search bound need only cover the pile, regardless of its size. -/
theorem shared_iff_bounded {bound : Nat} (enough : s.length ≤ bound) :
    Shared a b s ↔ ∃ i j, 0 < i ∧ i ≤ bound ∧ 0 < j ∧ j ≤ bound ∧ Conflict a i b j s := by
  constructor
  · rintro ⟨x, mem, ha, hb⟩
    exact ⟨_, _, eligible_pos mem ha, Nat.le_trans (capacity_le_length a s) enough,
      eligible_pos mem hb, Nat.le_trans (capacity_le_length b s) enough,
      Shared.atCapacity ⟨x, mem, ha, hb⟩⟩
  · exact fun ⟨_, _, _, _, _, _, clash⟩ => clash.shared

/-- One common ticket and two identical copies both yield 同票. The latter
still admits one request from each person, so keep the counts to ask 争. -/
theorem one_vs_two {x : α} (ha : a x = true) (hb : b x = true) :
    Conflict a 1 b 1 [x] ∧ Shared a b [x, x] ∧ ¬ Conflict a 1 b 1 [x, x] := by
  have single := Shared.atCapacity (a := a) (b := b) (s := [x]) ⟨x, .head _, ha, hb⟩
  have one (p : α → Bool) (hp : p x = true) : capacity p [x] = 1 := by
    rw [capacity, hp]; rfl
  rw [one a ha, one b hb] at single
  exact ⟨single, ⟨x, .head _, ha, hb⟩, fun clash =>
    clash.2.2 ⟨[x], .step (.head ha) .stop, [], .step (.head hb) .stop⟩⟩

#print axioms shared_iff_conflict
#print axioms shared_iff_bounded
#print axioms one_vs_two

end TicketSharing
