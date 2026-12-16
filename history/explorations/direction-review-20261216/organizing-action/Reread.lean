import Future

/-! What must a trace retain when the question can change after writing?
The reader gets even the final physical balance, hence can replay every
future port experiment. Only the saved mark survives from the record. -/
set_option autoImplicit false
namespace Organizing.Ports.Future

/-- Follow the same physical steps as record. -/
def finish (π : Policy) (past : Log) (h : H) : Nat → H
  | 0 => h
  | n+1 =>
    let seen := port h :: past
    finish π seen (inject h (π seen)) n

theorem final_read (π : Policy) (past : Log) (h : H) (n : Nat) :
    ∃ before, record π past h n = before ++ [port (finish π past h n)] := by
  induction n generalizing past h with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨before,eq⟩ := ih (port h :: past) (inject h (π (port h :: past)))
    exact ⟨port h :: before, by rw [record, finish, eq]; rfl⟩

/-- A successful response can erase evidence of how long it took.
The endpoint is physically indistinguishable from every other zero. -/
theorem distance (past : Log) (h : H) (n : Nat) :
    (outside (finish oppose past h n)).natAbs = (outside h).natAbs - n := by
  induction n generalizing h past with
  | zero => rfl
  | succ n ih =>
    rw [finish, ih, inject_outside, read_outside]
    generalize outside h = x
    unfold sign
    split
    · change (-(x + -1)).natAbs - n = _
      omega
    · split
      · change (-(x + 1)).natAbs - n = _
        omega
      · change (-(x + 0)).natAbs - n = _
        omega

/-- The new question may use any earlier deadline j. The writer sees
the entire record but does not know j. The decoder sees only the mark,
the final physical balance and j. -/
def Retains {M : Type} (n : Nat) (write : Log → M) : Prop :=
  ∃ read : M → Int → Fin (n+1) → Prop, ∀ (h : H) (j : Fin (n+1)),
    read (write (record oppose [] h n)) (outside (finish oppose [] h n)) j ↔
      canSettle h j.val

/-- Record the first silent time, capped at n. If silence never came,
the final port will still be active. -/
def mark (n : Nat) (r : Log) : Fin (n+1) :=
  ⟨min (decode r).natAbs n, by omega⟩

theorem enough (n : Nat) : Retains n (mark n) := by
  refine ⟨fun m x j => x.natAbs = 0 ∧ m.val ≤ j.val, ?_⟩
  intro h j
  simp only [mark, recover, distance, settle_iff]
  unfold clip
  repeat' first | omega | split

/-- At least n+1 different marks must actually occur, even among
histories whose endpoints have become physically indistinguishable. -/
theorem needed {M : Type} {n : Nat} {write : Log → M} (e : Retains n write) :
    ∃ trace : Fin (n+1) → H,
      (∀ i, outside (finish oppose [] (trace i) n) = 0) ∧
      ∀ i j, write (record oppose [] (trace i) n) =
        write (record oppose [] (trace j) n) → i = j := by
  obtain ⟨read, valid⟩ := e
  have existsTrace (i : Fin (n+1)) : ∃ h, outside h = i.val := by
    obtain ⟨h,v,w⟩ := realizable i.val false
    exact ⟨h,by simp [outside,v,w]⟩
  let trace := fun i => Classical.choose (existsTrace i)
  have start (i) : outside (trace i) = i.val := Classical.choose_spec (existsTrace i)
  have endAt (i) : outside (finish oppose [] (trace i) n) = 0 := by
    have d := distance [] (trace i) n
    rw [start] at d
    omega
  refine ⟨trace,endAt,?_⟩
  intro i j eq
  have same (k : Fin (n+1)) : canSettle (trace i) k.val ↔ canSettle (trace j) k.val := by
    rw [← valid, ← valid, eq, endAt, endAt]
  have a := same i
  have b := same j
  simp only [settle_iff,start] at a b
  omega

/-- If a particular deadline is fixed in advance, a single bit
answers it. No retained copy of the full transcript is required. -/
theorem early_question (n : Nat) (j : Fin (n+1)) :
    ∃ write : Log → Bool, ∀ h, write (record oppose [] h n) = true ↔ canSettle h j.val := by
  refine ⟨fun l => decide ((decode l).natAbs ≤ j.val), fun h => ?_⟩
  simp only [decide_eq_true_eq, recover, settle_iff]
  unfold clip
  repeat' first | omega | split

/-- After the record is gone, feed one event back through the same
ports. Reopen a silent process if it missed the requested deadline.
The protocol supplies the comparison, never the answer. -/
def consult {n : Nat} (m j : Fin (n+1)) (p : Option Bool) : Event :=
  if p = none ∧ j.val < m.val then single true else quiet

theorem consults (n : Nat) (h : H) (j : Fin (n+1)) :
    let x := finish oppose [] h n
    let m := mark n (record oppose [] h n)
    port (inject x (consult m j (port x))) = none ↔ canSettle h j.val := by
  have run (x : H) (m : Fin (n+1)) :
      port (inject x (consult m j (port x))) = none ↔
        (outside x).natAbs = 0 ∧ m.val ≤ j.val := by
    rw [read_outside, sign_none, inject_outside]
    unfold consult
    simp only [read_outside, sign_none]
    split
    · change -(outside x + 1) = 0 ↔ _
      omega
    · change -(outside x + 0) = 0 ↔ _
      omega
  simp only [run, distance, mark, recover, settle_iff]
  unfold clip
  repeat' first | omega | split

end Organizing.Ports.Future
