import Prompt

/-! Finished writing quietly spends the second mark. The first mark
remains. Who must do what before the next use? -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

theorem memory (xs : List Bool) (p : Marks) (off : port p.2 = none) (b : Bool)
    (seen : listen (port p.1) xs = some b) :
    port (xs.foldl catchPulse p).1 = some b := by
  induction xs generalizing p with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.foldl_cons,catchPulse,if_pos off]
    rw [listen] at seen
    split
    next eq =>
      rw [if_pos eq] at seen
      rw [stays _ (by dsimp; rw [(first_mark _ _ off).1]; simp)]
      exact eq.trans seen
    next ne =>
      rw [if_neg ne] at seen
      exact ih _ off (by rw [put_mark _ _ ne]; exact seen)

theorem unit_memory (xs : List Bool) (p : Marks) (small : size p.1 ≤ 1) :
    size (xs.foldl catchPulse p).1 ≤ 1 := by
  induction xs generalizing p with
  | nil => exact small
  | cons b xs ih =>
    rw [List.foldl_cons]
    apply ih
    rw [catchPulse]
    split
    · split
      · exact small
      · change size (put _ _) ≤ 1
        rw [put]
        split
        next zero => rw [(first_mark _ _ zero).2]; exact Nat.le_refl _
        next => rw [(turn _).1]; exact small
    · exact small

variable {w : Work}

theorem retained_after (q : Window w) (i : Nat) (d : H) (enough : 2 ≤ count w) :
    port (useNow q i d empty).2.1 = some (wire d) ∧ size (useNow q i d empty).2.1 = 1 := by
  rw [useNow,together_eq,no_clock]
  let xs := (path q i d).filterMap id
  change port (xs.foldl catchPulse empty).1 = _ ∧ size (xs.foldl catchPulse empty).1 = 1
  have a := memory xs empty rfl (wire d) (determined enough q i d)
  have s := unit_memory xs empty (by decide)
  have nz : size (xs.foldl catchPulse empty).1 ≠ 0 := mt (silent _).mpr (by rw [a]; simp)
  exact ⟨a,by omega⟩

theorem encounter (q : Window w) (i : Nat) (d : H) (p : Marks) (b : Bool)
    (off : port p.2 = none)
    (seen : listen (port p.1) ((path q i d).filterMap id) = some b) :
    size (useNow q i d p).1.ear = if b = wire d then 0 else 2 := by
  let t := ((path q i d).filterMap id).foldl catchPulse p
  have job := work_from_mark w t b (triggered _ _ _ off seen)
  rw [useNow,together_eq,no_clock]
  change size (together w (q.resume i d) d (growLast w t)).ear = _
  rw [first_use w _ (q.resumed i d).1 d _ job.2.1,job.1]
  cases b <;> cases wire d <;> rfl

theorem premature (q : Window w) (i : Nat) (d : H) (p : Marks) (b : Bool)
    (off : port p.2 = none) (stale : port p.1 = some b) (old : port q.desk.ear = some b) :
    size (useNow q i d p).1.ear = if b = wire d then 0 else 2 := by
  obtain ⟨xs,e⟩ : ∃ xs, q.heard i d = port q.desk.ear :: xs := by
    rw [Window.heard]
    cases q.early i <;> exact ⟨_,rfl⟩
  apply encounter _ _ _ _ _ off
  rw [path,e,old,stale]
  simp [listen]

/-- Apply this directly to the output of joint and retained_after.
Interpose one mismatched round with the writer disconnected. -/
theorem disturbed (old : Window w) (p : Marks) (b : Bool) (e : H) (enough : 2 ≤ count w)
    (quiet : outside old.desk.ear = 0) (off : port p.2 = none)
    (kept : port p.1 = some b ∧ size p.1 = 1) :
    let changed := unserved old (!b) b
    Finished w old.desk.extra (useNow old 0 e p) ∧
    size (useNow changed 0 e p).1.ear = (if b = wire e then 0 else 2) ∧
    Finished w changed.desk.extra (useNow changed 0 e (spend p.1,p.2)) := by
  let changed := unserved old (!b) b
  have same : port changed.desk.ear = some b := by
    rw [read_outside,pending,quiet]; cases b <;> rfl
  refine ⟨next_visit old 0 e p off quiet,premature changed 0 e p b off kept.1 same,?_⟩
  have blank : port (spend p.1) = none := by rw [silent,spend_size,kept.2]
  have seen : listen (port (spend p.1)) ((path changed 0 e).filterMap id) = some (wire e) := by
    rw [blank]; exact determined enough changed 0 e
  exact use_mark changed 0 e (spend p.1,p.2) off seen

end Organizing.Ports.Drafts.Feedback.Arrival
