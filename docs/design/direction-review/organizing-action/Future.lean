import Outside

/-! Each round reads a port and sends one event back. With n rounds
left there are n+1 readings, including the final one. The policy can
use the whole record. Histories in a prior list have equal weight,
with repetitions allowed. Compare lists at a common denominator. -/

set_option autoImplicit false
namespace Organizing.Ports.Future

abbrev Log := List (Option Bool)
abbrev Policy := Log → Event

/-- A policy receives the past newest first. Output is chronological. -/
def record (π : Policy) (past : Log) (h : H) : Nat → Log
  | 0 => [port h]
  | n+1 =>
    let seen := port h :: past
    port h :: record π seen (inject h (π seen)) n

def clip (n : Nat) (z : Int) : Int :=
  if z > n then (n : Int) + 1 else if z < -(n : Int) then -(n : Int) - 1 else z

private theorem bounded (e : Event) : -1 ≤ value e ∧ value e ≤ 1 := by
  obtain ⟨a,b⟩ := e
  cases a <;> cases b <;> decide

private theorem read_clip (n : Nat) (x : Int) : sign (clip n x) = sign x := by
  unfold sign clip
  repeat' first | rfl | omega | split

private theorem next_clip (n : Nat) (x : Int) (a : Event) :
    clip n (-(clip (n+1) x + value a)) = clip n (-(x + value a)) := by
  have := bounded a
  unfold clip
  repeat' first | omega | split

/-- Compute the same record from the truncated integer, reducing
the remaining horizon after each return. -/
def replay (π : Policy) (past : Log) (x : Int) : Nat → Log
  | 0 => [sign x]
  | n+1 =>
    let seen := sign x :: past
    sign x :: replay π seen (clip n (-(x + value (π seen)))) n

theorem replay_eq (π : Policy) (past : Log) (h : H) (n : Nat) :
    replay π past (clip n (outside h)) n = record π past h n := by
  induction n generalizing past h with
  | zero => rw [replay, record, read_clip, read_outside]
  | succ n ih =>
    rw [replay, record, read_clip, read_outside, next_clip, ← inject_outside, ih]

/-- Oppose the observed port. On silence return a zero event. -/
def oppose : Policy
  | some p :: _ => single (!p)
  | _ => quiet

/-- Reconstruct the initial balance up to the two tails. The sign
flips at each step because an event reverses the wiring. -/
def decode : Log → Int
  | some true :: rest => 1 - decode rest
  | some false :: rest => -1 - decode rest
  | none :: _ => 0
  | [] => 0

theorem recover (past : Log) (h : H) (n : Nat) :
    decode (record oppose past h n) = clip n (outside h) := by
  induction n generalizing h past with
  | zero =>
    rw [record,read_outside]
    unfold sign clip
    repeat' first | omega | split | rw [decode]
  | succ n ih =>
    rw [record, read_outside]
    unfold sign
    split
    · rw [decode, ih, inject_outside]
      change 1 - clip n (-(outside h + -1)) = _
      unfold clip
      repeat' first | omega | split
    · split
      · rw [decode, ih, inject_outside]
        change -1 - clip n (-(outside h + 1)) = _
        unfold clip
        repeat' first | omega | split
      · rw [decode]
        unfold clip
        repeat' first | omega | split

def logs (π : Policy) (n : Nat) (xs : List H) :=
  xs.map fun h => record π [] h n

def state (n : Nat) (xs : List H) :=
  xs.map fun h => clip n (outside h)

theorem decode_law (n : Nat) (xs : List H) :
    (logs oppose n xs).map decode = state n xs := by
  simp [logs, state, List.map_map, Function.comp_def, recover]

/-- One policy suffices to extract the exact statistic needed for all
finite adaptive experiments at the same horizon. Equality of lists up
to permutation is equality of counts at every possible reading. -/
theorem predictive_law (n : Nat) (xs ys : List H) :
    (∀ π, (logs π n xs).Perm (logs π n ys)) ↔ (state n xs).Perm (state n ys) := by
  constructor
  · intro all
    simpa only [decode_law] using (all oppose).map decode
  · intro p π
    simpa only [state, logs, List.map_map, Function.comp_def, replay_eq] using
      p.map (fun z => replay π [] z n)

def reinforce : Policy
  | some p :: _ => single p
  | _ => quiet

private theorem reinforced (h : H) (past : Log) :
    port (inject h (reinforce (port h :: past))) = (port h).map (!·) := by
  rw [read_outside, inject_outside, read_outside h]
  unfold sign
  by_cases pos : 0 < outside h
  · rw [if_pos pos]
    change (if 0 < -(outside h + 1) then _ else if -(outside h + 1) < 0 then _ else _) = _
    rw [if_neg (by omega), if_pos (by omega)]
    rfl
  · rw [if_neg pos]
    split
    · change (if 0 < -(outside h + -1) then _ else if -(outside h + -1) < 0 then _ else _) = _
      rw [if_pos (by omega)]
      rfl
    · change (if 0 < -(outside h + 0) then _ else if -(outside h + 0) < 0 then _ else _) = _
      rw [if_neg (by omega), if_neg (by omega)]
      rfl

/-- A different return law retains only the initial sign in the
entire record, even with arbitrarily many readings. -/
theorem reinforcement (past : Log) {h k : H} (e : port h = port k) (n : Nat) :
    record reinforce past h n = record reinforce past k n := by
  induction n generalizing h k past with
  | zero => simp [record, e]
  | succ n ih =>
    rw [record, record, e]
    congr 1
    apply ih
    rw [← e, reinforced, e, reinforced]

/-- Could any such process reach silence by k returns? Define the
question by the actual port readings, without a label in the input. -/
def canSettle (h : H) (k : Nat) : Prop :=
  ∃ π, none ∈ record π [] h k

private theorem necessary (π : Policy) (past : Log) (h : H) (k : Nat)
    (done : none ∈ record π past h k) : -(k : Int) ≤ outside h ∧ outside h ≤ k := by
  induction k generalizing h past with
  | zero =>
    rw [record, List.mem_singleton] at done
    have := (sign_none _).mp ((read_outside h).symm.trans done.symm)
    omega
  | succ k ih =>
    rw [record, List.mem_cons] at done
    rcases done with now | later
    · have := (sign_none _).mp ((read_outside h).symm.trans now.symm)
      omega
    · have step := ih _ _ later
      rw [inject_outside] at step
      have := bounded (π (port h :: past))
      omega

private theorem sufficient (past : Log) (h : H) (k : Nat)
    (e : -(k : Int) ≤ outside h ∧ outside h ≤ k) :
    none ∈ record oppose past h k := by
  induction k generalizing h past with
  | zero => simp [record, show port h = none from
      (read_outside h).trans ((sign_none _).mpr (by omega))]
  | succ k ih =>
    rw [record, List.mem_cons]
    by_cases z : outside h = 0
    · exact .inl ((read_outside h).trans ((sign_none _).mpr z)).symm
    right
    apply ih
    rw [inject_outside, read_outside]
    by_cases pos : 0 < outside h
    · rw [show sign (outside h) = some true from if_pos pos]
      change -(k : Int) ≤ -(outside h + -1) ∧ -(outside h + -1) ≤ k
      omega
    · rw [show sign (outside h) = some false by simp [sign, pos, show outside h < 0 by omega]]
      change -(k : Int) ≤ -(outside h + 1) ∧ -(outside h + 1) ≤ k
      omega

theorem settle_iff (h : H) (k : Nat) :
    canSettle h k ↔ -(k : Int) ≤ outside h ∧ outside h ≤ k :=
  ⟨fun ⟨π,done⟩ => necessary π [] h k done, fun e => ⟨oppose,sufficient [] h k e⟩⟩

private theorem realize (x : Int) : ∃ h, outside h = x := by
  obtain ⟨h,v,w⟩ := realizable x false
  exact ⟨h,by simp [outside, v, w]⟩

/-- Exact deadline. A single policy and decision rule must answer
for every initial history. A spare return cannot be guaranteed. -/
theorem deadline (k n : Nat) :
    (∃ (π : Policy) (judge : Log → Prop), ∀ h,
      judge (record π [] h n) ↔ canSettle h k) ↔ k ≤ n := by
  constructor
  · rintro ⟨π,judge,valid⟩
    apply Classical.byContradiction
    intro lt
    obtain ⟨h,x⟩ := realize k
    obtain ⟨g,y⟩ := realize ((k : Int) + 1)
    have eq : clip n (outside h) = clip n (outside g) := by
      rw [x,y]
      unfold clip
      rw [if_pos (by omega), if_pos (by omega)]
    have ok := (valid h).mpr ((settle_iff ..).mpr (by omega))
    rw [← replay_eq, eq, replay_eq, valid, settle_iff] at ok
    omega
  · intro le
    refine ⟨oppose, fun l => -(k : Int) ≤ decode l ∧ decode l ≤ k, fun h => ?_⟩
    simp only [recover, settle_iff]
    unfold clip
    repeat' first | omega | split

end Organizing.Ports.Future
