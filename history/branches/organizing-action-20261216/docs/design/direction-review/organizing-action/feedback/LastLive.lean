import Reclaim

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! Emit an alternating prefix and one doubled sign. A listener
taking over here can finish by reversing the alternating prefix.
The same delivery ends in two different observable ways. -/

def twiceLast (b : Bool) : Nat → List Bool
  | 0 => [b,b]
  | i+1 => b :: twiceLast (!b) i

def home (b : Bool) (i : Nat) := (alternate b i).reverse

theorem last_size (b : Bool) (i : Nat) :
    (twiceLast b i).length = i+2 ∧ (home b i).length = i := by
  refine ⟨?_,by rw [home,List.length_reverse,length_out]⟩
  induction i generalizing b with
  | zero => rfl
  | succ i ih => rw [twiceLast,List.length_cons,ih]

theorem back_home (b : Bool) (i : Nat) (h : H) :
    BackAt h (twiceLast b i) (home b i) := by
  induction i generalizing b h with
  | zero => exact OneLook.double h b
  | succ i ih =>
    have ret := ih (!b) (hit h b)
    unfold BackAt home at ret ⊢
    rw [twiceLast,alternate,List.reverse_cons,List.cons_append,walk_cons,← List.append_assoc,
      walk_append,eq_walk ret,walk_cons]
    exact OneLook.double _ _

theorem forward (b : Bool) (i : Nat) (h : H) (on : port h = some b) :
    voices h (twiceLast b i) = alternate b (i+3) ∧
    port (walk h (twiceLast b i)) ≠ none := by
  induction i generalizing b h with
  | zero =>
    have same : port (hit (hit h b) b) = some b := by
      rw [read_outside,OneLook.double,← read_outside,on]
    refine ⟨?_,by change port (hit (hit h b) b) ≠ none; simp [same]⟩
    change [port h,port (hit h b),port (hit (hit h b) b)].filterMap id = _
    rw [on,away h b on,same]
    cases b <;> rfl
  | succ i ih =>
    obtain ⟨seen,live⟩ := ih (!b) _ (away h b on)
    rw [twiceLast,voice_cons,on,walk_cons,alternate]
    exact ⟨congrArg (b :: ·) seen,live⟩

theorem turn_back (b : Bool) (i : Nat) (h : H) (on : port h = some (!b))
    (dist : size h = i+1) :
    voices h (twiceLast b i) = twiceLast (!b) i ∧ port (walk h (twiceLast b i)) ≠ none := by
  induction i generalizing b h with
  | zero =>
    have z : port (hit h b) = none := (silent _).mpr (by
      have t := (into _ _ on).1; omega)
    have last : port (hit (hit h b) b) = some (!b) := by
      rw [read_outside,OneLook.double,← read_outside,on]
    refine ⟨?_,by change port (hit (hit h b) b) ≠ none; simp [last]⟩
    change [port h,port (hit h b),port (hit (hit h b) b)].filterMap id = _
    rw [on,z,last]; rfl
  | succ i ih =>
    obtain ⟨count,flip⟩ := into _ _ on
    have next := flip (by rw [Ne,silent]; omega)
    obtain ⟨seen,live⟩ := ih (!b) (hit h b) (by rw [Bool.not_not,next]) (by omega)
    rw [twiceLast,voice_cons,on,walk_cons,twiceLast]
    exact ⟨congrArg ((!b) :: ·) seen,live⟩

/-! The writer can count signs, never elapsed ticks. A repeat
at the very start is ambiguous about the remaining work, so
the writer waits for one more live sign in that case. -/

def takeNow (m : Nat) : Writer := fun xs =>
  let first := xs.head?.getD false
  if listen none xs = none then
    if xs.length = m+2 then some (first,home first (m-1)) else none
  else if xs.length ≤ 2 then none
  else if listen none (xs.take 2) = none then some (!first,home (!first) (xs.length-2))
  else if xs[2]? = some first then some (!first,[]) else some (!first,[first,!first])

theorem alternating_waits (b : Bool) (i : Nat) :
    listen none (alternate b i) = none := by
  induction i generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [alternate,head_repeat]
    refine ⟨?_,ih _⟩
    cases i <;> cases b <;> simp [alternate]

theorem wait_short (m : Nat) (xs ys : List Bool)
    (no : listen none (xs++ys) = none) (short : xs.length < m+2) :
    takeNow m xs = none := by
  have early : listen none xs = none := by
    cases e : listen none xs with
    | none => rfl
    | some r =>
      have bad := latch none _ ys r e
      rw [no] at bad; contradiction
  unfold takeNow
  simp only [early,if_true,if_neg (Nat.ne_of_lt short)]

theorem waits_for_last (b : Bool) (m : Nat) :
    Fires (takeNow m) (alternate b (m+2)) (b,home b (m-1)) := by
  have no := alternating_waits b (m+2)
  have len := length_out b (m+2)
  refine ⟨?_,?_⟩
  · simp only [takeNow,no,len,if_true]; rfl
  · intro u a v eq
    rw [eq,List.length_append,List.length_cons] at len
    rw [eq] at no
    exact wait_short _ _ _ no (by omega)

theorem repeated_at_end (b : Bool) (i : Nat) :
    listen none (twiceLast b i) ≠ none ∧
      ∃ c, twiceLast b i = alternate b (i+1) ++ [c] := by
  induction i generalizing b with
  | zero => exact ⟨by rw [twiceLast,doubled]; simp,b,rfl⟩
  | succ i ih =>
    obtain ⟨late,c,eq⟩ := ih (!b)
    refine ⟨?_,c,by rw [twiceLast,eq]; rfl⟩
    rw [twiceLast,Ne,head_repeat]
    exact fun bad => late bad.2

theorem takes_repeat (b : Bool) (i m : Nat) (pos : 0 < i) (le : i+1 ≤ m) :
    Fires (takeNow m) (twiceLast b i) (!b,home (!b) i) := by
  obtain ⟨late,c,split⟩ := repeated_at_end b i
  refine ⟨?_,?_⟩
  · have two : listen none ((twiceLast b i).take 2) = none := by
      rw [split,List.take_append_of_le_length (by rw [length_out]; omega)]
      have no := alternating_waits b (i+1)
      cases h : listen none ((alternate b (i+1)).take 2) with
      | none => rfl
      | some a =>
        have impossible := latch none _ ((alternate b (i+1)).drop 2) a h
        rw [List.take_append_drop,no] at impossible; contradiction
    have first : (twiceLast b i).head? = some b := by cases i <;> rfl
    simp only [takeNow,if_neg late,(last_size b i).1,if_neg (by omega : ¬ i+2 ≤ 2),two,
      if_true,first,Option.getD_some,Nat.add_sub_cancel]
  · intro u a v eq
    have len := (last_size b i).1
    rw [eq,List.length_append,List.length_cons] at len
    have initial : u = (alternate b (i+1)).take u.length := by
      have same := congrArg (List.take u.length) (eq.symm.trans split)
      rwa [List.take_append_length,List.take_append_of_le_length (by rw [length_out]; omega)] at same
    have short : u.length < m+2 := by omega
    apply wait_short _ _ ((alternate b (i+1)).drop u.length) _ short
    conv => lhs; rhs; lhs; rw [initial]
    rw [List.take_append_drop,alternating_waits]

/-! The first two live signs can specify the message and still
leave the work ambiguous. One more live sign can authorize the
same completion at two different starting balances. -/

def nearWord (b : Bool) : List Bool := [b,b,b,!b]

theorem before_three (m : Nat) (b c : Bool) :
    ∀ u a v, [b,b,c] = u++a::v → takeNow m u = none := by
  intro u a v eq
  have len := congrArg List.length eq
  simp only [List.length_cons,List.length_nil,List.length_append] at len
  cases u with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => simp [takeNow,listen]
    | cons y ys =>
      rw [List.length_cons,List.length_cons] at len
      have empty := List.eq_nil_of_length_eq_zero (show ys.length = 0 by omega)
      subst ys
      simp only [List.cons_append,List.cons.injEq] at eq
      rw [← eq.1,← eq.2.1]
      cases b <;> rfl

theorem three (m : Nat) (b : Bool) :
    Fires (takeNow m) [!b,!b,b] (b,[!b,b]) ∧ Fires (takeNow m) [!b,!b,!b] (b,[]) := by
  exact ⟨⟨by cases b <;> rfl,before_three m _ _⟩,
    ⟨by cases b <;> rfl,before_three m _ _⟩⟩

theorem near_record (h : H) (b : Bool) (on : outside h = 0 ∨ outside h = -unit b) :
    voices h (nearWord b) = [!b,!b,b] ∧ port (walk h (nearWord b)) ≠ none := by
  rw [voices,read_outside]
  rcases on with zero|one
  · have eq : outside h = outside [] := zero
    rw [eq_path eq,eq_walk eq]
    cases b <;> decide
  · have eq : outside h = outside (mark (!b)) := by rw [one]; cases b <;> rfl
    rw [eq_path eq,eq_walk eq]
    cases b <;> decide

theorem near_finish (h : H) (b : Bool) : BackAt h (nearWord b) [!b,b] :=
  everywhere (h:=[]) (by cases b <;> rfl) h

theorem near_take (h : H) (b : Bool) (m : Nat)
    (on : outside h = 0 ∨ outside h = -unit b) :
    Takes (takeNow m) h b (nearWord b) (max 4 (m+1)) (max 6 (2*m)) := by
  obtain ⟨seen,live⟩ := near_record h b on
  exact ⟨Nat.le_max_left ..,live,[!b,b],by rw [seen]; exact (three m b).1,
    near_finish _ _,Nat.le_max_left ..⟩

/-- Two different histories have already met at the receiver, but
restoring the start still asks two different things of it. -/
theorem same_now (b : Bool) :
    voices [] [b,b,b] = [!b,!b] ∧ voices (mark (!b)) [b,b] = [!b,!b] ∧
    outside (walk [] [b,b,b]) = outside (walk (mark (!b)) [b,b]) ∧
    ¬ ∃ u, BackAt [] [b,b,b] u ∧ BackAt (mark (!b)) [b,b] u := by
  rw [shared_finish]; cases b <;> decide

theorem later (b : Bool) :
    voices [] (nearWord b) = voices (mark (!b)) (nearWord b) ∧
    outside (walk [] (nearWord b)) ≠ outside (walk (mark (!b)) (nearWord b)) ∧
    BackAt [] (nearWord b) [!b,b] ∧ BackAt (mark (!b)) (nearWord b) [!b,b] := by
  exact ⟨by cases b <;> decide,by cases b <;> decide,near_finish ..,near_finish ..⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
