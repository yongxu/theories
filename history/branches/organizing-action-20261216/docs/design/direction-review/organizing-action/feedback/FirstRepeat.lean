import ClearingLimit
import UseAgain

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! A matching construction. Probe r places on one side and
retrace the way back if none answered. Every silence found there
is followed by the same movement again. -/

def scout (b : Bool) (q : Plan) : Nat → Plan
  | 0 => q
  | r+1 => .put b (.ask (line [b]) (scout (!b) (.put b q) r))

theorem scout_found (h : H) (b : Bool) (q : Plan) (r i : Nat)
    (on : port h = some (!b)) (amount : size h = i+1) (close : i < r) :
    run h (scout b q r) = twiceLast b i := by
  induction r generalizing h b q i with
  | zero => omega
  | succ r ih =>
    obtain ⟨less,next⟩ := into _ _ on
    rw [scout,run,run]
    cases i with
    | zero => rw [if_pos ((silent _).mpr (by omega)),run_line]; rfl
    | succ i =>
      have live : port (hit h b) ≠ none := by rw [Ne,silent]; omega
      rw [if_neg live,ih _ _ _ i (by rw [Bool.not_not,next live]) (by omega) (by omega),twiceLast]

theorem scout_missed (h : H) (b : Bool) (q : Plan) (r : Nat)
    (no : none ∉ path h (alternate b r)) :
    run h (scout b q r) = reflect r b ++ run h q ∧
    cost h (scout b q r) = r + cost h q := by
  induction r generalizing h b q with
  | zero => exact ⟨rfl,(Nat.zero_add _).symm⟩
  | succ r ih =>
    rw [alternate,path_cons] at no
    have later : none ∉ path (hit h b) (alternate (!b) r) := fun y => no (List.mem_cons_of_mem _ y)
    have live : port (hit h b) ≠ none := by
      intro z
      apply later
      have first := head (hit h b) (alternate (!b) r)
      rw [z] at first
      exact List.mem_of_mem_head? first
    obtain ⟨word,paid⟩ := ih _ _ (.put b q) later
    have eq : outside (hit (hit h b) b) = outside h := OneLook.double h b
    have step : reflect (r+1) b = b::(reflect r (!b) ++ [b]) := by
      rw [reflect,alternate,List.reverse_cons,List.cons_append,reflect,List.append_assoc]
    rw [scout,run,run,cost,cost,if_neg live,if_neg live,word,paid,run,cost,
      (same_plan eq _).1,(same_plan eq _).2,step,List.cons_append,List.append_assoc]
    exact ⟨rfl,by omega⟩

theorem scout_finishes (b : Bool) (q : Plan) (r : Nat) (ok : ∀ h, EndsMoving h q) :
    ∀ h, EndsMoving h (scout b q r) := by
  induction r generalizing b q with
  | zero => exact ok
  | succ r ih =>
    intro h
    apply ends_put; apply ends_ask
    · exact ⟨[],b,rfl⟩
    · exact ih _ _ (fun g => ends_put _ _ _ (ok _)) _

theorem scout_bill (h : H) (b : Bool) (q : Plan) (r j : Nat)
    (cheap : ∀ g, cost g q ≤ j) : cost h (scout b q r) ≤ r+j := by
  induction r generalizing h b q with
  | zero => rw [scout,Nat.zero_add]; exact cheap _
  | succ r ih =>
    have later := ih (hit h b) (!b) (.put b q) (fun g => cheap (hit g b))
    rw [scout,cost,cost,cost_line]
    split <;> omega

/-! A trip without silence contributes a predictable number
of live signs, while the next search begins at the old value. -/

theorem more_alternating (b : Bool) (r i : Nat) :
    alternate b (2*r) ++ alternate b i = alternate b (2*r+i) := by
  induction r with
  | zero => rw [Nat.mul_zero,Nat.zero_add]; rfl
  | succ r ih =>
    rw [show 2*(r+1)+i=2*r+i+2 by omega,Nat.mul_succ,alternate,alternate,Bool.not_not,
      List.cons_append,List.cons_append,ih]
    rw [alternate,alternate,Bool.not_not]

theorem more_repeating (b : Bool) (r i : Nat) :
    alternate b (2*r) ++ twiceLast b i = twiceLast b (2*r+i) := by
  induction r with
  | zero => rw [Nat.mul_zero,Nat.zero_add]; rfl
  | succ r ih =>
    rw [show 2*(r+1)+i=2*r+i+2 by omega,Nat.mul_succ,alternate,alternate,Bool.not_not,
      List.cons_append,List.cons_append,ih]
    rw [twiceLast,twiceLast,Bool.not_not]

theorem through (h : H) (s : Bool) (xs : List Bool)
    (on : port h = some s) (no : none ∉ path h xs) :
    voices h xs = alternate s (xs.length+1) := by
  have len := (entire h xs).mpr no
  obtain ⟨rest,first⟩ := starts_live _ _ on xs
  obtain ⟨u,eq⟩ := plain_prefix _ _ (Nat.le_of_eq (len.trans (length_out _ _).symm))
    (alternating _ _ no) (alternating_waits s (xs.length+1)) (by rw [first]; rfl)
  have lengths := congrArg List.length eq
  rw [List.length_append,len,length_out] at lengths
  rw [List.eq_nil_of_length_eq_zero (show u.length = 0 by omega),List.append_nil] at eq
  exact eq.symm

theorem retraced (h : H) (s b : Bool) (r : Nat) (xs : List Bool)
    (on : port h = some s) (no : none ∉ path h (alternate b r)) :
    voices h (reflect r b ++ xs) = alternate s (2*r) ++ voices h xs ∧
    outside (walk h (reflect r b ++ xs)) = outside (walk h xs) := by
  have live : none ∉ path h (reflect r b) := by
    rw [reflect,path_append,reverse_path h _ _ rfl,List.mem_append,List.mem_reverse]
    exact fun bad => bad.elim (fun x => no (List.mem_append_left _ x)) no
  obtain ⟨len,eq⟩ := returns r b h
  have all := through _ _ _ on live
  rw [len,← more_alternating,voices,path,List.filterMap_append,read_outside,eq,← read_outside,on] at all
  have start : (front h (reflect r b)).filterMap id = alternate s (2*r) :=
    List.append_cancel_right (bs:=[s]) all
  rw [voices,path_append,List.filterMap_append,start,eq_path eq,walk_append,eq_walk eq]
  exact ⟨rfl,rfl⟩

theorem final_port (h : H) (xs : List Bool) (live : port (walk h xs) ≠ none) :
    (voices h xs).getLast? = port (walk h xs) := by
  obtain ⟨s,on⟩ := Option.ne_none_iff_exists'.mp live
  rw [voices,path,List.filterMap_append,on]
  change (_ ++ [s]).getLast? = _
  simp

/-! The writer acts on a first repeated sign, or on a specified
number of live signs if there was no repeat. Either way it knows the
remaining distance and direction from the record alone. -/

def emptying (seen : List Bool) (r : Nat) := alternate (!(seen.getLast?.getD false)) r

def readSweep (m limit debt : Nat) (other : Bool → Bool) : Writer := fun xs =>
  let s := xs.head?.getD false
  if listen none xs = none then
    if xs.length = limit then some (other s,emptying xs debt) else none
  else some ((if xs.length ≤ m then !s else s),emptying xs 1)

def clearNow (m : Nat) := readSweep m (3*m) (2*m-1) (!·)

theorem emptying_right (h : H) (xs : List Bool) (r : Nat)
    (amount : size (walk h xs) = r) (pos : 0 < r) :
    port (walk h xs) ≠ none ∧ EmptyAt h xs (emptying (voices h xs) r) := by
  have live : port (walk h xs) ≠ none := by rw [Ne,silent,amount]; omega
  refine ⟨live,?_⟩
  rw [EmptyAt,walk_append,emptying,final_port _ _ live]
  have signEq : (!(port (walk h xs)).getD false) = decide (outside (walk h xs) < 0) := by
    rw [read_outside]
    unfold size at amount
    unfold sign
    split <;> try split
    all_goals simp <;> omega
  rw [signEq,← amount]
  exact to_zero _

section
variable {m limit debt : Nat} {other : Bool → Bool}

theorem early_wait (xs ys : List Bool) (plain : listen none (xs++ys) = none)
    (short : xs.length < limit) : readSweep m limit debt other xs = none := by
  have no : listen none xs = none := by
    cases eq : listen none xs with
    | none => rfl
    | some r =>
      have bad := latch none _ ys r eq
      rw [plain] at bad; contradiction
  simp [readSweep,no,Nat.ne_of_lt short]

theorem final_repeat (s : Bool) (i : Nat) (room : i+2 ≤ limit) :
    Fires (readSweep m limit debt other) (twiceLast s i)
      ((if i+2 ≤ m then !s else s),emptying (twiceLast s i) 1) := by
  obtain ⟨late,c,split⟩ := repeated_at_end s i
  have first : (twiceLast s i).head? = some s := by cases i <;> rfl
  refine ⟨by simp [readSweep,late,(last_size s i).1,first],?_⟩
  intro u a v eq
  have len := (last_size s i).1
  rw [eq,List.length_append,List.length_cons] at len
  have initial : u = (alternate s (i+1)).take u.length := by
    have same := congrArg (List.take u.length) (eq.symm.trans split)
    rwa [List.take_append_length,List.take_append_of_le_length (by rw [length_out]; omega)] at same
  apply early_wait _ ((alternate s (i+1)).drop u.length) _ (by omega)
  conv => lhs; rhs; lhs; rw [initial]
  rw [List.take_append_drop,alternating_waits]

theorem final_plain (s : Bool) (pos : 0 < limit) :
    Fires (readSweep m limit debt other) (alternate s limit) (other s,emptying (alternate s limit) debt) := by
  have first : (alternate s limit).head? = some s := by
    rw [show limit = (limit-1)+1 by omega]; rfl
  refine ⟨by simp [readSweep,alternating_waits,length_out,first],?_⟩
  intro u a v eq
  have no := alternating_waits s limit
  have len := length_out s limit
  rw [eq] at no
  rw [eq,List.length_append,List.length_cons] at len
  exact early_wait _ _ no (by omega)

end

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
