import InheritedWork

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! Stay for one more movement. Search the first side completely.
Now the untested start is on the far side, almost cleared already. -/

def stay (m : Nat) (b : Bool) :=
  Plan.ask (line [b,b,b]) (scout b (seek (!b) (m-2)) m)

def shifted (m : Nat) := readSweep (m+1) (3*m+1) 2 id

theorem stay_cost (h : H) (m : Nat) (b : Bool) (pos : 2 ≤ m) :
    cost h (stay m b) ≤ 2*m-1 ∧ EndsMoving h (stay m b) := by
  refine ⟨?_,ends_ask _ _ _ ⟨[some b,some b],b,rfl⟩
    (scout_finishes _ _ _ (fun g => seeking_ends ..) h)⟩
  have limit := scout_bill h b (seek (!b) (m-2)) m (m-2) (fun _ => seek_cost ..)
  rw [stay,cost,cost_line]
  split <;> omega

def LeftOver (m : Nat) (h : H) (b : Bool) (xs : List Bool) :=
  xs.length ≤ 3*m ∧ port (walk h xs) ≠ none ∧
  ∃ u, Fires (shifted m) (voices h xs) (b,u) ∧
    EmptyAt h xs u ∧ xs.length + u.length ≤ 3*m+2

theorem one_left (m : Nat) (h : H) (b s : Bool) (xs : List Bool) (i : Nat)
    (len : xs.length ≤ 3*m) (seen : voices h xs = twiceLast s i)
    (room : i+2 ≤ 3*m+1) (choice : (if i+2 ≤ m+1 then !s else s) = b)
    (one : size (walk h xs) = 1) : LeftOver m h b xs := by
  obtain ⟨live,clear⟩ := emptying_right _ _ _ one (by decide)
  refine ⟨len,live,emptying (voices h xs) 1,?_,clear,?_⟩
  · rw [seen,← choice]
    exact final_repeat s i room
  · rw [emptying,length_out]; omega

theorem one_beyond (h : H) (b : Bool) (i : Nat) (on : port h = some (!b))
    (amount : size h = i+2) :
    run h (seek b i) = twiceLast b i ∧
    size (walk h (twiceLast b i)) = 2 ∧
    voices h (twiceLast b i) = alternate (!b) (i+3) := by
  induction i generalizing h b with
  | zero =>
    obtain ⟨le,step⟩ := into _ _ on
    have active := step (by rw [Ne,silent]; omega)
    have same : outside (hit (hit h b) b) = outside h := OneLook.double h b
    have again : port (hit (hit h b) b) = some (!b) := by rw [read_outside,same,← read_outside,on]
    refine ⟨run_line ..,?_,?_⟩
    · change (outside (hit (hit h b) b)).natAbs = 2
      rw [same]; exact amount
    · change [port h,port (hit h b),port (hit (hit h b) b)].filterMap id = _
      rw [on,active,again]
      cases b <;> rfl
  | succ i ih =>
    obtain ⟨le,step⟩ := into _ _ on
    have live : port (hit h b) ≠ none := by rw [Ne,silent]; omega
    obtain ⟨runEq,two,all⟩ := ih (hit h b) (!b) (by rw [Bool.not_not,step live]) (by omega)
    rw [seek,run,run,if_neg live,runEq,twiceLast,walk_cons,voice_cons,on,all]
    exact ⟨rfl,two,rfl⟩

/-! With the second search shortened by one, the largest
outstanding balance at handoff drops to two. -/

theorem past_first (h : H) (m : Nat) (b : Bool) (pos : 2 ≤ m) (sm : size h ≤ m)
    (on : port h = some b) : LeftOver m h b (run h (stay m b)) := by
  have no : none ∉ path h (alternate b m) := by rw [gap]; simp [on]
  have starts : port h = some (!!b) := by simp [on]
  rw [stay,run,on,if_neg (by simp),(scout_missed _ _ _ _ no).1]
  by_cases far : size h = m
  · obtain ⟨word,two,voicesEq⟩ := one_beyond _ _ (m-2) starts (by omega)
    rw [word]
    obtain ⟨seen,eq⟩ := retraced _ _ _ _ (twiceLast (!b) (m-2)) on no
    rw [voicesEq,Bool.not_not,more_alternating,show 2*m+(m-2+3)=3*m+1 by omega] at seen
    let xs := reflect m b ++ twiceLast (!b) (m-2)
    have short : xs.length = 3*m := by
      unfold xs; rw [List.length_append,(returns _ _ h).1,(last_size ..).1]; omega
    have amount : size (walk h xs) = 2 := by unfold xs; rw [size,eq]; exact two
    obtain ⟨live,empty⟩ := emptying_right _ _ _ amount (by decide)
    change LeftOver m h b xs
    refine ⟨Nat.le_of_eq short,live,emptying (voices h xs) 2,?_,empty,?_⟩
    · have go := final_plain (m:=m+1) (debt:=2) (other:=id) b (by omega : 0 < 3*m+1)
      rw [← seen] at go; exact go
    · rw [emptying,length_out,short]; exact Nat.le_refl _
  · let i := size h - 1
    have live : port h ≠ none := by simp [on]
    rw [Ne,silent] at live
    have amount : size h = i+1 := by unfold i; omega
    rw [search_toward _ _ _ i starts amount (by omega)]
    obtain ⟨seen,eq⟩ := retraced _ _ _ _ (twiceLast (!b) i) on no
    rw [(turn_back (!b) i h starts amount).1,Bool.not_not,more_repeating] at seen
    refine one_left m _ _ _ _ _ ?_ seen (by omega) (if_neg (by omega)) ?_
    · rw [List.length_append,(returns _ _ h).1,(last_size ..).1]; omega
    · rw [size,eq]; exact (distance_after h (!b) i).1 starts amount

theorem clear_after (m : Nat) (pos : 2 ≤ m) : ClearBy m (3*m) (3*m+2) (stay m) := by
  refine ⟨shifted m,?_⟩
  intro h sm b
  change LeftOver m h b (run h (stay m b))
  by_cases z : port h = none
  · rw [stay,run,if_pos z,run_line]
    have eq : outside h = outside [] := (sign_none _).mp (by rwa [← read_outside])
    refine one_left m h b (!b) _ 0 (by simp; omega) ?_ (by omega)
      (by rw [if_pos (by omega : 0+2 ≤ m+1),Bool.not_not]) ?_
    · rw [voices,eq_path eq]
      cases b <;> rfl
    · rw [size,eq_walk eq]; cases b <;> rfl
  by_cases same : port h = some b
  · exact past_first h m b pos sm same
  have on : port h = some (!b) := by
    rcases eq : port h with _|(_|_) <;> cases b <;> first | rfl | contradiction
  let i := size h-1
  have amount : size h = i+1 := by rw [silent] at z; unfold i; omega
  rw [stay,run,if_neg z,scout_found _ _ _ _ i on amount (by omega)]
  exact one_left m h b (!b) _ i (by rw [(last_size ..).1]; omega)
    (turn_back b i h on amount).1 (by omega) (by rw [if_pos (by omega : i+2 ≤ m+1),Bool.not_not])
    ((distance_after ..).1 on amount)

/-! Exact choices of a deadline for taking over and a deadline
for leaving the receiver empty. Test count is separate. Both
witnesses also work with at most 2m−1 silence checks. -/

def Deadlines (m k n : Nat) :=
  (3*m ≤ k+1 ∧ 5*m ≤ n+2) ∨ (3*m ≤ k ∧ 3*m+2 ≤ n)

theorem needed {m k n : Nat} {p : Bool → Plan} (pos : 2 ≤ m)
    (ok : ClearBy m k n p) (clean : NoLateTest m p) : Deadlines m k n := by
  rcases limits_together pos ok with cost|⟨early,_,late⟩
  · exact .inl ⟨clearing_limit pos ok,cost⟩
  · exact .inr ⟨early,late clean⟩

theorem more_room {m k n a t : Nat} {p : Bool → Plan}
    (ok : ClearBy m k n p) (le : k ≤ a) (room : n ≤ t) : ClearBy m a t p := by
  obtain ⟨f,use⟩ := ok
  refine ⟨f,?_⟩
  intro h sm b
  obtain ⟨early,live,u,go,back,cap⟩ := use h sm b
  exact ⟨by omega,live,u,go,back,by omega⟩

theorem enough {m k n : Nat} (pos : 2 ≤ m) (yes : Deadlines m k n) :
    ∃ p, ClearBy m k n p ∧ NoLateTest m p ∧ ∀ b, Affordable m (2*m-1) (p b) := by
  rcases yes with ⟨_,_⟩|⟨_,_⟩
  · exact ⟨_,more_room (clear_both _ pos) (by omega) (by omega),
      fun h _ b => (visit_cost h m b pos).2,fun b h _ => (visit_cost h m b pos).1⟩
  · exact ⟨_,more_room (clear_after _ pos) (by omega) (by omega),
      fun h _ b => (stay_cost h m b pos).2,fun b h _ => (stay_cost h m b pos).1⟩

theorem departure_price (m k n : Nat) (pos : 2 ≤ m) :
    (∃ p, ClearBy m k n p ∧ NoLateTest m p) ↔ Deadlines m k n := by
  refine ⟨fun ⟨_,ok,clean⟩ => needed pos ok clean,?_⟩
  intro yes
  obtain ⟨p,ok,clean,_⟩ := enough pos yes
  exact ⟨p,ok,clean⟩

/-- A bound on what any writer could have left to do,
independent of the visitor's design or its checking budget. -/
theorem inherited {m : Nat} {p : Bool → Plan} {f : Writer} {r : Nat} (pos : 2 ≤ m)
    (ok : ∀ h, size h ≤ m → ∀ b, let xs := run h (p b)
      xs.length ≤ 3*m-1 ∧ port (walk h xs) ≠ none ∧
      ∃ u, Fires f (voices h xs) (b,u) ∧ EmptyAt h xs u ∧ u.length ≤ r) : 2*m ≤ r+1 := by
  have works : ClearBy m (3*m-1) (3*m-1+r) p := by
    refine ⟨f,?_⟩
    intro h sm b
    obtain ⟨early,live,u,go,clear,short⟩ := ok h sm b
    exact ⟨early,live,u,go,clear,by omega⟩
  have full := (at_handoff_limit m _ pos).mp ⟨_,works⟩
  omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
