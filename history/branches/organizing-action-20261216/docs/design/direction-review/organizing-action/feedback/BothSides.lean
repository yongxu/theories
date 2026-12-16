import FirstRepeat

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! With initial magnitude at most m, look m-1 units along
one side, come back and explore m on the other. At most one
starting balance escapes both searches. -/

def bothSides (m : Nat) (b : Bool) :=
  Plan.ask (line [b,b,b]) (scout b (seek (!b) (m-1)) (m-1))

theorem visit_cost (h : H) (m : Nat) (b : Bool) (pos : 2 ≤ m) :
    cost h (bothSides m b) ≤ 2*m-1 ∧ EndsMoving h (bothSides m b) := by
  refine ⟨?_,ends_ask _ _ _ ⟨[some b,some b],b,rfl⟩
    (scout_finishes _ _ _ (fun g => seeking_ends ..) h)⟩
  have bound := scout_bill h b (seek (!b) (m-1)) (m-1) (m-1) (fun _ => seek_cost ..)
  rw [bothSides,cost,cost_line]
  split <;> omega

theorem after_double (h : H) (b : Bool) (i : Nat) :
    outside (walk h (twiceLast b i)) = outside (walk h (alternate b i)) := by
  induction i generalizing h b with
  | zero => exact OneLook.double h b
  | succ i ih => rw [twiceLast,alternate,walk_cons,walk_cons,ih]

theorem distance_after (h : H) (b : Bool) (i : Nat) :
    (port h = some (!b) → size h = i+1 → size (walk h (twiceLast b i)) = 1) ∧
    (port h = some b → size (walk h (twiceLast b i)) = size h + i) := by
  simp only [read_outside,size,after_double,outward]
  unfold orient moveBy sign
  cases b <;> simp only [Bool.false_eq_true,Bool.not_true,Bool.not_false,if_false,if_true] <;>
    constructor
  all_goals
    intro signAt
    repeat' first | omega | contradiction | split at signAt | split

def Leaves (m : Nat) (h : H) (b : Bool) (xs : List Bool) :=
  xs.length ≤ 3*m-1 ∧ port (walk h xs) ≠ none ∧
  ∃ u, Fires (clearNow m) (voices h xs) (b,u) ∧
    EmptyAt h xs u ∧ xs.length + u.length ≤ 5*m-2

theorem leaves_one (m : Nat) (h : H) (b s : Bool) (xs : List Bool) (i : Nat)
    (pos : 2 ≤ m) (length : xs.length ≤ 3*m-1)
    (seen : voices h xs = twiceLast s i) (room : i+2 ≤ 3*m)
    (choice : (if i+2 ≤ m then !s else s) = b)
    (one : size (walk h xs) = 1) : Leaves m h b xs := by
  obtain ⟨live,clear⟩ := emptying_right _ _ _ one (by decide)
  refine ⟨length,live,emptying (voices h xs) 1,?_,clear,?_⟩
  · rw [seen,← choice]
    exact final_repeat s i room
  · rw [emptying,length_out]; omega

theorem other_search (h : H) (m : Nat) (b : Bool) (i : Nat) (pos : 2 ≤ m)
    (on : port h = some b) (amount : size h = i+1) (room : i < m) :
    Leaves m h b (run h (bothSides m b)) := by
  have no : none ∉ path h (alternate b (m-1)) := by rw [gap]; simp [on]
  have starts : port h = some (!!b) := by simp [on]
  rw [bothSides,run,on,if_neg (by simp),(scout_missed _ _ _ _ no).1,
    search_toward _ _ _ i starts amount (by omega)]
  obtain ⟨record,eq⟩ := retraced _ _ _ _ (twiceLast (!b) i) on no
  rw [(turn_back (!b) i h starts amount).1,Bool.not_not,more_repeating] at record
  refine leaves_one m _ _ _ _ _ pos ?_ record (by omega) (if_neg (by omega)) ?_
  · rw [List.length_append,(returns _ _ h).1,(last_size ..).1]; omega
  · rw [size,eq]; exact (distance_after h (!b) i).1 starts amount

/-! The one remaining extreme leaves 2m−1 units to clear.
A long alternating record singles it out without any end marker. -/

theorem escaped (h : H) (m : Nat) (b : Bool) (pos : 2 ≤ m)
    (on : port h = some (!b)) (amount : size h = m) :
    Leaves m h b (run h (bothSides m b)) := by
  have no : none ∉ path h (alternate b (m-1)) := by rw [gap]; omega
  rw [bothSides,run,on,if_neg (by simp),(scout_missed _ _ _ _ no).1,
    search_away _ _ _ on]
  let xs := reflect (m-1) b ++ twiceLast (!b) (m-1)
  obtain ⟨record,eq⟩ := retraced _ _ _ _ (twiceLast (!b) (m-1)) on no
  rw [(forward (!b) (m-1) h on).1,more_alternating,
    show 2*(m-1)+(m-1+3)=3*m by omega] at record
  have debt : size (walk h xs) = 2*m-1 := by
    change size (walk h (reflect (m-1) b ++ twiceLast (!b) (m-1))) = _
    rw [size,eq]
    have value := (distance_after h (!b) (m-1)).2 on
    rw [amount] at value
    exact value.trans (by omega)
  obtain ⟨live,clear⟩ := emptying_right _ _ _ debt (by omega)
  have length : xs.length = 3*m-1 := by
    unfold xs
    rw [List.length_append,(returns _ _ h).1,(last_size ..).1]; omega
  change Leaves m h b xs
  refine ⟨Nat.le_of_eq length,live,emptying (voices h xs) (2*m-1),?_,clear,?_⟩
  · have go := final_plain (m:=m) (debt:=2*m-1) (other:=(!·)) (!b) (by omega : 0 < 3*m)
    change Fires (clearNow m) (alternate (!b) (3*m)) (!!b,_) at go
    rw [Bool.not_not,← record] at go
    exact go
  · rw [emptying,length_out]; omega

theorem finds_or_skips (h : H) (m : Nat) (b : Bool) (pos : 2 ≤ m) (sm : size h ≤ m) :
    Leaves m h b (run h (bothSides m b)) := by
  by_cases z : port h = none
  · rw [bothSides,run,if_pos z,run_line]
    have eq : outside h = outside [] := (sign_none _).mp (by rwa [← read_outside])
    refine leaves_one m h b (!b) _ 0 pos (by simp; omega) ?_ (by omega)
      (by rw [if_pos pos,Bool.not_not]) ?_
    · rw [voices,eq_path eq]
      cases b <;> rfl
    · rw [size,eq_walk eq]; cases b <;> rfl
  have small : 0 < size h := by rw [silent] at z; omega
  by_cases same : port h = some b
  · exact other_search h m b (size h-1) pos same (by omega) (by omega)
  have on : port h = some (!b) := by
    rcases eq : port h with _|(_|_) <;> cases b <;> first | rfl | contradiction
  by_cases equal : size h = m
  · exact escaped h m b pos on equal
  let i := size h-1
  have amount : size h = i+1 := by unfold i; omega
  rw [bothSides,run,if_neg z,scout_found _ _ _ _ i on amount (by omega)]
  exact leaves_one m h b (!b) _ i pos (by rw [(last_size ..).1]; omega)
    (turn_back b i h on amount).1 (by omega) (by rw [if_pos (by omega : i+2 ≤ m),Bool.not_not])
    ((distance_after ..).1 on amount)

theorem clear_both (m : Nat) (pos : 2 ≤ m) :
    ClearBy m (3*m-1) (5*m-2) (bothSides m) :=
  ⟨clearNow m,fun h sm b => finds_or_skips h m b pos sm⟩

theorem fastest_clear (m k : Nat) (pos : 2 ≤ m) :
    (∃ p n, ClearBy m k n p) ↔ 3*m ≤ k+1 := by
  refine ⟨fun ⟨_,_,ok⟩ => clearing_limit pos ok,?_⟩
  intro early
  obtain ⟨f,use⟩ := clear_both m pos
  refine ⟨bothSides m,5*m-2,f,?_⟩
  intro h sm b
  obtain ⟨bound,ok⟩ := use h sm b
  exact ⟨by omega,ok⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
