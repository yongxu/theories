import Departure

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! Let the new writer perform the same silence test as the
visitor, after taking over. Each test is paid for and can affect
only subsequent movement. There is no desk-operated reset. -/

def WithTests (m k n : Nat) (p : Bool → Plan) :=
  ∃ (f : Writer) (rest : List Bool → Plan), ∀ h, size h ≤ m → ∀ b,
    let xs := run h (p b)
    let seen := voices h xs
    let ys := run (walk h xs) (rest seen)
    xs.length ≤ k ∧ port (walk h xs) ≠ none ∧ (∃ u, Fires f seen (b,u)) ∧
    EmptyAt h xs ys ∧ xs.length + ys.length ≤ n

theorem sensing_bounds {m k n : Nat} {p : Bool → Plan} (pos : 2 ≤ m)
    (ok : WithTests m k n p) : m+1 ≤ k ∧ 3*m ≤ n := by
  obtain ⟨f,rest,use⟩ := ok
  have starting : Notices m k p := by
    refine ⟨f,?_⟩
    intro h sm b
    obtain ⟨le,live,go,_⟩ := use h sm b
    exact ⟨le,live,go⟩
  obtain ⟨h,left,c⟩ := realizable m false
  have hi : outside h = m := by simp [outside,left,c]
  have sm : size h ≤ m := by rw [size,hi]; omega
  obtain ⟨b,x⟩ := positive_notice starting sm (by rw [read_outside,hi]; unfold sign; split <;> first | rfl | omega)
  let xs := (fixedWord (p b)).take (k-1)
  have pre : xs <+: fixedWord (p b) := ⟨_,List.take_append_drop ..⟩
  obtain ⟨u,first,a,zero,_⟩ := on_both h _ _ pre x
  have length := first.length_le
  unfold xs at length; rw [List.length_take] at length
  have low := lift_to_word h u zero
  rw [size,hi] at low
  refine ⟨by omega,?_⟩
  obtain ⟨g,right,d⟩ := realizable (-(m : Int)) false
  have lo : outside g = -(m : Int) := by simp [outside,right,d]
  have small : size g ≤ m := by rw [size,lo]; omega
  obtain ⟨endBy,_,_,empty,total⟩ := use g small b
  by_cases there : Touch g xs
  · obtain ⟨v,second,y,other,_⟩ := on_both g _ xs pre there
    have high := lift_to_word g v other
    rw [size,lo] at high
    have together := ordering first second zero other
    have here := a.length_le
    have later := y.length_le
    have paid := (use h sm b).2.2.2.2
    omega
  · let ys := run (walk g (run g (p b))) (rest (voices g (run g (p b))))
    have part : xs <+: run g (p b) := by
      rw [(missed_record there endBy).1]
      have cut := List.take_append_drop (k-1) ((fixedWord (p b)).take k)
      rw [List.take_take,Nat.min_eq_left (by omega)] at cut
      exact ⟨_,cut⟩
    have shorter : u <+: run g (p b) ++ ys := (first.trans part).trans ⟨_,rfl⟩
    have full : run g (p b) ++ ys <+: run g (p b) ++ ys := ⟨[],List.append_nil _⟩
    have longer := shorter.length_le
    have bound := ordering shorter full zero empty
    rw [List.length_append] at longer bound
    change (run g (p b)).length + ys.length ≤ n at total
    omega

/-! One search towards silence already suffices. The second
participant handles any remaining work by feedback. -/

def firstLeg (m : Nat) (b : Bool) := Plan.ask (line [b,b,b]) (seek b (m-1))
def turnHere (m : Nat) := readSweep (m+1) (m+2) 0 id

theorem first_tests (m : Nat) (b : Bool) (h : H) (pos : 2 ≤ m) :
    cost h (firstLeg m b) ≤ m ∧ EndsMoving h (firstLeg m b) := by
  refine ⟨?_,ends_ask _ _ _ ⟨[some b,some b],b,rfl⟩ (seeking_ends ..)⟩
  have cheap := seek_cost h b (m-1)
  rw [firstLeg,cost,cost_line]
  split <;> omega

def StartsHere (m : Nat) (h : H) (b : Bool) (xs : List Bool) :=
  xs.length ≤ m+1 ∧ port (walk h xs) ≠ none ∧
  (∃ u, Fires (turnHere m) (voices h xs) (b,u)) ∧ size (walk h xs) ≤ 2*m-1 ∧
    (if (voices h xs).length = m+2 then m ≤ size (walk h xs) else size (walk h xs) = 1)

theorem readiness (m : Nat) (h : H) (b : Bool) (pos : 2 ≤ m) (sm : size h ≤ m) :
    StartsHere m h b (run h (firstLeg m b)) := by
  by_cases z : port h = none
  · rw [firstLeg,run,if_pos z,run_line]
    have eq : outside h = outside [] := (sign_none _).mp (by rwa [← read_outside])
    have ready : Fires (turnHere m) (twiceLast (!b) 0) (b,emptying (twiceLast (!b) 0) 1) := by
      have f := final_repeat (m:=m+1) (debt:=0) (other:=id) (!b) 0 (by omega : 0+2 ≤ m+2)
      rw [if_pos (by omega : 0+2 ≤ m+1),Bool.not_not] at f
      exact f
    have seen : voices h [b,b,b] = twiceLast (!b) 0 := by
      rw [voices,eq_path eq]; cases b <;> rfl
    have amount : size (walk h [b,b,b]) = 1 := by rw [size,eq_walk eq]; cases b <;> rfl
    refine ⟨by simp; omega,by rw [Ne,silent,amount]; decide,?_,by omega,?_⟩
    · rw [seen]
      exact ⟨_,ready⟩
    rw [seen,(last_size ..).1,if_neg (by omega : 0+2 ≠ m+2),amount]
  rw [firstLeg,run,if_neg z]
  by_cases same : port h = some b
  · rw [search_away _ _ _ same]
    obtain ⟨seen,live⟩ := forward _ (m-1) _ same
    rw [show m-1+3=m+2 by omega] at seen
    have level := (distance_after h b (m-1)).2 same
    refine ⟨by rw [(last_size ..).1]; omega,live,?_,by omega,?_⟩
    · rw [seen]
      exact ⟨_,final_plain (m:=m+1) (other:=id) (debt:=0) b (by omega : 0 < m+2)⟩
    rw [seen,length_out,if_pos rfl]
    rw [silent] at z; omega
  have on : port h = some (!b) := by
    rcases eq : port h with _|(_|_) <;> cases b <;> first | rfl | contradiction
  let i := size h-1
  have amount : size h = i+1 := by rw [silent] at z; unfold i; omega
  rw [search_toward _ _ _ i on amount (by omega)]
  obtain ⟨seen,live⟩ := turn_back b i h on amount
  have level := (distance_after h b i).1 on amount
  refine ⟨by rw [(last_size ..).1]; omega,live,?_,by omega,?_⟩
  rw [seen]
  have f := final_repeat (m:=m+1) (debt:=0) (other:=id) (!b) i (by omega : i+2 ≤ m+2)
  rw [if_pos (by omega : i+2 ≤ m+1),Bool.not_not] at f
  exact ⟨_,f⟩
  rw [seen,(last_size ..).1,if_neg (by omega : i+2 ≠ m+2),level]

/-! When the record already gives a lower bound, postpone
checking until the first possible silence. No check is needed
at the last possible stop either. -/

def searchEnd (s : Bool) : Nat → Plan
  | 0 => .done
  | j+1 => .ask .done (.put (!s) (searchEnd (!s) j))

def certain (s : Bool) (j : Nat) : Nat → Plan
  | 0 => searchEnd s j
  | i+1 => .put (!s) (certain (!s) j i)

def Clears (h : H) (p : Plan) (j : Nat) :=
  outside (walk h (run h p)) = 0 ∧ (run h p).length = size h ∧ cost h p ≤ j

theorem tested_end (s : Bool) (h : H) (j : Nat)
    (on : port h ≠ none → port h = some s) (amount : size h ≤ j) :
    Clears h (searchEnd s j) j := by
  induction j generalizing s h with
  | zero =>
    have z : size h = 0 := by omega
    have eq := (silent h).mpr z
    rw [read_outside,sign_none] at eq
    exact ⟨eq,z.symm,Nat.le_refl _⟩
  | succ j ih =>
    rw [Clears,searchEnd,run,cost]
    split
    next z =>
      have blank := (silent h).mp z
      rw [read_outside,sign_none] at z
      exact ⟨z,blank.symm,Nat.succ_le_succ (Nat.zero_le _)⟩
    next live =>
      obtain ⟨less,next⟩ := into h (!s) (by rw [Bool.not_not,on live])
      obtain ⟨clear,len,cheap⟩ := ih _ _ next (by omega)
      rw [run,walk_cons,List.length_cons,cost,len]
      exact ⟨clear,less,by omega⟩

theorem known_interval (s : Bool) (h : H) (i j : Nat)
    (on : port h ≠ none → port h = some s)
    (lo : i ≤ size h) (hi : size h ≤ i+j) :
    Clears h (certain s j i) j := by
  induction i generalizing h s with
  | zero => exact tested_end _ _ _ on (by omega)
  | succ i ih =>
    have live : port h ≠ none := by rw [Ne,silent]; omega
    obtain ⟨less,next⟩ := into h (!s) (by rw [Bool.not_not,on live])
    obtain ⟨clear,len,cheap⟩ := ih _ _ next (by omega) (by omega)
    rw [Clears,certain,run,walk_cons,List.length_cons,cost,len]
    exact ⟨clear,less,cheap⟩

def fewer (m : Nat) (seen : List Bool) :=
  let s := seen.getLast?.getD false
  if seen.length = m+2 then certain s (m-1) m else certain s 0 1

theorem economical (m : Nat) (h : H) (b : Bool) (pos : 2 ≤ m) (sm : size h ≤ m) :
    let xs := run h (firstLeg m b)
    Clears (walk h xs) (fewer m (voices h xs)) (m-1) := by
  obtain ⟨_,live,_,max,choose⟩ := readiness m h b pos sm
  obtain ⟨s,on⟩ := Option.ne_none_iff_exists'.mp live
  dsimp only
  rw [fewer,final_port _ _ live,on]
  split at choose
  next yes =>
    rw [if_pos yes]
    exact known_interval _ _ _ _ (fun _ => on) choose (by omega)
  next no =>
    rw [if_neg no]
    obtain ⟨z,len,paid⟩ := known_interval s _ 1 0 (fun _ => on) (by omega) (by omega)
    exact ⟨z,len,Nat.le_trans paid (Nat.zero_le _)⟩

/-! Allow the two participants to draw their checks from the
same budget. Also record how many each participant can make.
The combined bill is on each visit, before taking any maximum. -/

def Share (m k n first second both : Nat) (p : Bool → Plan) :=
  ∃ (f : Writer) (rest : List Bool → Plan), ∀ h, size h ≤ m → ∀ b,
    let xs := run h (p b)
    let seen := voices h xs
    let ys := run (walk h xs) (rest seen)
    let a := cost h (p b)
    let d := cost (walk h xs) (rest seen)
    xs.length ≤ k ∧ port (walk h xs) ≠ none ∧ (∃ u, Fires f seen (b,u)) ∧
    EmptyAt h xs ys ∧ xs.length + ys.length ≤ n ∧
    a ≤ first ∧ d ≤ second ∧ a+d ≤ both

theorem unpriced {m k n a d q : Nat} {p : Bool → Plan} (ok : Share m k n a d q p) :
    WithTests m k n p := by
  obtain ⟨f,rest,all⟩ := ok
  refine ⟨f,rest,?_⟩
  intro h sm b
  obtain ⟨le,live,go,empty,paid,_⟩ := all h sm b
  exact ⟨le,live,go,empty,paid⟩

theorem sharing {m k n a d q : Nat} (pos : 2 ≤ m)
    (byThen : m+1 ≤ k) (spent : 3*m ≤ n) (first : m ≤ a)
    (second : m ≤ d+1) (both : 2*m ≤ q+1) : Share m k n a d q (firstLeg m) := by
  refine ⟨turnHere m,fewer m,?_⟩
  intro h sm b
  obtain ⟨early,live,go,cap,_⟩ := readiness m h b pos sm
  obtain ⟨empty,len,cheap⟩ := economical m h b pos sm
  have costHere := (first_tests m b h pos).1
  refine ⟨by omega,live,go,?_,by omega,by omega,by omega,by omega⟩
  rw [EmptyAt,walk_append]; exact empty

theorem sensing_iff (m k n : Nat) (pos : 2 ≤ m) :
    (∃ p, WithTests m k n p) ↔ m+1 ≤ k ∧ 3*m ≤ n := by
  refine ⟨fun ⟨_,ok⟩ => sensing_bounds pos ok,?_⟩
  rintro ⟨a,b⟩
  exact ⟨_,unpriced (sharing pos a b (Nat.le_refl _) (by omega : m ≤ m-1+1)
    (by omega : 2*m ≤ 2*m-1+1))⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
