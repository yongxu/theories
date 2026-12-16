import BothSides

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! An all-live branch can contain impossible late movements.
Before its first meeting with a particular starting balance it
is exactly what the visitor would have done there. -/

theorem on_both (h : H) (p : Plan) (xs : List Bool) (pre : xs <+: fixedWord p)
    (touch : Touch h xs) :
    ∃ u, u <+: xs ∧ u <+: run h p ∧ outside (walk h u) = 0 ∧ none ∉ front h u := by
  induction p generalizing h xs with
  | done =>
    have len := pre.length_le
    have short : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    obtain ⟨u,v,eq,z⟩ := touch
    rw [eq] at short
    have no := (List.append_eq_nil_iff.mp short).1
    subst u
    exact ⟨[],List.nil_prefix,List.nil_prefix,z,by simp [front]⟩
  | put b p ih =>
    by_cases zero : port h = none
    · rw [read_outside,sign_none] at zero
      exact ⟨[],List.nil_prefix,List.nil_prefix,zero,by simp [front]⟩
    obtain ⟨u,v,eq,z⟩ := touch
    cases u with
    | nil => exact (zero ((read_outside h).trans ((sign_none _).mpr z))).elim
    | cons x u =>
      obtain ⟨w,full⟩ := pre
      rw [fixedWord,eq,List.cons_append,List.cons_append] at full
      obtain ⟨same,tail⟩ := List.cons.inj full
      subst x
      obtain ⟨y,⟨a,l⟩,⟨c,r⟩,yes,no⟩ := ih (hit h b) (u++v) ⟨w,tail⟩ ⟨_,_,rfl,z⟩
      exact ⟨b::y,⟨a,by rw [eq,List.cons_append,l,List.cons_append]⟩,
        ⟨c,by rw [run,List.cons_append,r]⟩,yes,by simp [front,Ne.symm zero,no]⟩
  | ask p q _ ih =>
    by_cases zero : port h = none
    · rw [read_outside,sign_none] at zero
      exact ⟨[],List.nil_prefix,List.nil_prefix,zero,by simp [front]⟩
    rw [run,if_neg zero]; exact ih _ _ pre touch

theorem ordering {h g : H} {u v xs : List Bool}
    (first : u <+: xs) (other : v <+: xs)
    (zero : outside (walk h u) = 0) (nil : outside (walk g v) = 0) :
    u.length + (outside h - outside g).natAbs ≤ v.length ∨
    v.length + (outside h - outside g).natAbs ≤ u.length := by
  have part (h g : H) (u v : List Bool) (z : outside (walk h u) = 0)
      (y : outside (walk g (u++v)) = 0) :
      u.length + (outside h - outside g).natAbs ≤ (u++v).length := by
    rw [walk_append] at y
    have dist := lift_to_word (walk g u) v y
    have eq := difference h g u
    rw [z] at eq
    rw [List.length_append]
    unfold size at dist
    unfold orient at eq
    split at eq <;> omega
  obtain ⟨a,eq⟩ := first
  obtain ⟨b,e⟩ := other
  rcases List.append_eq_append_iff.mp (eq.trans e.symm) with ⟨w,id,_⟩|⟨w,id,_⟩
  · subst v; exact .inl (part _ _ _ _ zero nil)
  · subst u; have le := part _ _ _ _ nil zero; omega

/-! Each actual visit which touches silence must leave it
for a live handoff, then come back. Every other start passing
through the same prefix incurs its own remaining distance. -/

theorem coming_back {m k n : Nat} {p : Bool → Plan} (ok : ClearBy m k n p)
    (h : H) (sm : size h ≤ m) (b : Bool) :
    ∃ ys, let xs := run h (p b)
          port (walk h xs) ≠ none ∧ EmptyAt h xs ys ∧ 0 < ys.length ∧ xs.length + ys.length ≤ n := by
  obtain ⟨_,works⟩ := ok
  obtain ⟨_,live,u,_,empty,room⟩ := works h sm b
  have le := empty_min empty
  refine ⟨u,live,empty,?_,room⟩
  rw [Ne,silent] at live; omega

def Encountered (h : H) (p : Plan) (k n : Nat) (u : List Bool) :=
  u <+: (fixedWord p).take (k-1) ∧ u <+: run h p ∧ none ∉ front h u ∧
  outside (walk h u) = 0 ∧ size h ≤ u.length ∧ u.length < k ∧ u.length + 2 ≤ n

theorem encounter {m k n : Nat} {p : Bool → Plan} (ok : ClearBy m k n p)
    {h : H} {b : Bool} (sm : size h ≤ m) (visits : Touch h ((fixedWord (p b)).take (k-1))) :
    ∃ u, Encountered h (p b) k n u := by
  have pre : (fixedWord (p b)).take (k-1) <+: fixedWord (p b) :=
    ⟨_,List.take_append_drop ..⟩
  obtain ⟨u,first,part,z,no⟩ := on_both h _ _ pre visits
  obtain ⟨v,live,_,pos,room⟩ := coming_back ok h sm b
  obtain ⟨_,use⟩ := ok
  have short := (use h sm b).1
  have longer : u.length < (run h (p b)).length := by
    by_cases le : (run h (p b)).length ≤ u.length
    · rw [← part.eq_of_length_le le,read_outside,(sign_none _).mpr z] at live
      contradiction
    · omega
  exact ⟨u,first,part,no,z,lift_to_word h u z,by omega,by omega⟩

theorem missed_price {m k n : Nat} {p : Bool → Plan} (ok : ClearBy m k n p)
    {h g : H} {b : Bool} {u : List Bool}
    (room : size g ≤ m) (found : Encountered h (p b) k n u) (no : Miss g (p b) k) :
    u.length + (outside h - outside g).natAbs ≤ n ∧
      (fixedWord (p b)).take (k-1) <+: run g (p b) := by
  obtain ⟨pre,_,_,z,_⟩ := found
  obtain ⟨ys,_,empty,_,paid⟩ := coming_back ok g room b
  obtain ⟨f,use⟩ := ok
  have e := (missed_record no (use g room b).1).1
  have part : (fixedWord (p b)).take (k-1) <+: run g (p b) := by
    rw [e]
    refine ⟨((fixedWord (p b)).take k).drop (k-1),?_⟩
    have cuts := List.take_append_drop (k-1) ((fixedWord (p b)).take k)
    rwa [List.take_take,Nat.min_eq_left (by omega)] at cuts
  refine ⟨?_,part⟩
  have below : u <+: run g (p b) ++ ys := (pre.trans part).trans ⟨ys,rfl⟩
  have full : run g (p b) ++ ys <+: run g (p b) ++ ys := ⟨[],List.append_nil _⟩
  have cost := ordering below full z empty
  have early := below.length_le
  rw [List.length_append] at cost early
  omega

/-! If the last action is a movement, the worker cannot still
use a query at that point to decide whether to keep moving. -/

def NoLateTest (m : Nat) (p : Bool → Plan) :=
  ∀ h, size h ≤ m → ∀ b, EndsMoving h (p b)

theorem dropped {h : H} {b : Bool} {p : Plan} (endAt : EndsMoving h (.put b p)) :
    p = .done ∨ EndsMoving (hit h b) p := by
  obtain ⟨xs,a,eq⟩ := endAt
  rw [actions] at eq
  cases xs with
  | nil =>
    have empty := (List.cons.inj eq).2
    left
    cases p <;> first | rfl | contradiction
  | cons x xs =>
    rw [List.cons_append] at eq
    exact .inr ⟨xs,a,(List.cons.inj eq).2⟩

theorem question {h : H} {p q : Plan} (live : port h ≠ none)
    (endAt : EndsMoving h (.ask p q)) : EndsMoving h q := by
  obtain ⟨xs,a,eq⟩ := endAt
  rw [actions,if_neg live] at eq
  cases xs with
  | nil => simp at eq
  | cons x xs =>
    rw [List.cons_append] at eq
    exact ⟨xs,a,(List.cons.inj eq).2⟩

theorem same_terminal (g h : H) (p : Plan) (endAt : EndsMoving g p)
    (off : ¬ Touch g (run g p)) (on : none ∉ front h (run g p)) :
    run h p = run g p := by
  induction p generalizing g h with
  | done => rfl
  | put b p ih =>
    rw [run] at off on
    rw [run,run]
    rcases dropped endAt with eq|tail
    · rw [eq]; rfl
    · refine congrArg (b :: ·) (ih _ _ tail ?_ (fun x => on (List.mem_cons_of_mem _ x)))
      rintro ⟨u,v,e,z⟩
      exact off ⟨b::u,v,by rw [List.cons_append,e],z⟩
  | ask p q _ ih =>
    have gLive : port g ≠ none := by
      intro z
      rw [read_outside,sign_none] at z
      exact off ⟨[],_,rfl,z⟩
    have next := question gLive endAt
    rw [run,if_neg gLive] at off on
    have hLive : port h ≠ none := by
      intro z
      obtain ⟨xs,a,eq⟩ := next
      have sent := (timeline g q).2
      rw [eq,List.filterMap_append] at sent
      have ne : run g q ≠ [] := by rw [← sent]; simp
      obtain ⟨b,bs,word⟩ := List.exists_cons_of_ne_nil ne
      rw [word,front,z] at on
      exact on List.mem_cons_self
    rw [run,run,if_neg gLive,if_neg hLive]
    exact ih _ _ next off on

theorem continues_past {m k n : Nat} {p : Bool → Plan} (ok : ClearBy m k n p)
    (clean : NoLateTest m p) {g h : H} {b : Bool} {u : List Bool}
    (sm : size g ≤ m) (low : size h ≤ m) (no : Miss g (p b) k)
    (hitZero : Encountered h (p b) k n u) :
    u.length < (run g (p b)).length := by
  have pre := (missed_price ok sm hitZero no).2
  obtain ⟨early,_,on,zero,_⟩ := hitZero
  have endAt := clean g sm b
  by_cases le : (run g (p b)).length ≤ u.length
  · have eq := (early.trans pre).eq_of_length_le le
    have off : ¬ Touch g u := by
      obtain ⟨v,part⟩ := early
      rintro ⟨x,y,same,z⟩
      exact no ⟨x,y++v,by rw [← part,same,List.append_assoc],z⟩
    rw [eq] at off on zero
    rw [← same_terminal _ _ _ endAt off on] at zero
    obtain ⟨_,use⟩ := ok
    have live := (use h low b).2.1
    rw [read_outside,(sign_none _).mpr zero] at live; contradiction
  · omega

/-! Earliest possible departure has an exact price in total
work. An extra movement by the sender can change that price. -/

theorem limits_together {m k n : Nat} {p : Bool → Plan} (pos : 2 ≤ m)
    (ok : ClearBy m k n p) :
    5*m ≤ n+2 ∨ (3*m ≤ k ∧ 3*m+1 ≤ n ∧ (NoLateTest m p → 3*m+2 ≤ n)) := by
  obtain ⟨b,h,g,hi,lo,a,c⟩ := extremes pos ok
  obtain ⟨u,left⟩ := encounter ok (by rw [size,hi]; omega) a
  obtain ⟨v,right⟩ := encounter ok (by rw [size]; omega) c
  have copy := left
  obtain ⟨l,_,_,x,early,short,bill⟩ := left
  have also := right
  obtain ⟨r,_,_,y,first,soon,full⟩ := right
  have pair := ordering l r x y
  rw [size,hi] at early
  rw [size] at first
  obtain ⟨z,old,line⟩ := realizable (-(m : Int)) false
  have near : outside z = -(m : Int) := by simp [outside,old,line]
  have room : size z ≤ m := by rw [size,near]; omega
  by_cases yes : Touch z ((fixedWord (p b)).take (k-1))
  · obtain ⟨w,t,_,_,zero,base,small,late⟩ := encounter ok room yes
    have turn := ordering l t x zero
    rw [size,near] at base
    right
    exact ⟨by omega,by omega,fun _ => by omega⟩
  · have final := (missed_price ok room copy yes).1
    by_cases expensive : 5*m ≤ n+2
    · exact .inl expensive
    right
    refine ⟨by omega,by omega,?_⟩
    intro clean
    have later := continues_past ok clean room (by rw [size]; omega) yes also
    obtain ⟨us,_,empty,positive,total⟩ := coming_back ok z room b
    have parity := (OneLook.range z false (run z (p b) ++ us)).2
    change size (walk z (run z (p b) ++ us)) % 2 = _ at parity
    rw [size,empty,show size z = m by rw [size,near]; omega,List.length_append] at parity
    change 0 % 2 = _ at parity
    omega

theorem at_handoff_limit (m n : Nat) (pos : 2 ≤ m) :
    (∃ p, ClearBy m (3*m-1) n p) ↔ 5*m ≤ n+2 := by
  constructor
  · rintro ⟨_,ok⟩
    have := limits_together pos ok; omega
  · intro room
    obtain ⟨f,use⟩ := clear_both m pos
    refine ⟨bothSides m,f,?_⟩
    intro h sm b
    obtain ⟨early,live,u,go,back,cap⟩ := use h sm b
    exact ⟨early,live,u,go,back,by omega⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
