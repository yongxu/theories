import SharedSensor

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! Every test on the all-live path can single out at most one
starting value. At most one of them can escape the entire list
when all must end at zero. The lower bound is on actual visits. -/

theorem separate_bills (m q : Nat) (p : Plan) (code : Int → Int)
    (all : ∀ i : Nat, 1 ≤ i → i < 1+m → ∃ h : H, code (outside h) = i ∧
      outside (walk h (run h p)) = 0 ∧ cost h p ≤ q) :
    m ≤ q+1 := by
  by_cases enough : m ≤ q+1
  · exact enough
  have gap : ∃ i : Nat, 1 ≤ i ∧ i < 1+m ∧
      (i : Int) ∉ ((asks p).take (q+1)).map code := by
    by_cases free : ∃ i : Nat, 1 ≤ i ∧ i < 1+m ∧
        (i : Int) ∉ ((asks p).take (q+1)).map code
    · exact free
    have large := count_places (((asks p).take (q+1)).map code) 1 m (by
      intro i l r
      by_cases yes : (i : Int) ∈ ((asks p).take (q+1)).map code
      · exact yes
      · exact (free ⟨i,l,r,yes⟩).elim)
    rw [List.length_map,List.length_take] at large
    omega
  obtain ⟨i,l,r,no⟩ := gap
  obtain ⟨h,name,z,paid⟩ := all i l r
  have off : outside h ∉ (asks p).take (q+1) :=
    fun yes => no (List.mem_map.mpr ⟨_,yes,name⟩)
  have seen := pay_first h p _ off
  have bound : (asks p).length ≤ q := by omega
  rw [List.take_of_length_le (by omega)] at off
  rw [execute h p off] at z
  have covers := count_places ((i : Int)::(asks p).map code) 1 m (by
    intro j lo hi
    obtain ⟨g,idx,ends,_⟩ := all j lo hi
    by_cases yes : outside g ∈ asks p
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,yes,idx⟩)
    rw [execute g p yes] at ends
    have eq := (movement_reflects h g _).mp (z.trans ends.symm)
    rw [← idx,← eq,name]; exact List.mem_cons_self)
  rw [List.length_cons,List.length_map] at covers
  omega

theorem no_tests_skipped (h : H) (p : Plan) (miss : ¬ Touch h (run h p)) :
    cost h p = (asks p).length := by
  induction p generalizing h with
  | done => rfl
  | put b p ih =>
    rw [cost,asks,List.length_map]
    apply ih
    rintro ⟨u,v,e,z⟩
    exact miss ⟨b::u,v,by rw [run,e,List.cons_append],z⟩
  | ask p q _ ih =>
    have on : port h ≠ none := by
      intro off
      rw [read_outside,sign_none] at off
      exact miss ⟨[],_,rfl,off⟩
    rw [run,if_neg on] at miss
    rw [cost,if_neg on,asks,List.length_cons,ih _ miss]

theorem fully_live (h : H) (xs : List Bool) (miss : ¬ Touch h xs) : none ∉ path h xs := by
  induction xs generalizing h with
  | nil =>
    change none ∉ [port h]
    have on : port h ≠ none := by
      intro z; rw [read_outside,sign_none] at z; exact miss ⟨[],[],rfl,z⟩
    simp [Ne.symm on]
  | cons b xs ih =>
    rw [path_cons,List.mem_cons]
    rintro (early|later)
    · have z := (sign_none _).mp ((read_outside h).symm.trans early.symm)
      exact miss ⟨[],_,rfl,z⟩
    · refine ih (hit h b) ?_ later
      rintro ⟨u,v,e,z⟩
      exact miss ⟨b::u,v,by rw [e,List.cons_append],z⟩

/-! At the earliest handoff one meaning has to distinguish
itself from pure alternation beginning with +. Every negative
start then takes the same route and pays the same testing bill. -/

theorem high_visit {m : Nat} {p : Plan} (pos : 2 ≤ m)
    (blocked : ¬ Plain m (m+1) p) :
    ∃ h, outside h = m ∧ Touch h ((fixedWord p).take (m+1)) := by
  obtain ⟨h,net,line⟩ := realizable m false
  have high : outside h = m := by simp [outside,net,line]
  have on : port h = some true := by
    rw [read_outside,high]; unfold sign; split <;> first | rfl | omega
  refine ⟨h,high,?_⟩
  by_cases diff : (run h p).take (m+1) = (fixedWord p).take (m+1)
  · have again : outside h ∈ targets ((fixedWord p).take (m+1)) := by
      by_cases yes : outside h ∈ targets ((fixedWord p).take (m+1))
      · exact yes
      exfalso
      apply blocked
      obtain ⟨_,first⟩ := starts_live h true on ((run h p).take (m+1))
      exact ⟨h,by rw [size,high]; omega,by rw [first]; rfl,by rw [diff]; exact (hears ..).mpr yes⟩
    obtain ⟨u,v,eq,_,z⟩ := reaches _ _ again
    exact ⟨u,v,eq,z⟩
  · exact (parting _ _ _ diff).2

theorem negative_visits {m : Nat} {p : Plan} (pos : 2 ≤ m)
    (blocked : ¬ Plain m (m+1) p)
    (g : H) (neg : outside g < 0) (quick : (run g p).length ≤ m+1) :
    let xs := (fixedWord p).take (m+1)
    run g p = xs ∧ voices g xs = alternate false (xs.length+1) ∧ m ≤ cost g p := by
  obtain ⟨h,high,touch⟩ := high_visit pos blocked
  have no : ¬ Touch g ((fixedWord p).take (m+1)) := by
    intro other
    have bound := across h g _ touch other
    rw [List.length_take,size,size,high] at bound
    omega
  have word : run g p = (fixedWord p).take (m+1) := by
    by_cases same : (run g p).take (m+1) = (fixedWord p).take (m+1)
    · rwa [List.take_of_length_le quick] at same
    · exact (no (parting g p _ same).2).elim
  have low : port g = some false := by
    rw [read_outside]; unfold sign; repeat' first | omega | rfl | split
  refine ⟨word,through _ _ _ low (fully_live _ _ no),?_⟩
  rw [← word] at no
  have paid := (spend_at (by omega : 0 < m) blocked).1
  rw [List.length_take] at paid
  rw [no_tests_skipped g p no]; omega

def origin (xs : List Bool) (last : Int) := -orient xs.length (last - displacement xs)

theorem negative_id (h : H) (xs : List Bool) : origin xs (outside (walk h xs)) = -outside h := by
  have d := difference h [] xs
  rw [origin,displacement,d,show outside [] = 0 from rfl,Int.sub_zero]
  unfold orient; split <;> omega

/-! Both bills occur on one and the same visit. The worst
costs of the two participants were never added separately. -/

theorem same_visit {m : Nat} {p : Bool → Plan} {f : Writer} {rest : List Bool → Plan}
    (pos : 2 ≤ m)
    (use : ∀ h, size h ≤ m → ∀ b,
      let xs := run h (p b)
      xs.length ≤ m+1 ∧ (∃ u, Fires f (voices h xs) (b,u)) ∧
      EmptyAt h xs (run (walk h xs) (rest (voices h xs)))) :
    ∃ (h : H) (b : Bool), size h ≤ m ∧ outside h < 0 ∧
      m ≤ cost h (p b) ∧
      let xs := run h (p b)
      m ≤ cost (walk h xs) (rest (voices h xs)) + 1 := by
  have reads (h : H) (sm : size h ≤ m) (b : Bool) :
      signalOf f (voices h ((run h (p b)).take (m+1))) = some b := by
    obtain ⟨le,⟨_,now⟩,_⟩ := use h sm b
    rw [List.take_of_length_le le]; exact fired now
  obtain ⟨b,blocked⟩ := exclude (signalOf f) (persistent f) reads
  let xs := (fixedWord (p b)).take (m+1)
  let seen := alternate false (xs.length+1)
  by_cases hit : ∃ h, size h ≤ m ∧ outside h < 0 ∧
      m ≤ cost (walk h xs) (rest seen) + 1
  · obtain ⟨h,sm,neg,high⟩ := hit
    obtain ⟨eq,heard,pay⟩ := negative_visits pos blocked h neg (use h sm b).1
    refine ⟨h,b,sm,neg,pay,?_⟩
    dsimp only
    rw [eq,heard]
    exact high
  exfalso
  have low := separate_bills m (m-2) (rest seen) (origin xs) (by
    intro i l r
    obtain ⟨h,left,line⟩ := realizable (-(i : Int)) false
    have y : outside h = -(i : Int) := by simp [outside,left,line]
    have sm : size h ≤ m := by rw [size,y]; omega
    have neg : outside h < 0 := by omega
    have cheap : cost (walk h xs) (rest seen) ≤ m-2 := by
      by_cases expensive : m ≤ cost (walk h xs) (rest seen) + 1
      · exact (hit ⟨h,sm,neg,expensive⟩).elim
      · omega
    obtain ⟨quick,_,empty⟩ := use h sm b
    obtain ⟨eq,heard,_⟩ := negative_visits pos blocked h neg quick
    rw [EmptyAt,walk_append,eq,heard] at empty
    exact ⟨walk h xs,by rw [negative_id,y]; omega,empty,cheap⟩)
  omega

theorem split_price (m n a d q : Nat) (pos : 2 ≤ m) :
    (∃ p, Share m (m+1) n a d q p) ↔
      3*m ≤ n ∧ m ≤ a ∧ m ≤ d+1 ∧ 2*m ≤ q+1 := by
  constructor
  · rintro ⟨p,ok⟩
    have movements := (sensing_bounds pos (unpriced ok)).2
    obtain ⟨f,rest,use⟩ := ok
    obtain ⟨h,b,sm,_,visitor,writer⟩ := same_visit (f:=f) (p:=p) (rest:=rest) pos (by
      intro h sm b
      obtain ⟨early,_,fire,empty,_⟩ := use h sm b
      exact ⟨early,fire,empty⟩)
    obtain ⟨_,_,_,_,_,first,second,both⟩ := use h sm b
    dsimp only at writer
    omega
  · rintro ⟨room,x,y,z⟩
    exact ⟨_,sharing pos (Nat.le_refl _) room x y z⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
