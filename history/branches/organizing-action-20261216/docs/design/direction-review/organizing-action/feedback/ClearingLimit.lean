import EmptyOrReturn

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! Remove the call to the local clearing procedure. Ask a
harder question of the writer's movements but require less of
the result. Leave just the receiver empty, with no obligation
to pass through the original value or reset either page. -/

def ClearBy (m k n : Nat) (p : Bool → Plan) :=
  ∃ f : Writer, ∀ h, size h ≤ m → ∀ b,
    let xs := run h (p b)
    xs.length ≤ k ∧ port (walk h xs) ≠ none ∧
    ∃ u, Fires f (voices h xs) (b,u) ∧ EmptyAt h xs u ∧ xs.length + u.length ≤ n

def Miss (h : H) (p : Plan) (k : Nat) := ¬ Touch h ((fixedWord p).take (k-1))

theorem misses (h : H) (p : Plan) (k : Nat) (no : Miss h p k) :
    (run h p).take k = (fixedWord p).take k := by
  induction p generalizing h k with
  | done => rfl
  | put b p ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k+2 =>
      rw [run,fixedWord,List.take_succ_cons,List.take_succ_cons]
      refine congrArg (b :: ·) (ih _ _ ?_)
      rintro ⟨u,v,eq,z⟩
      apply no
      refine ⟨b::u,v,?_,z⟩
      change (b::fixedWord p).take (k+1) = _
      rw [List.take_succ_cons,List.cons_append]
      exact congrArg (b :: ·) eq
  | ask p q _ ih =>
    have live : port h ≠ none := by
      intro z
      rw [read_outside,sign_none] at z
      exact no ⟨[],_,rfl,z⟩
    rw [run,if_neg live,fixedWord]
    exact ih _ _ no

theorem missed_record {h : H} {p : Plan} {k : Nat} (no : Miss h p k)
    (le : (run h p).length ≤ k) :
    run h p = (fixedWord p).take k ∧ listen none (voices h (run h p)) = none := by
  have eq := misses _ _ _ no
  rw [List.take_of_length_le le] at eq
  refine ⟨eq,?_⟩
  rw [hears]
  intro found
  obtain ⟨u,v,e,ne,z⟩ := reaches _ _ found
  have short : u.length ≤ k-1 := by
    rw [e,List.length_append] at le
    have positive : 0 < v.length := by cases v <;> first | contradiction | simp
    omega
  apply no
  refine ⟨u,v.take (k-1-u.length),?_,z⟩
  have early := congrArg (List.take (k-1)) eq
  rw [e,List.take_append,List.take_of_length_le short,List.take_take,
    Nat.min_eq_left (by omega)] at early
  exact early.symm

def Notices (m k : Nat) (p : Bool → Plan) :=
  ∃ f : Writer, ∀ h, size h ≤ m → ∀ b,
    let xs := run h (p b)
    xs.length ≤ k ∧ port (walk h xs) ≠ none ∧ ∃ u, Fires f (voices h xs) (b,u)

theorem positive_notice {m k : Nat} {p : Bool → Plan} {h : H}
    (work : Notices m k p) (sm : size h ≤ m) (on : port h = some true) :
    ∃ b, Touch h ((fixedWord (p b)).take (k-1)) := by
  obtain ⟨f,use⟩ := work
  have ready (g : H) (sg : size g ≤ m) (b : Bool) :
      signalOf f (voices g ((run g (p b)).take k)) = some b := by
    obtain ⟨le,_,_,fire⟩ := use g sg b
    rw [List.take_of_length_le le]
    exact fired fire
  obtain ⟨b,no⟩ := exclude (signalOf f) (persistent f) ready
  refine ⟨b,?_⟩
  by_cases found : Touch h ((fixedWord (p b)).take (k-1))
  · exact found
  have le := (use h sm b).1
  obtain ⟨u,first⟩ := starts_live h true on (run h (p b))
  exfalso
  apply no
  refine ⟨h,sm,?_⟩
  rw [List.take_of_length_le le]
  exact ⟨by rw [first]; rfl,(missed_record found le).2⟩

theorem pass_positive {m k n : Nat} {p : Bool → Plan} {h : H}
    (work : ClearBy m k n p) (sm : size h ≤ m) (on : port h = some true) :
    ∃ b, Touch h ((fixedWord (p b)).take (k-1)) := by
  refine positive_notice ?_ sm on
  obtain ⟨f,use⟩ := work
  refine ⟨f,?_⟩
  intro g low b
  obtain ⟨le,live,u,go,_⟩ := use g low b
  exact ⟨le,live,u,go⟩

/-! For each meaning, two different starts of the same sign
cannot both remain untouched along the all-live branch. -/

theorem plain_choice {f : Writer} {xs ys : List Bool} {i j : Instruction}
    (x : Fires f xs i) (y : Fires f ys j)
    (left : listen none xs = none) (right : listen none ys = none)
    (start : xs.head? = ys.head?) : i = j := by
  rcases Nat.le_total xs.length ys.length with le|le
  · obtain ⟨more,eq⟩ := plain_prefix _ _ le left right start
    rw [eq] at y
    exact (same_instruction x y).2
  · obtain ⟨more,eq⟩ := plain_prefix _ _ le right left start.symm
    rw [eq] at x
    exact (same_instruction y x).2.symm

theorem one_miss {m k n : Nat} {p : Bool → Plan} (ok : ClearBy m k n p)
    {h g : H} {s b : Bool} (sm : size h ≤ m) (low : size g ≤ m)
    (l : port h = some s) (r : port g = some s)
    (one : Miss h (p b) k) (two : Miss g (p b) k) : outside h = outside g := by
  obtain ⟨f,use⟩ := ok
  obtain ⟨short,_,u,left,back,_⟩ := use h sm b
  obtain ⟨brief,_,v,right,done,_⟩ := use g low b
  obtain ⟨a,x⟩ := missed_record one short
  obtain ⟨c,y⟩ := missed_record two brief
  obtain ⟨_,start⟩ := starts_live _ _ l (run h (p b))
  obtain ⟨_,begin⟩ := starts_live _ _ r (run g (p b))
  have eq := plain_choice left right x y (by rw [start,begin]; rfl)
  have endEq : u = v := congrArg Prod.snd eq
  rw [a,endEq] at back
  rw [c] at done
  exact (joint_empty h g [] []).mp ⟨_,back,done⟩

theorem lift_to_word (h : H) (xs : List Bool) (z : outside (walk h xs) = 0) :
    size h ≤ xs.length := by
  have low := (OneLook.range h false xs).1
  change size h ≤ size (walk h xs) + xs.length at low
  rw [show size (walk h xs) = 0 by rw [size,z]; rfl,Nat.zero_add] at low
  exact low

theorem in_order (h g : H) (u v : List Bool)
    (here : outside (walk h u) = 0) (later : outside (walk g (u++v)) = 0) :
    size h + (outside h - outside g).natAbs ≤ (u++v).length := by
  rw [walk_append] at later
  have before := lift_to_word h u here
  have after := lift_to_word (walk g u) v later
  have eq := difference h g u
  rw [here] at eq
  rw [List.length_append]
  unfold size at after
  unfold orient at eq
  split at eq <;> omega

theorem across (h g : H) (xs : List Bool) (left : Touch h xs) (right : Touch g xs) :
    min (size h) (size g) + (outside h - outside g).natAbs ≤ xs.length := by
  obtain ⟨u,v,e,z⟩ := left
  obtain ⟨a,b,x,y⟩ := right
  have cuts : u++v = a++b := e.symm.trans x
  rcases List.append_eq_append_iff.mp cuts with ⟨r,eq,_⟩|⟨r,eq,_⟩
  · subst a
    have le := in_order h g u r z y
    rw [x,List.length_append]; omega
  · subst u
    have le := in_order g h a r y z
    rw [e,List.length_append]; omega

/-! To give the writer enough information to clear the receiver
without sensing it, the same branch must approach both extremes. -/

theorem extremes {m k n : Nat} {p : Bool → Plan} (pos : 2 ≤ m) (ok : ClearBy m k n p) :
    ∃ b h g, outside h = m ∧ (outside g = -(m : Int) ∨ outside g = 1-(m : Int)) ∧
      Touch h ((fixedWord (p b)).take (k-1)) ∧ Touch g ((fixedWord (p b)).take (k-1)) := by
  obtain ⟨h,start,wire⟩ := realizable m false
  have hi : outside h = m := by simp [outside,start,wire]
  obtain ⟨b,up⟩ := pass_positive (h:=h) ok (by rw [size,hi]; omega)
    (by rw [read_outside,hi]; unfold sign; split <;> first | rfl | omega)
  obtain ⟨g,other,line⟩ := realizable (-(m : Int)) false
  have lo : outside g = -(m : Int) := by simp [outside,other,line]
  obtain ⟨j,near,own⟩ := realizable (1-(m : Int)) false
  have mid : outside j = 1-(m : Int) := by simp [outside,near,own]
  by_cases first : Touch g ((fixedWord (p b)).take (k-1))
  · exact ⟨b,h,g,hi,.inl lo,up,first⟩
  by_cases second : Touch j ((fixedWord (p b)).take (k-1))
  · exact ⟨b,h,j,hi,.inr mid,up,second⟩
  have live (x : H) (neg : outside x < 0) : port x = some false := by
    rw [read_outside]; unfold sign; repeat' first | rfl | omega | split
  have impossible := one_miss ok (h:=g) (g:=j) (b:=b)
    (by rw [size,lo]; omega) (by rw [size,mid]; omega)
    (live _ (by omega)) (live _ (by omega)) first second
  omega

theorem clearing_limit {m k n : Nat} {p : Bool → Plan} (pos : 2 ≤ m)
    (ok : ClearBy m k n p) : 3*m ≤ k+1 := by
  obtain ⟨b,h,g,hi,lo,left,right⟩ := extremes pos ok
  have dist := across h g _ left right
  rw [List.length_take,size,size,hi] at dist
  omega

theorem different_cost (m : Nat) (large : 3 ≤ m) :
    (∃ p, Offered m m (m+1) (2*m) p) ∧
      (∀ p n, ¬ ClearBy m (m+1) n p) := by
  refine ⟨⟨_,unannounced _ large⟩,?_⟩
  intro p n ok
  have late := clearing_limit (by omega) ok
  omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
