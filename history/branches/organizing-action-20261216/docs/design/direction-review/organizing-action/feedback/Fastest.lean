import UniversalCode

/-! At the minimum uniform budget, considering just the two
extreme balances forces both entire words. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem possible_iff (m n : Nat) :
    (∃ encode, Uniform m n encode) ↔ n%2 = 0 ∧ 2*max 1 m ≤ n := by
  constructor
  · rintro ⟨_,ok⟩; exact budget ok
  rintro ⟨even,paid⟩
  obtain ⟨len,endAt,read,ok⟩ := known_bound (n/2) (by omega)
  refine ⟨reflect (n/2),fun b => (len b).trans (by omega),
    fun h le => endAt h (by omega),read,fun h le => ok h (by omega)⟩

theorem shortest (h : H) (b : Bool) (xs : List Bool)
    (edge : outside h = -moveBy b xs.length) (silent : outside (walk h xs) = 0) :
    xs = alternate b xs.length := by
  induction xs generalizing h b with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons] at edge ⊢
    rw [walk_cons] at silent
    have le : size (hit h a) ≤ xs.length := by
      have l := (OneLook.range (hit h a) false xs).1
      have zero : size (walk (hit h a) xs) = 0 := by rw [size,silent]; rfl
      unfold walk at zero
      omega
    rw [size,hit_outside,edge] at le
    have eq : a = b := by cases a <;> cases b <;> simp [moveBy] at le ⊢ <;> omega
    subst a
    have rise : outside (hit h b) = -moveBy (!b) xs.length := by
      rw [hit_outside,edge]; cases b <;> simp [moveBy] <;> omega
    rw [alternate,← ih (hit h b) (!b) rise silent]

theorem at_edge (h : H) (b : Bool) (m : Nat) (xs : List Bool)
    (edge : outside h = -moveBy b m) (len : xs.length = 2*m)
    (ends : outside (walk h xs) = outside h)
    (zero : port (walk h (xs.take m)) = none) : xs = reflect m b := by
  let u := xs.take m
  let v := xs.drop m
  have splitAt : xs = u++v := (List.take_append_drop ..).symm
  have l : u.length = m := by simp [u]; omega
  have r : v.reverse.length = m := by simp [v]; omega
  rw [splitAt] at ends
  have a : outside (walk h u) = 0 := by rw [← sign_none,← read_outside]; exact zero
  have z : outside (walk h v.reverse) = 0 := (return_middle h h u v ends).trans a
  have mid := shortest h b u (by rw [l,edge]) a
  have last := shortest h b v.reverse (by rw [r,edge]) z
  rw [splitAt,mid,l,← List.reverse_reverse v,last,r]; rfl

theorem must_touch (h : H) (m : Nat) (xs ys : List Bool) (atLimit : size h = m)
    (l : xs.length = 2*m) (r : ys.length = 2*m) (x : outside (walk h xs) = outside h)
    (y : outside (walk h ys) = outside h) (diff : path h xs ≠ path h ys) :
    port (walk h (xs.take m)) = none ∨ port (walk h (ys.take m)) = none := by
  obtain ⟨p,px,left,_,a⟩ := frame h h xs m m (by omega) (by omega) (by omega) x
  obtain ⟨q,qy,right,_,b⟩ := frame h h ys m m (by omega) (by omega) (by omega) y
  rw [← a,← b]
  by_cases g : p = none
  · exact .inl g
  by_cases k : q = none
  · exact .inr k
  have same := (left.2 atLimit.symm g).trans (right.2 atLimit.symm k).symm
  rw [px,qy,same] at diff
  contradiction

theorem contains {m : Nat} {write : Bool → List Bool} (ok : Uniform m (2*m) write)
    (b : Bool) : write true = reflect m b ∨ write false = reflect m b := by
  obtain ⟨h,nh,w⟩ := realizable (-moveBy b m) false
  have e : outside h = -moveBy b m := by simp [outside,w,nh]
  have sz : size h = m := by rw [size,e]; cases b <;> simp [moveBy]
  obtain ⟨len,finish,read,both⟩ := ok
  have ex := finish h (Nat.le_of_eq sz)
  have ne : path h (write true) ≠ path h (write false) := by
    intro eq
    have no := both h (Nat.le_of_eq sz) true
    rw [eq,both h (Nat.le_of_eq sz) false] at no
    contradiction
  rcases must_touch h m _ _ sz (len _) (len _) (ex _) (ex _) ne with a|a
  · exact .inl (at_edge h b m _ e (len _) (ex _) a)
  · exact .inr (at_edge h b m _ e (len _) (ex _) a)

/-- The writer has no access to the initial balance. A reader
with the whole timed record still forces the same pair of words. -/
theorem only_pair {m : Nat} {write : Bool → List Bool} (ok : Uniform m (2*m) write) :
    write = reflect m ∨ write = fun b => reflect m (!b) := by
  have diff : reflect m true ≠ reflect m false := by
    have b := budget ok
    cases m with
    | zero => omega
    | succ n => simp [reflect,alternate,List.cons_append]
  rcases contains ok true with a|a <;> rcases contains ok false with c|c
  · exact (diff (a.symm.trans c)).elim
  · left; funext b; cases b <;> assumption
  · right; funext b; cases b <;> assumption
  · exact (diff (a.symm.trans c)).elim

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
