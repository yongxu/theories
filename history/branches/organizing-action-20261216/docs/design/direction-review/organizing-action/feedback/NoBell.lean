import LastLive

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! The first worker stops from its own movements and silence
checks. The second worker gets no signal of that choice. -/

def seek (b : Bool) : Nat → Plan
  | 0 => line [b,b]
  | i+1 => .put b (.ask (line [b]) (seek (!b) i))

theorem seek_cost (h : H) (b : Bool) (i : Nat) : cost h (seek b i) ≤ i := by
  induction i generalizing h b with
  | zero => rw [seek,cost_line]; omega
  | succ i ih =>
    rw [seek,cost,cost,cost_line]
    have bound := ih (hit h b) (!b)
    split <;> omega

theorem search_away (h : H) (b : Bool) (i : Nat) (on : port h = some b) :
    run h (seek b i) = twiceLast b i := by
  induction i generalizing h b with
  | zero => exact run_line h _
  | succ i ih =>
    have active := away h b on
    rw [seek,run,run,active,if_neg (by simp),ih _ _ active,twiceLast]

theorem search_toward (h : H) (b : Bool) (i j : Nat) (on : port h = some (!b))
    (amount : size h = j+1) (room : j ≤ i) :
    run h (seek b i) = twiceLast b j := by
  induction i generalizing h b j with
  | zero => rw [show j=0 by omega]; exact run_line h _
  | succ i ih =>
    obtain ⟨count,next⟩ := into h b on
    rw [seek,run,run]
    cases j with
    | zero =>
      rw [if_pos ((silent _).mpr (by omega)),run_line]; rfl
    | succ j =>
      have live : port (hit h b) ≠ none := by rw [Ne,silent]; omega
      rw [if_neg live,ih _ _ j (by rw [Bool.not_not,next live]) (by omega) (by omega),twiceLast]

/-- The parameter i leaves room for the two special starts.
The largest possible starting magnitude is i+2. -/
def yieldPlan (i : Nat) (b : Bool) : Plan :=
  .ask (line (nearWord b)) (.put b (.ask (line [b,b,!b]) (seek (!b) i)))

theorem yield_bill (i : Nat) (b : Bool) (h : H) :
    cost h (yieldPlan i b) ≤ i+2 := by
  rw [yieldPlan,cost,cost_line,cost,cost,cost_line]
  have paid := seek_cost (hit h b) (!b) i
  split
  · omega
  · split <;> omega

theorem yield_near (h : H) (b : Bool) (i : Nat) (on : outside h = 0 ∨ outside h = -unit b) :
    run h (yieldPlan i b) = nearWord b := by
  rw [yieldPlan,run,run_line,run,run,run_line]
  split
  · rfl
  next live =>
    have y := on.resolve_left (by rw [← sign_none,← read_outside]; exact live)
    have z : port (hit h b) = none := by
      rw [read_outside,sign_none,hit_outside,y]; unfold unit; omega
    rw [if_pos z]; rfl

theorem yield_away (h : H) (b : Bool) (i : Nat) (on : port h = some b) :
    run h (yieldPlan i b) = twiceLast b (i+1) := by
  have active := away h b on
  rw [yieldPlan,run,on,if_neg (by simp),run,run,active,if_neg (by simp),
    search_away _ _ _ active,twiceLast]

theorem yield_toward (h : H) (b : Bool) (i j : Nat) (on : port h = some (!b))
    (amount : size h = j+2) (room : j ≤ i) :
    run h (yieldPlan i b) = twiceLast b (j+1) := by
  obtain ⟨count,next⟩ := into h b on
  have live : port (hit h b) ≠ none := by rw [Ne,silent]; omega
  rw [yieldPlan,run,on,if_neg (by simp),run,run,if_neg live,
    search_toward _ _ _ j (by rw [Bool.not_not,next live]) (by omega) room,twiceLast]

/-! On every visit the new writer takes over at the visitor's
last delivery, using only the live signs up to that instant. -/

theorem take_away (h : H) (b : Bool) (i : Nat) (on : port h = some b) :
    Takes (takeNow (i+2)) h b (run h (yieldPlan i b)) (max 4 (i+3)) (max 6 (2*(i+2))) := by
  rw [yield_away _ _ _ on]
  obtain ⟨seen,live⟩ := forward b (i+1) h on
  obtain ⟨first,last⟩ := last_size b (i+1)
  refine ⟨by omega,live,home b (i+1),?_,back_home ..,by omega⟩
  rw [seen]
  exact waits_for_last b (i+2)

theorem take_toward (h : H) (b : Bool) (i j : Nat) (on : port h = some (!b))
    (amount : size h = j+2) (room : j ≤ i) :
    Takes (takeNow (i+2)) h b (run h (yieldPlan i b)) (max 4 (i+3)) (max 6 (2*(i+2))) := by
  rw [yield_toward _ _ _ _ on amount room]
  obtain ⟨seen,live⟩ := turn_back b (j+1) h on amount
  obtain ⟨first,last⟩ := last_size b (j+1)
  refine ⟨by omega,live,home b (j+1),?_,back_home ..,by omega⟩
  rw [seen]
  have act := takes_repeat (!b) (j+1) (i+2) (by omega) (by omega)
  rwa [Bool.not_not] at act

theorem no_bell (h : H) (b : Bool) (i : Nat) (small : size h ≤ i+2) :
    Takes (takeNow (i+2)) h b (run h (yieldPlan i b)) (max 4 (i+3)) (max 6 (2*(i+2))) := by
  by_cases same : port h = some b
  · exact take_away h b i same
  by_cases close : size h ≤ 1
  · have lit : outside h = 0 ∨ outside h = -unit b := by
      rw [read_outside] at same
      unfold size at close
      unfold sign at same
      cases b <;> unfold unit <;> simp at * <;>
        repeat' first | omega | split at same | contradiction | simp at same
    rw [yield_near _ _ _ lit]
    exact near_take _ _ _ lit
  · have live : port h = some (!b) := by
      have n : port h ≠ none := by rw [Ne,silent]; omega
      rcases y : port h with _|(_|_) <;> cases b <;> first | rfl | contradiction
    exact take_toward h b i (size h-2) live (by omega) (by omega)

theorem at_two : Offered 2 2 4 6 (yieldPlan 0) :=
  ⟨⟨takeNow 2,fun h small b => no_bell h b 0 small⟩,fun b h _ => yield_bill 0 b h⟩

theorem unannounced (m : Nat) (big : 3 ≤ m) :
    Offered m m (m+1) (2*m) (yieldPlan (m-2)) := by
  have claim (i : Nat) : Offered (i+2) (i+2) (max 4 (i+3)) (max 6 (2*(i+2))) (yieldPlan i) :=
    ⟨⟨takeNow _,fun h small b => no_bell h b i small⟩,fun b h _ => yield_bill i b h⟩
  have ok := claim (m-2)
  rwa [show m-2+2=m by omega,show max 4 (m-2+3)=m+1 by omega,
    show max 6 (2*m) = 2*m by omega] at ok

theorem unannounced_time (m : Nat) (big : 3 ≤ m) :
    Timely m (2*m+1) (3*m) (yieldPlan (m-2)) := by
  have ok := combine (by omega : m+1 ≤ 2*m) (unannounced m big)
  rwa [show m+1+m=2*m+1 by omega,show 2*m+m=3*m by omega] at ok

/-! The last delivery must be live. Derive this from a writer
waiting before every actual movement, without building an end
test into the definition of waiting. -/

def AtDelivery (f : Writer) (h : H) (xs : List Bool) (i : Instruction) :=
  f [] = none ∧ f (voices h xs) = some i ∧
  ∀ j, j < xs.length → f (voices h (xs.take j)) = none

theorem lived (h : H) (xs : List Bool) (u : List Bool) (a : Bool) (v : List Bool)
    (eq : voices h xs = u++a::v) : u = [] ∨ ∃ j, j < xs.length ∧ voices h (xs.take j) = u := by
  induction xs generalizing h u with
  | nil =>
    have le := List.length_filterMap_le id (path h [])
    rw [path_size,List.length_nil] at le
    change (voices h []).length ≤ _ at le
    rw [eq,List.length_append,List.length_cons] at le
    exact .inl (List.eq_nil_of_length_eq_zero (by omega))
  | cons b xs ih =>
    rw [voice_cons] at eq
    cases on : port h with
    | none =>
      rw [on] at eq
      rcases ih _ _ eq with empty|⟨j,short,yes⟩
      · exact .inl empty
      · exact .inr ⟨j+1, Nat.succ_lt_succ short,by rw [List.take_succ_cons,voice_cons,on]; exact yes⟩
    | some c =>
      rw [on] at eq
      cases u with
      | nil => exact .inl rfl
      | cons d us =>
        change c :: voices (hit h b) xs = d :: (us++a::v) at eq
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        right
        rcases ih _ _ tail with rfl|⟨j,short,yes⟩
        · refine ⟨0,Nat.zero_lt_succ _,?_⟩
          change [port h].filterMap id = _
          rw [on]; rfl
        · refine ⟨j+1,Nat.succ_lt_succ short,?_⟩
          rw [List.take_succ_cons,voice_cons,on]
          exact congrArg (c :: ·) yes

theorem live_ending (h : H) (xs : List Bool) (b : Bool) (ys : List Bool) :
    voices h (xs++b::ys) = voices h xs ++ voices (hit (walk h xs) b) ys := by
  rw [voices,path_append,path_cons,voices,voices,
    show path h xs = front h xs ++ [port (walk h xs)] from rfl,← List.filterMap_append,
    List.append_assoc]; rfl

theorem earlier (h : H) (xs : List Bool) (j : Nat) (small : j < xs.length)
    (last : port (walk h xs) ≠ none) :
    ∃ a v, voices h xs = voices h (xs.take j) ++ a::v := by
  let u := xs.take j
  have ne : xs.drop j ≠ [] := by simp; omega
  obtain ⟨b,ys,cut⟩ := List.exists_cons_of_ne_nil ne
  have eq : xs = u ++ b::ys := by rw [← cut]; exact (List.take_append_drop ..).symm
  change ∃ a v, voices h xs = voices h u ++ a::v
  rw [eq,live_ending]
  rw [eq,walk_append,walk_cons] at last
  let g := hit (walk h u) b
  have live : voices g ys ≠ [] := by
    obtain ⟨a,on⟩ := Option.ne_none_iff_exists'.mp last
    unfold g voices
    rw [path,List.filterMap_append,on]
    simp
  obtain ⟨a,v,split⟩ := List.exists_cons_of_ne_nil live
  exact ⟨a,v,congrArg (voices h u ++ ·) split⟩

theorem on_the_last (f : Writer) (h : H) (xs : List Bool) (i : Instruction) :
    AtDelivery f h xs i ↔ port (walk h xs) ≠ none ∧ Fires f (voices h xs) i := by
  constructor
  · rintro ⟨empty,yes,wait⟩
    refine ⟨?_,yes,?_⟩
    · intro silent
      rcases List.eq_nil_or_concat xs with rfl|⟨u,b,eq⟩
      · change f ([port h].filterMap id) = some i at yes
        change port h = none at silent
        rw [silent] at yes; change f [] = some i at yes
        rw [empty] at yes; contradiction
      · rw [List.concat_eq_append] at eq
        rw [eq,live_ending] at yes
        rw [eq,walk_append,walk_cons] at silent
        have drop : voices (hit (walk h u) b) [] = [] := by
          change [port (walk _ [])].filterMap id = _
          rw [silent]; rfl
        have prev := wait u.length (by rw [eq]; simp)
        rw [eq,List.take_append_length] at prev
        rw [drop,List.append_nil,prev] at yes
        contradiction
    · intro u a v eq
      rcases lived h xs u a v eq with rfl|⟨j,small,rfl⟩
      · exact empty
      · exact wait j small
  · rintro ⟨live,yes,wait⟩
    refine ⟨?_,yes,?_⟩
    · have ne : voices h xs ≠ [] := by
        obtain ⟨a,on⟩ := Option.ne_none_iff_exists'.mp live
        rw [voices,path,List.filterMap_append,on]; simp
      obtain ⟨a,v,eq⟩ := List.exists_cons_of_ne_nil ne
      exact wait [] a v eq
    · intro j small
      obtain ⟨a,v,eq⟩ := earlier h xs j small live
      exact wait _ a v eq

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
