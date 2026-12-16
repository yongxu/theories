import OneGlance

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! Run the chosen suffix on the very desk the visitor leaves.
Carry that desk unaltered to the next visitor. The receiver may
still have old work throughout this sequence. -/

def deliver (p : Bool → Plan) (f : Choose) (s : Desk) (d : H) :=
  let c := wire d
  let xs := run s.ear (p (!c))
  let u := selected f (record c s xs)
  visits false (visits c s xs) (u (surface c s xs))

def Successive (p : Bool → Plan) (f : Choose) (s : Desk) (d : H)
    (q k n a t : Nat) :=
  let c := wire d
  let out := p (!c)
  let xs := run s.ear out
  let u := selected f (record c s xs)
  let suffix := u (surface c s xs)
  (∀ z, AtDelivery (f z) s.ear xs (!c,u z)) ∧
  cost s.ear out ≤ q ∧ xs.length ≤ k ∧ xs.length + suffix.length ≤ n ∧
  elapsed s.ear out ≤ a ∧ elapsed s.ear out + look u + suffix.length ≤ t

theorem complete_visit {w : Work} (win : Window w) (d : H)
    {p : Bool → Plan} {f : Choose} {q k n a t : Nat}
    (ok : let c := wire d
          let out := p (!c)
          Uses f win.desk.ear (!c) out (surface c win.desk (run win.desk.ear out)) q k n a t) :
    Successive p f win.desk d q k n a t ∧
    ∃ next : Window w, deliver p f win.desk d = next.desk ∧
      outside next.desk.ear = outside win.desk.ear ∧ next.desk.extra = win.desk.extra := by
  let c := wire d
  let xs := run win.desk.ear (p (!c))
  obtain ⟨cheap,short,early,live,u,now,ret,len,late⟩ := ok
  have choice : selected f (record c win.desk xs) = u := by
    funext z
    rw [record_eq,selected,(now z).1]; rfl
  let v := u (surface c win.desk xs)
  let out := visits false (visits c win.desk xs) v
  obtain ⟨ready,account,same,_⟩ := split_handoff win c xs v ret
  refine ⟨?_,⟨out,ready.1,ready.2.1⟩,?_,same,account⟩
  · unfold Successive
    dsimp only
    rw [choice]
    exact ⟨fun z => (on_the_last ..).mpr ⟨live,now z⟩,cheap,short,len,early,late⟩
  · unfold deliver
    dsimp only
    rw [choice]

def series (p : Bool → Plan) (f : Choose) (s : Desk) (ds : List H) :=
  ds.foldl (deliver p f) s

/-- Arbitrarily many visitors, each with a new private line.
The guarantees apply on any actual prefix before the next one.
No resetting or settling procedure occurs in series. -/
theorem again {w : Work} {m q k n a t : Nat} {p : Bool → Plan}
    (ok : OnPage w m q k n a t p) :
    ∃ f, ∀ win : Window w, size win.desk.ear ≤ m → ∀ ds : List H,
      ∃ next : Window w, series p f win.desk ds = next.desk ∧
        outside next.desk.ear = outside win.desk.ear ∧ next.desk.extra = win.desk.extra ∧
        ∀ d, Successive p f next.desk d q k n a t := by
  obtain ⟨f,use⟩ := ok
  refine ⟨f,?_⟩
  intro win sm ds
  induction ds generalizing win with
  | nil => exact ⟨win,rfl,rfl,rfl,fun d => (complete_visit (p:=p) win d (use win sm d)).1⟩
  | cons d ds ih =>
    obtain ⟨_,current,eq,ret,account⟩ := complete_visit (p:=p) win d (use win sm d)
    have small : size current.desk.ear ≤ m := by rw [size,ret]; exact sm
    obtain ⟨last,seriesEq,back,paid,ready⟩ := ih current small
    refine ⟨last,?_,back.trans ret,paid.trans account,ready⟩
    rw [series,List.foldl_cons,eq]; exact seriesEq

/-! A trailing silence check by the first worker might race the
new writer. Inspect the actual sequence of actions, counting the
checks as well as the movements. -/

def actions (h : H) : Plan → List (Option Bool)
  | .done => []
  | .put b p => some b :: actions (hit h b) p
  | .ask p q => none :: (if port h = none then actions h p else actions h q)

theorem timeline (h : H) (p : Plan) :
    (actions h p).length = elapsed h p ∧ (actions h p).filterMap id = run h p := by
  induction p generalizing h with
  | done => exact ⟨rfl,rfl⟩
  | put b p ih =>
    obtain ⟨len,eq⟩ := ih (hit h b)
    simp only [actions,run,elapsed,List.length_cons,cost,len,List.filterMap_cons,id,eq]
    exact ⟨by omega,trivial⟩
  | ask p q ip iq =>
    rw [actions,elapsed,run,cost]
    split
    · simp only [List.length_cons,(ip h).1,List.filterMap_cons,id,(ip h).2,elapsed]
      exact ⟨by omega,trivial⟩
    · simp only [List.length_cons,(iq h).1,List.filterMap_cons,id,(iq h).2,elapsed]
      exact ⟨by omega,trivial⟩

def EndsMoving (h : H) (p : Plan) :=
  ∃ xs b, actions h p = xs ++ [some b]

theorem ends_put (h : H) (b : Bool) (p : Plan) (next : EndsMoving (hit h b) p) :
    EndsMoving h (.put b p) := by
  obtain ⟨xs,a,eq⟩ := next
  exact ⟨some b::xs,a,by rw [actions,eq,List.cons_append]⟩

theorem ends_ask (h : H) (p q : Plan) (yes : EndsMoving h p) (no : EndsMoving h q) :
    EndsMoving h (.ask p q) := by
  obtain ⟨xs,a,u⟩ := yes
  obtain ⟨ys,b,v⟩ := no
  rw [EndsMoving,actions]
  split
  · exact ⟨none::xs,a,by rw [u,List.cons_append]⟩
  · exact ⟨none::ys,b,by rw [v,List.cons_append]⟩

theorem seeking_ends (h : H) (b : Bool) (i : Nat) : EndsMoving h (seek b i) := by
  induction i generalizing h b with
  | zero => exact ⟨[some b],b,rfl⟩
  | succ i ih =>
    apply ends_put; apply ends_ask
    · exact ⟨[],b,rfl⟩
    · exact ih _ _

theorem no_final_test (h : H) (b : Bool) (i : Nat) :
    EndsMoving h (yieldPlan i b) ∧ EndsMoving h (briefPlan b) := by
  constructor
  · apply ends_ask
    · exact ⟨[some b,some b,some b],!b,rfl⟩
    · apply ends_put; apply ends_ask
      · exact ⟨[some b,some b],!b,rfl⟩
      · exact seeking_ends ..
  · apply ends_ask
    · exact ⟨[some b,some b],b,rfl⟩
    · exact seeking_ends ..

/-! Use the same local choice both to issue the rest of the
movements and to write the last job. If the writer is to begin
new work now, it also has to release the old balance. Give it
access to the receiver's port at this stage and bill each use. -/

theorem no_glance {m q k n : Nat} {p : Bool → Plan}
    (w : Work) (ok : Offered m q k n p) : OnPage w m q k n (k+q) (n+q) p := by
  obtain ⟨⟨f,use⟩,cheap⟩ := ok
  refine ⟨fun _ => f,?_⟩
  intro window sm d
  let b := !wire d
  obtain ⟨early,live,u,fire,back,late⟩ := use _ sm b
  have tests := cheap b _ sm
  unfold perform at early late
  refine ⟨tests,early,?_,live,fun _ => u,fun _ => fire,back,late,?_⟩
  · change elapsed _ (p b) ≤ _
    unfold elapsed; omega
  · rw [look,if_pos rfl]
    change elapsed _ (p b) + 0 + u.length ≤ _
    unfold elapsed; omega

/-- The writer starts this loop when its own suffix ends.
One sign reading selects both whether to stop and which
correction to apply. Its last reading finds silence. -/
def releaseCost (h : H) : Nat :=
  if _z : port h = none then 1 else releaseCost (spend h) + 2
termination_by size h
decreasing_by
  have live := mt (silent h).mpr _z
  rw [spend_size]; omega

theorem release_bill (h : H) : releaseCost h = 2 * size h + 1 := by
  generalize amount : size h = n
  induction n generalizing h with
  | zero => rw [releaseCost,dif_pos ((silent _).mpr amount)]
  | succ n ih =>
    have live : port h ≠ none := by rw [Ne,silent]; omega
    rw [releaseCost,dif_neg live,ih (spend h) (by rw [spend_size,amount]; omega)]; omega

def heardJob (w : Work) (p : Bool → Plan) (f : Choose) (s : Desk) (d : H) : H :=
  let c := wire d
  let xs := run s.ear (p (!c))
  script w ((f false (record c s xs)).getD (false,[])).1

def launch (s : Desk) : Desk := {s with ear := (settle s.ear).1}

theorem own_release {w : Work} (win : Window w) (d : H)
    {p : Bool → Plan} {f : Choose} {q k n a t : Nat}
    (ok : let c := wire d
          let out := p (!c)
          Uses f win.desk.ear (!c) out (surface c win.desk (run win.desk.ear out)) q k n a t) :
    let s := deliver p f win.desk d
    let job := heardJob w p f win.desk d
    Successive p f win.desk d q k n a t ∧
    releaseCost s.ear + job.length = 2*size win.desk.ear + 1 + size w.u ∧
    Ready (launch s) (size w.u) ∧ size job = size w.u ∧
    size (together w (launch s) d job).ear = 0 := by
  obtain ⟨billed,next,eq,ret,_⟩ := complete_visit (p:=p) win d ok
  obtain ⟨_,_,_,_,u,now,_⟩ := ok
  have job : heardJob w p f win.desk d = script w (!wire d) := by
    dsimp only [heardJob]
    rw [record_eq,(now false).1]; rfl
  have ready : Ready (launch next.desk) (size w.u) := by
    refine ⟨next.prev,next.next,?_⟩
    simp only [launch,local_clear,← sign_none,← read_outside,silent,drain_size,Nat.sub_self]
  obtain ⟨len,amount,meaning⟩ := written w (!wire d)
  dsimp only
  rw [job,eq]
  refine ⟨billed,?_,ready,amount,?_⟩
  · rw [release_bill,len,size,ret]; rfl
  · rw [first_use _ _ ready _ _ amount,meaning,if_pos rfl]

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
