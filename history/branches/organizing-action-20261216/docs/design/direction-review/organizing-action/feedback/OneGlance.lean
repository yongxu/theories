import TwoUnits

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! The second page may show which movement just ended.
The writer can ask whether anything remains there. This query
will only be available after the decision to take over. -/

def surface (c : Bool) (s : Desk) (xs : List Bool) :=
  (port (visits c s xs).pages.next).isSome

theorem still_there (c : Bool) (s : Desk) (l : Nat)
    (old : size s.pages.previous = l) (new : size s.pages.next = 0) (pos : 0 < l) :
    ∀ xs : List Bool,
      size (visits c s xs).pages.next = if xs.length % 2 = 1 then l-1 else 0
  | [] => new
  | [b] => by
    simp only [visits,once,episode,(fields ..).2,mark_size,old,Nat.add_zero]; rfl
  | a::b::xs => by
    have pair : size (once c b (once c a s)).pages.previous = l ∧
        size (once c b (once c a s)).pages.next = 0 := by
      have ok := pages c s l old new pos [a,b] (by simp)
      exact ⟨ok.1,ok.2.1⟩
    rw [visits,visits,still_there c _ l pair.1 pair.2 pos,List.length_cons,List.length_cons]
    split <;> split <;> first | rfl | omega

theorem readable {w : Work} (window : Window w) (c : Bool) (xs : List Bool) :
    surface c window.desk xs = decide (1 < size w.u ∧ xs.length%2 = 1) := by
  have amount := still_there c window.desk _ window.prev window.next (by have := w.odd; omega) xs
  rw [surface,Bool.eq_iff_iff,decide_eq_true_eq,Option.isSome_iff_ne_none,Ne,silent,amount]
  split <;> omega

/-- A bit available only to the worker after taking the next turn.
Identical alternatives need no reading. -/
abbrev Ending := Bool → List Bool
def look (u : Ending) : Nat := if u false = u true then 0 else 1
abbrev Choose := Bool → Writer

def Uses (f : Choose) (h : H) (b : Bool) (p : Plan) (page : Bool)
    (q k n a t : Nat) :=
  let xs := run h p
  cost h p ≤ q ∧ xs.length ≤ k ∧ elapsed h p ≤ a ∧ port (walk h xs) ≠ none ∧
  ∃ u : Ending, (∀ z, Fires (f z) (voices h xs) (b,u z)) ∧
    BackAt h xs (u page) ∧ xs.length + (u page).length ≤ n ∧
    elapsed h p + look u + (u page).length ≤ t

def OnPage (w : Work) (m q k n a t : Nat) (p : Bool → Plan) :=
  ∃ f : Choose, ∀ window : Window w, size window.desk.ear ≤ m → ∀ d : H,
    let c := wire d
    let out := p (!c)
    Uses f window.desk.ear (!c) out (surface c window.desk (run window.desk.ear out)) q k n a t

theorem no_trace {w : Work} {m q k n a t : Nat} {p : Bool → Plan} (one : size w.u ≤ 1)
    (ok : OnPage w m q k n a t p) : Transfer m k n (perform p) := by
  obtain ⟨f,all⟩ := ok
  refine ⟨f false,?_⟩
  intro h sm b
  have use := all (windowAt w h) sm (route b)
  simp only [readable,route_sign,show (windowAt w h).desk.ear = h from rfl,
    Nat.not_lt.mpr one,false_and,decide_false] at use
  obtain ⟨_,early,_,live,u,go,back,room,_⟩ := use
  exact ⟨early,live,u false,go false,back,room⟩

/-! Verify decisions on reachable records, including every earlier
prefix. The reduction to five tests covers all starting histories
of magnitude at most two, by equality of their outside values. -/

theorem same_plan {h g : H} (eq : outside h = outside g) (p : Plan) :
    run h p = run g p ∧ cost h p = cost g p := by
  induction p generalizing h g with
  | done => exact ⟨rfl,rfl⟩
  | put b p ih =>
    obtain ⟨a,d⟩ := ih (h:=hit h b) (g:=hit g b) (by rw [hit_outside,hit_outside,eq])
    rw [run,run,cost,cost,a,d]; exact ⟨rfl,rfl⟩
  | ask p q ip iq =>
    rw [run,run,cost,cost,read_outside,read_outside,eq,(ip eq).1,(ip eq).2,(iq eq).1,(iq eq).2]
    exact ⟨rfl,rfl⟩

def oddPage (h : H) (p : Plan) := decide ((run h p).length%2 = 1)

theorem same_trial {h g : H} (eq : outside h = outside g)
    (f : Choose) (b : Bool) (p : Plan) (q k n a t : Nat) :
    Uses f h b p (oddPage h p) q k n a t ↔ Uses f g b p (oddPage g p) q k n a t := by
  simp only [Uses,oddPage,elapsed,BackAt,voices,read_outside,(same_plan eq _).1,(same_plan eq _).2,
    eq_walk eq,eq_path eq,eq]

abbrev Confirm (f : Writer) (xs : List Bool) (i : Instruction) :=
  f xs = some i ∧ (List.range xs.length).all (fun j => decide (f (xs.take j) = none)) = true

theorem confirmed {f : Writer} {xs : List Bool} {i : Instruction}
    (ok : Confirm f xs i) : Fires f xs i := by
  refine ⟨ok.1,?_⟩
  intro u a v eq
  have room : u.length < xs.length := by rw [eq,List.length_append,List.length_cons]; omega
  have wait := of_decide_eq_true (List.all_eq_true.mp ok.2 u.length (List.mem_range.mpr room))
  rwa [eq,List.take_append_length] at wait

def selected (f : Choose) (xs : List Bool) : Ending :=
  fun z => ((f z xs).getD (false,[])).2

abbrev Trial (f : Choose) (h : H) (b : Bool) (p : Plan) (q k n a t : Nat) :=
  let xs := run h p
  let seen := voices h xs
  let u := selected f seen
  let rest := u (oddPage h p)
  cost h p ≤ q ∧ xs.length ≤ k ∧ elapsed h p ≤ a ∧ port (walk h xs) ≠ none ∧
  Confirm (f false) seen (b,u false) ∧ Confirm (f true) seen (b,u true) ∧
  outside (walk h (xs++rest)) = outside h ∧ xs.length + rest.length ≤ n ∧
  elapsed h p + look u + rest.length ≤ t

theorem tested {f : Choose} {g h : H} {b : Bool} {p : Plan} {q k n a t : Nat}
    (eq : outside h = outside g) (ok : Trial f g b p q k n a t) :
    Uses f h b p (oddPage h p) q k n a t := by
  rw [same_trial eq]
  obtain ⟨cheap,soon,time,live,a,d,back,short,paid⟩ := ok
  refine ⟨cheap,soon,time,live,selected f (voices g (run g p)),?_,back,short,paid⟩
  intro z
  cases z
  · exact confirmed a
  · exact confirmed d

theorem five (h : H) (bound : size h ≤ 2) :
    outside h = outside [] ∨ outside h = outside (mark true) ∨ outside h = outside (mark false) ∨
    outside h = outside (edge true) ∨ outside h = outside (edge false) := by
  change outside h = 0 ∨ outside h = 1 ∨ outside h = -1 ∨ outside h = 2 ∨ outside h = -2
  unfold size at bound; omega

/-! At bound two, one glance at work left by an earlier
participant recovers the shortest handoff. The writer already
knows both the moment and the job before looking. -/

def briefPlan (b : Bool) : Plan := .ask (line [b,b,b]) (seek b 1)

def glance (z : Bool) : Writer := fun xs =>
  match xs with
  | [s,t] => if s = t then some (!s,if z then [!s] else []) else none
  | _ => takeNow 2 xs

theorem one_glance (h : H) (sm : size h ≤ 2) (b : Bool) :
    Uses glance h b (briefPlan b) (oddPage h (briefPlan b)) 2 3 4 5 6 := by
  rcases five h sm with e|e|e|e|e <;> apply tested e <;> cases b <;> decide +kernel

theorem from_page {w : Work} {m q k n a t : Nat} {p : Bool → Plan} {f : Choose}
    (left : 1 < size w.u)
    (ok : ∀ h, size h ≤ m → ∀ b, Uses f h b (p b) (oddPage h (p b)) q k n a t) :
    OnPage w m q k n a t p := by
  refine ⟨f,?_⟩
  intro window sm d
  dsimp only
  simp only [readable,left,true_and]
  exact ok _ sm _

theorem necessary_page {w : Work} {q k n a t : Nat} {p : Bool → Plan}
    (fast : k ≤ 3 ∨ n ≤ 5) (ok : OnPage w 2 q k n a t p) : 1 < size w.u := by
  by_cases low : size w.u ≤ 1
  · obtain ⟨early,late⟩ := two_obstruction (by decide : 2 ≤ 2) (no_trace low ok)
    omega
  · omega

theorem material_boundary (w : Work) :
    (∃ p, OnPage w 2 2 3 4 5 6 p) ↔ 1 < size w.u :=
  ⟨fun ⟨_,ok⟩ => necessary_page (.inl (by decide)) ok,
    fun left => ⟨briefPlan,from_page left one_glance⟩⟩

/-- The sign can remain unchanged while the physical support varies. -/
def priorJob (n : Nat) : Work where
  u := buildUp (mark true) (2*n)
  v := mark true
  positive := by rw [even_growth _ (by simp [mark_sign]),mark_sign]
  inner := mark_sign _
  short := by rw [(grows ..).2]; omega
  odd := by rw [(grows ..).2,mark_size]; omega

theorem previous_length (n : Nat) : size (priorJob n).u = 2*n+1 := by
  dsimp only [priorJob]; rw [(grows ..).2,mark_size]; omega

/-! Information that first reaches the writer after taking over
cannot advance the choice of the job. Even if restoration is made
as short as physically possible, the old bounds still hold. -/

theorem after_taking {w : Work} {m q k n a t : Nat} {p : Bool → Plan}
    (ok : OnPage w m q k n a t p) :
    (∀ b, Affordable m q (p b)) ∧ Billed false m k n p ∧ Billed true m a t p := by
  obtain ⟨f,use⟩ := ok
  have go (h : H) (sm : size h ≤ m) (b : Bool) := use (windowAt w h) sm (route b)
  simp only [route_sign,show ∀ h, (windowAt w h).desk.ear = h from fun _ => rfl] at go
  refine ⟨fun b h sm => (go h sm b).1,⟨signalOf (f false),persistent _,?_⟩,
    ⟨signalOf (f false),persistent _,?_⟩⟩
  · intro h sm b
    obtain ⟨_,early,_,_,_,now,back,steps,_⟩ := go h sm b
    exact ⟨early,Nat.le_trans (Nat.add_le_add_left (residual_min back) _) steps,fired (now false)⟩
  · intro h sm b
    obtain ⟨_,_,early,_,_,now,back,_,ticks⟩ := go h sm b
    have bound := residual_min back
    refine ⟨early,?_,fired (now false)⟩
    change elapsed h (p b) + _ ≤ t; omega

theorem page_limits {w : Work} {m q k n a t : Nat} {p : Bool → Plan}
    (ok : OnPage w m q k n a t p) (le : a ≤ t) :
    Price m q (min k (2*(n/2))) (2*(n/2)) ∧ 2*m+1 ≤ a ∧ 3*m ≤ t := by
  obtain ⟨cheap,steps,ticks⟩ := after_taking ok
  obtain ⟨_,early,_,late,_⟩ := one_clock_bound (reclaim_time le ticks)
  exact ⟨price (recovered steps cheap),early,late⟩

theorem optimal_glance {w : Work} {q k n a t : Nat} {p : Bool → Plan}
    (ok : OnPage w 2 q k n a t p) (le : a ≤ t) :
    3 ≤ k ∧ 4 ≤ n ∧ 5 ≤ a ∧ 6 ≤ t ∧ (k = 3 ∨ n = 4 → 2 ≤ q) := by
  obtain ⟨bounds,early,late⟩ := page_limits ok le
  unfold Price Budget at bounds
  omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
