import NoBell
import LastJob

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! The new worker carries the rest through its own straight
outlet. A local reading tells the writer when to stop clearing
the old work. No one has to tell the writer when the visitor is done. -/

def settle (h : H) : H × Nat :=
  if _z : port h = none then (h,0)
  else
    let (g,n) := settle (spend h)
    (g,n+1)
termination_by size h
decreasing_by
  have live := mt (silent h).mpr _z
  rw [spend_size]; omega

theorem local_clear (h : H) : settle h = (drain h (size h),size h) := by
  generalize amount : size h = n
  induction n generalizing h with
  | zero => rw [settle,dif_pos ((silent _).mpr amount)]; rfl
  | succ n ih =>
    have live : port h ≠ none := by rw [Ne,silent]; omega
    rw [settle,dif_neg live,ih (spend h) (by rw [spend_size,amount]; omega),drain_succ]

/-- Same amounts on both pages, same ear and service account.
We never require the sign histories on the pages to coincide. -/
def Alike (s t : Desk) :=
  size s.pages.previous = size t.pages.previous ∧ size s.pages.next = size t.pages.next ∧
    s.ear = t.ear ∧ s.extra = t.extra

theorem equivalent_job (s t : Desk) (a b x : Bool) (same : Alike s t) :
    Alike (once a x s) (once b x t) := by
  obtain ⟨old,new,ear,extra⟩ := same
  rw [Alike,receives,receives,ear]
  simp only [once,episode,(fields ..).1,(fields ..).2,mark_size,Nat.zero_min,payment,old,new,
    extra,and_self]

theorem divided (s : Desk) (a : Bool) (xs ys : List Bool) :
    Alike (visits false (visits a s xs) ys) (visits a s (xs++ys)) := by
  have both (s t : Desk) (same : Alike s t) :
      Alike (visits false s ys) (visits a t ys) := by
    induction ys generalizing s t with
    | nil => exact same
    | cons b ys ih => exact ih _ _ (equivalent_job _ _ _ _ _ same)
  have join (s : Desk) : visits a s (xs++ys) = visits a (visits a s xs) ys := by
    induction xs generalizing s with
    | nil => rfl
    | cons b xs ih => exact ih _
  rw [join]
  exact both _ _ ⟨rfl,rfl,rfl,rfl⟩

def nextDesk (s : Desk) (a : Bool) (xs ys : List Bool) :=
  let t := visits false (visits a s xs) ys
  { t with ear := (settle t.ear).1 }

theorem split_handoff {w : Work} (window : Window w) (a : Bool) (xs ys : List Bool)
    (back : BackAt window.desk.ear xs ys) :
    let t := visits false (visits a window.desk xs) ys
    Ready (nextDesk window.desk a xs ys) (size w.u) ∧
    t.extra = window.desk.extra ∧ outside t.ear = outside window.desk.ear ∧
    (settle t.ear).2 = size window.desk.ear := by
  obtain ⟨⟨old,new,clear⟩,extra,due⟩ := handoff window a (xs++ys) back
  obtain ⟨left,right,same,account⟩ := divided window.desk a xs ys
  dsimp only [restDesk] at old new clear
  dsimp only [nextDesk,Ready]
  rw [local_clear,same,left,right,account,old,new,clear,extra,due,(actual ..).1]
  exact ⟨⟨rfl,rfl,rfl⟩,rfl,back,rfl⟩

/-! The visitor sets down the first part. The writer takes the
next movement, issues the remaining signs from its own connection
and commits the last job. The writer starts the local clearing loop. -/

def LocalTurn (serial : Bool) (m k n : Nat) (p : Bool → Plan) :=
  ∃ f : Writer, ∀ h, size h ≤ m → ∀ b,
    let xs := run h (p b)
    spent serial h (p b) ≤ k ∧ port (walk h xs) ≠ none ∧
    ∃ u, Fires f (voices h xs) (b,u) ∧ BackAt h xs u ∧ spent serial h (p b) + u.length ≤ n

abbrev Worker := List Bool → Option (H × List Bool)

def Begins (serial : Bool) (w : Work) (m k n : Nat) (p : Bool → Plan) :=
  ∃ worker : Worker, ∀ window : Window w, size window.desk.ear ≤ m → ∀ d : H,
    let c := wire d
    let out := p (!c)
    let xs := run window.desk.ear out
    spent serial window.desk.ear out ≤ k ∧
    worker [] = none ∧
    (∀ j, j < xs.length → worker (record c window.desk (xs.take j)) = none) ∧
    ∃ job u, worker (record c window.desk xs) = some (job,u) ∧
      outside (visits false (visits c window.desk xs) u).ear = outside window.desk.ear ∧
      spent serial window.desk.ear out + u.length ≤ n ∧
      size job = size w.u ∧ size (together w (nextDesk window.desk c xs u) d job).ear = 0

def writeNow (w : Work) (f : Writer) : Worker :=
  fun seen => (f seen).map (fun i => (script w i.1,i.2))

def readJob (work : Worker) : Writer :=
  fun seen => (work seen).map (fun i => ((port i.1).getD false,i.2))

theorem start_work {s : Bool} {m k n : Nat} {p : Bool → Plan} (w : Work)
    (ok : LocalTurn s m k n p) : Begins s w m k n p := by
  obtain ⟨f,yes⟩ := ok
  refine ⟨writeNow w f,?_⟩
  intro window sm d
  let b := !wire d
  let xs := run window.desk.ear (p b)
  obtain ⟨early,live,u,go,ret,late⟩ := yes window.desk.ear sm b
  obtain ⟨empty,here,wait⟩ := (on_the_last f _ xs _).mpr ⟨live,go⟩
  obtain ⟨ready,_,same,_⟩ := split_handoff window (wire d) xs u ret
  obtain ⟨_,mag,sign⟩ := written w b
  refine ⟨early,by rw [writeNow,empty]; rfl,?_,script w b,u,?_,same,late,mag,?_⟩
  · intro j short
    rw [record_eq,writeNow,wait j short]; rfl
  · rw [record_eq,writeNow,here]; rfl
  · rw [first_use _ _ ready _ _ mag,sign,if_pos rfl]

theorem read_work {s : Bool} {w : Work} {m k n : Nat} {p : Bool → Plan}
    (ok : Begins s w m k n p) : LocalTurn s m k n p := by
  obtain ⟨worker,works⟩ := ok
  refine ⟨readJob worker,?_⟩
  intro h sm b
  have test := works (windowAt w h) sm (route b)
  simp only [route_sign,record_eq,show (windowAt w h).desk.ear = h from rfl] at test
  obtain ⟨early,empty,wait,job,u,here,ret,late,mag,good⟩ := test
  have back : BackAt h (run h (p b)) u := by
    rw [(actual ..).1,(actual ..).1] at ret
    rw [BackAt,walk_append]; exact ret
  have ready := (split_handoff (windowAt w h) (wire (route b)) _ u back).1
  rw [first_use _ _ ready _ _ mag,route_sign] at good
  have sign : port job = some b := by split at good <;> first | assumption | contradiction
  have fires : AtDelivery (readJob worker) h (run h (p b)) (b,u) := by
    refine ⟨by rw [readJob,empty]; rfl,?_,?_⟩
    · simp [readJob,here,sign]
    · intro j short; rw [readJob,wait j short]; rfl
  obtain ⟨on,now⟩ := (on_the_last ..).mp fires
  exact ⟨early,on,u,now,back,late⟩

theorem begins_iff (w : Work) (m k n : Nat) (p : Bool → Plan) :
    Begins false w m k n p ↔ Transfer m k n (perform p) :=
  ⟨fun ok => read_work ok,fun ok => start_work w ok⟩

theorem begins_time (w : Work) (m a t : Nat) (p : Bool → Plan) (le : a ≤ t) :
    Begins true w m a t p ↔ Timely m a t p :=
  ⟨fun ok => ⟨le,read_work ok⟩,fun ok => start_work w ok.2⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
