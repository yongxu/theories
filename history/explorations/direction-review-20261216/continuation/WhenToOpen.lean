import DuringPreparation

/-!
The vote has a return trip. Preserve an already requested repeat, then
switch at the earliest free beat. Determine how much earlier the poll
must open and what is actually observable at that decision.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew.Together.During
open Composite Finset
open JointDecision.Attempts.Futures
open Handoff Handoff.Four Handoff.Four.Local
open RosterRevoke JointDecision
open Receipt (byDeadline Voter)
set_option maxRecDepth 4096

/-! A successful vote may coincide with a request whose immediate
repeat has yet to occur. Finish it before letting the old rule run. -/

/-- At beat zero read no contact. In the middle of a pair the answer
is already known. At the next beat both writes have happened. -/
def owed (s : Net) : Nat → Script M → Bool
  | 0,_ => false
  | _+1,[] => false
  | t+1,p::L =>
    if answer s p then
      if t = 0 then true else owed (act s p) (t-1) L
    else owed (act s p) t L

private theorem nextClear (s : Net) (t : Nat) (L : Script M) (pending : owed s t L = true) :
    owed s (t+1) L = false := by
  induction L generalizing s t with
  | nil => cases t <;> simp [owed] at pending
  | cons p L ih =>
    cases t with
    | zero => simp [owed] at pending
    | succ t =>
      cases h : answer s p
      · rw [owed,h,if_neg (by decide)] at pending ⊢
        exact ih _ _ pending
      cases t with
      | zero => simp [owed,h]
      | succ t =>
        rw [owed,h,if_pos rfl] at pending ⊢
        exact ih _ _ pending

private theorem skipDone (s : Net) (A B : Script M) (t : Nat) :
    owed s ((performed s A).length+t) (A++B) = owed (A.foldl act s) t B := by
  induction A generalizing s with
  | nil => simp [performed]
  | cons p A ih =>
    rw [List.cons_append,List.foldl_cons]
    cases h : answer s p
    · have e : (performed s (p::A)).length+t = (performed (act s p) A).length+t+1 := by
        simp only [performed,h,Bool.false_eq_true,if_false,List.cons_append,List.nil_append,List.length_cons]
        omega
      rw [e,owed,h,if_neg (by decide)]
      exact ih _
    have e : (performed s (p::A)).length+t = (performed (act s p) A).length+t+1+1 := by
      simp only [performed,h,if_true,List.cons_append,List.nil_append,List.length_cons]
      omega
    rw [e,owed,h,if_pos rfl,if_neg (by omega),Nat.add_sub_cancel]
    exact ih _

private theorem noDebt (s : Net) (A B : Script M) (off : quiet s A = true)
    (t : Nat) (le : t ≤ A.length) : owed s t (A++B) = false := by
  induction A generalizing s t with
  | nil => rw [show t = 0 from by simpa using le,owed]
  | cons p A ih =>
    cases t with
    | zero => rfl
    | succ t =>
      simp only [quiet,Bool.and_eq_true,Bool.not_eq_true'] at off
      rw [List.cons_append,owed,off.1,if_neg (by decide),act,off.1,if_neg (by decide)]
      exact ih _ off.2 _ (Nat.le_of_succ_le_succ le)

private theorem nextOk (r : Round) (R : List Round) :
    let s := (Shared.prior ++ script r).foldl act origin
    v ∈ s.scene.stock ∧ works s R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,finish,ok⟩ := (originalOrder r R).2.1
  rw [List.foldl_append]
  exact ⟨by rw [finish]; exact mem_insert_self ..,ok⟩

def debt (r : Round) (R : List Round) (t : Nat) :=
  owed origin t (Shared.prior ++ (r::R).flatMap script)

private theorem laterDebt (r : Round) (no : Change.second ∉ r.1) (R : List Round) (t : Nat) :
    debt r R (Receipt.finish r + t) =
      owed ((Shared.prior ++ script r).foldl act origin) t (R.flatMap script) := by
  rw [debt,List.flatMap_cons,← List.append_assoc,← Receipt.measured r no,skipDone]

private theorem twoFree (r : Round) (no : Change.second ∉ r.1) (R : List Round)
    (t : Nat) (low : Receipt.finish r ≤ t) (high : t < Receipt.finish r + 3) :
    debt r R t = false := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le low
  rw [laterDebt _ no]
  cases R with
  | nil => cases m <;> rfl
  | cons u R =>
    let s := (Shared.prior ++ script r).foldl act origin
    obtain ⟨_,off,_,prep,_⟩ := (nextOk r (u::R)).2
    let A := u.1.map Change.call
    let B := copies u.2
    let K := [(c,f)] ++ R.flatMap script
    have enough : 2 ≤ B.length := by
      unfold B
      cases u.2 <;> simp [copies]
    change owed s m ((u::R).flatMap script) = false
    rw [List.flatMap_cons,script,List.append_assoc,List.append_assoc]
    by_cases stop : m ≤ A.length
    · exact noDebt s A _ off m stop
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show A.length ≤ m by omega)
    have size : (performed s A).length = A.length := by
      have eq := passQuiet s A [] off
      simpa [performed] using congrArg List.length eq
    rw [hw,← size,skipDone]
    exact noDebt _ B K prep w (by omega)

/-- Place a genuine request at any later offset of at least three
beats. Only the length of the run of the first change varies. -/
private theorem canOwe (r : Round) (no : Change.second ∉ r.1) (m : Nat) :
    ∃ R, debt r R (Receipt.finish r + (m+3)) = true := by
  let u : Round := (List.replicate m Change.first,0)
  let s := (Shared.prior ++ script r).foldl act origin
  let A := u.1.map Change.call
  let B := copies 0
  obtain ⟨here,ok⟩ := nextOk r [u]
  have repeatNow := repeatFromHere ok here ((beforeFirst _).mpr (by simp [u]))
  obtain ⟨_,off,_,prep,_⟩ := ok
  have first : performed s (A++B) = A++B := by
    have endEq := passQuiet (A.foldl act s) B [] prep
    rw [passQuiet s A B off]
    simpa only [List.append_nil,performed] using congrArg (A ++ ·) endEq
  have size : (performed s (A++B)).length+1 = m+3 := by
    rw [first]
    simp [A,B,u,copies]
  refine ⟨[u],?_⟩
  rw [laterDebt _ no,List.flatMap_cons,List.flatMap_nil,List.append_nil,script,← size]
  change owed s _ ((A++B)++[(c,f)]) = _
  rw [skipDone,List.foldl_append,owed,if_pos repeatNow,if_pos rfl]

/-- Do not interrupt a requested repeat. No further scheduled call is
started once the passing vote has reached the controller. Sending a
mark, voting and stopping the schedule are distinct permissions. -/
def releaseAt (r : Round) (R : List Round) (t : Nat) :=
  if debt r R t then t+1 else t

theorem firstFree (r : Round) (R : List Round) (t : Nat) :
    t ≤ releaseAt r R t ∧ releaseAt r R t ≤ t+1 ∧
    debt r R (releaseAt r R t) = false ∧
    ∀ u, t ≤ u → debt r R u = false → releaseAt r R t ≤ u := by
  unfold releaseAt
  split
  next p =>
    refine ⟨by omega,le_rfl,nextClear _ _ _ p,?_⟩
    intro u later clear
    by_contra h
    have e : t = u := by omega
    rw [e,clear] at p
    cases p
  next h => exact ⟨le_rfl,by omega,Bool.eq_false_iff.mpr h,fun _ le _ => le⟩

/-- When the stop command arrives, start no further scheduled contact.
Any repeat already requested is executed. No precomputed list of future
physical contacts is used by this recursion. -/
def dispatch (s : Net) (μ : Shared.Field M) : Nat → Script M → State M × Shared.Field M
  | 0,_ => (s.scene.stock,μ)
  | _+1,[] => (s.scene.stock,μ)
  | t+1,p::L =>
    let u := act s p
    let ν := recordedAt s μ [p]
    dispatch u ν (if answer s p then t-1 else t) L

theorem stopped (s : Net) (μ : Shared.Field M) (t : Nat) (L : Script M) :
    let endTime := if owed s t L then t+1 else t
    let A := (performed s L).take endTime
    dispatch s μ t L = (run s.scene.stock A,Shared.written s.scene.stock μ A) := by
  induction L generalizing s μ t with
  | nil => cases t <;> simp [performed,dispatch,run,Shared.written]
  | cons p L ih =>
    cases t with
    | zero => rfl
    | succ t =>
      obtain ⟨x,y⟩ := p
      cases h : answer s (x,y)
      · have state : recordedAt s μ [(x,y)] = Shared.tick s.scene.stock μ x y := by
          simp [recordedAt,performed,h,Shared.written]
        have stock : (act s (x,y)).scene.stock = step s.scene.stock x y := by rw [act,if_neg (by simp [h])];rfl
        simp only [dispatch,owed,h,performed,Bool.false_eq_true,if_false,List.cons_append,
          List.nil_append]
        rw [ih,state]
        split <;> simp_all only [List.take_succ_cons,run,Shared.written]
      have state : recordedAt s μ [(x,y)] =
          Shared.tick (step s.scene.stock x y) (Shared.tick s.scene.stock μ x y) x y := by
        simp [recordedAt,performed,h,Shared.written]
      have stock : (act s (x,y)).scene.stock = step (step s.scene.stock x y) x y := by
        rw [act,if_pos h];rfl
      cases t with
      | zero =>
        simp [dispatch,owed,h,performed,run,Shared.written,state,stock]
      | succ t =>
        simp only [dispatch,owed,h,performed,if_true,List.cons_append,List.nil_append,
          Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
        rw [ih,state]
        split <;> simp_all only [List.take_succ_cons,run,Shared.written]

def resume (r : Round) (R : List Round) (t : Nat) (E : List Shared.Event) :=
  let out := dispatch origin (fun _ => Shared.fresh) t (Shared.prior ++ (r::R).flatMap script)
  Shared.handlesAll out.1 out.2 E

theorem reachesCut (r : Round) (R : List Round) (t : Nat) (E : List Shared.Event) :
    resume r R t E ↔ atBeat r R (releaseAt r R t) E := by
  unfold resume
  rw [stopped]
  rfl
def withoutDropping (r : Round) (R : List Round) (i : Voter) (C : Team Nat)
    (k delay back due : Nat) :=
  ∀ b, ∃ j, firstPassage r R i C k delay b j ∧
    let u := releaseAt r R (k+j+back)
    u ≤ due ∧ debt r R u = false ∧ ∀ E, resume r R (k+j+back) E

/-- Keep the actual suffix until the rule can change. A successful
earlier order leaves at least one beat while the other order may run
right to the deadline. -/
theorem givenOrder (r : Round) (R : List Round) (i : Voter) (C : Team Nat)
    (k delay back due : Nat) :
    withoutDropping r R i C k delay back due ↔
      byDeadline r R i C k delay due ∧ releaseAt r R (k+3+back) ≤ due := by
  constructor
  · intro ok
    refine ⟨?_,?_⟩
    · intro b
      obtain ⟨j,first,le,_⟩ := ok b
      have bound := (firstFree r R (k+j+back)).1.trans le
      exact ⟨j,by omega,first.1⟩
    obtain ⟨j,first,le,_⟩ := ok false
    have e : j = 3 := actualSlot first
    rwa [e] at le
  rintro ⟨hit,last⟩ b
  obtain ⟨j,le,first,_⟩ := (firstWorks ..).mpr hit b
  have eq := actualSlot first
  obtain ⟨later,soon,clear,_⟩ := firstFree r R (k+j+back)
  refine ⟨j,first,?_,clear,fun E => (reachesCut ..).mpr (atPassage first.1 (by omega) E)⟩
  cases b
  · have atThree : j = 3 := eq
    rwa [atThree]
  have atTwo : j = 2 := eq
  have room := (firstFree r R (k+3+back)).1.trans last
  omega

/-- Fix the opening and the first round. Vary the entire remaining
schedule. The extra beat is necessary exactly when the opening time plus
the return delay reaches the first mark, assuming the vote can pass. -/
theorem allContinuations (r : Round) (i : Voter) (C : Team Nat) (k delay back due : Nat) :
    (∀ R, withoutDropping r R i C k delay back due) ↔
      Change.second ∉ r.1 ∧ C 1 ∧ C 3 ∧ Receipt.finish r + delay ≤ k + i.lastSlot ∧
        k+3+back + (if Receipt.finish r ≤ k+back then 1 else 0) ≤ due := by
  have vote (R : List Round) := (Receipt.inTime r R i C k delay due).trans
    (and_congr_left' (c := C 1 ∧ C 3 ∧ k + 3 ≤ due ∧
      Receipt.finish r + delay ≤ k + i.lastSlot) (originalOrder r R).2.2)
  constructor
  · intro all
    obtain ⟨no,one,three,_,time⟩ := (vote []).mp (((givenOrder ..).mp (all [])).1)
    refine ⟨no,one,three,time,?_⟩
    split
    next late =>
      obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le late
      obtain ⟨R,pending⟩ := canOwe r no m
      have le := ((givenOrder ..).mp (all R)).2
      have atThree : debt r R (k+3+back) = true := by
        rw [show k+3+back = Receipt.finish r + (m+3) by omega,pending]
      rwa [releaseAt,if_pos atThree] at le
    have limit := ((givenOrder ..).mp (all [])).2
    exact (firstFree r [] (k+3+back)).1.trans limit
  rintro ⟨no,one,three,time,bound⟩ R
  have room : k+3 ≤ due := by omega
  refine (givenOrder ..).mpr ⟨(vote R).mpr ⟨no,one,three,room,time⟩,?_⟩
  by_cases late : Receipt.finish r ≤ k+back
  · rw [if_pos late] at bound
    exact (firstFree r R (k+3+back)).2.1.trans bound
  have small : 1 ≤ i.lastSlot ∧ i.lastSlot ≤ 2 := by cases i <;> decide
  have clear := twoFree r no R (k+3+back) (by omega) (by omega)
  rw [releaseAt,clear,if_neg (by decide)]
  omega

/-- The request already carries its annotation one beat before the
repeat completes. This is an observation at the requesting site. It
does not authorize a vote and need not have reached the voter. -/
def requested (s : Net) (μ : Shared.Field M) : Nat → Script M → Bool
  | 0,_ => false
  | _+1,[] => false
  | t+1,p::L =>
    if answer s p then
      offer true (μ p.1).sent (μ p.2) ||
        requested (act s p) (recordedAt s μ [p]) (t-1) L
    else requested (act s p) (recordedAt s μ [p]) t L

private theorem oneEarlier (s : Net) (μ : Shared.Field M) (t : Nat) (L : Script M) :
    requested s μ t L = Receipt.emitted s μ (t+1) L := by
  have none (z : Net) (ν : Shared.Field M) (A : Script M) : Receipt.emitted z ν 1 A = false := by
    cases A with
    | nil => rfl
    | cons p ps =>
      cases h : answer z p <;> simp [Receipt.emitted,h,offer]
  induction L generalizing s μ t with
  | nil => cases t <;> rfl
  | cons p ps ih =>
    cases t with
    | zero => exact (none ..).symm
    | succ t =>
      rw [requested,Receipt.emitted]
      cases h : answer s p
      · simp [offer,ih]
      cases t
      · simp [requested,Receipt.emitted]
      simp [ih]

def fromStart (r : Round) (R : List Round) := Shared.prior ++ (r::R).flatMap script

theorem requestTime (r : Round) (R : List Round) (t : Nat) :
    requested origin (fun _ => Shared.fresh) t (fromStart r R) = true ↔
      Change.second ∉ r.1 ∧ Receipt.finish r ≤ t+1 := by
  rw [oneEarlier]
  simpa only [Receipt.heard,Nat.sub_zero,Nat.add_zero] using Receipt.heardAt r R 0 (t+1)

/-- In the original pair of arrangements the number of extra beats
past arrival is one or two. Keeping an immediate repeat can add one
more when both delays together reach the last waiting slot. -/
theorem earliest (r : Round) (i : Voter) (C : Team Nat) (delay back due : Nat) :
    (∃ k, ∀ R, withoutDropping r R i C k delay back due) ↔
      Change.second ∉ r.1 ∧ C 1 ∧ C 3 ∧
      Receipt.finish r + delay + back + (3-i.lastSlot) +
        (if i.lastSlot ≤ delay + back then 1 else 0) ≤ due := by
  have small : 1 ≤ i.lastSlot ∧ i.lastSlot ≤ 2 := by cases i <;> decide
  have large : 21 ≤ Receipt.finish r := by unfold Receipt.finish;omega
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨no,one,three,time,limit⟩ := (allContinuations ..).mp h
    refine ⟨no,one,three,?_⟩
    split_ifs at * <;> omega
  rintro ⟨no,one,three,limit⟩
  refine ⟨Receipt.finish r + delay - i.lastSlot,(allContinuations ..).mpr ⟨no,one,three,?_⟩⟩
  split_ifs at * <;> omega

/-- Along these histories *all* repeat requests come from f. Thus the
controller needs notice only of f's own requests and their completion.
In particular it need not ask whether other sites are still waiting. -/
def onlyHere (s : Net) : Script M → Prop
  | [] => True
  | p::L => (answer s p = true → p.2 = f) ∧ onlyHere (act s p) L

private theorem quietStart (s : Net) (A B : Script M) (h : quiet s A = true)
    (later : onlyHere (A.foldl act s) B) : onlyHere s (A++B) := by
  induction A generalizing s with
  | nil => exact later
  | cons p A ih =>
    simp only [quiet,Bool.and_eq_true,Bool.not_eq_true'] at h
    refine ⟨by simp [h.1],?_⟩
    rw [List.foldl_cons,act,h.1,if_neg (by decide)] at later
    rw [act,h.1,if_neg (by decide)]
    exact ih _ h.2 later

theorem oneReceiver (r : Round) (R : List Round) : onlyHere origin (fromStart r R) := by
  obtain ⟨off,ok,_⟩ := originalOrder r R
  apply quietStart _ _ _ off
  suffices all : ∀ (s : Net) (L : List Round), works s L → onlyHere s (L.flatMap script) from
    all _ _ ok
  intro s L
  induction L generalizing s with
  | nil => exact fun _ => trivial
  | cons u L ih =>
    intro valid
    obtain ⟨_,silent,_,prep,_,_,_,_,_,_,next⟩ := valid
    rw [List.flatMap_cons,script,List.append_assoc,List.append_assoc]
    apply quietStart _ _ _ silent
    apply quietStart _ _ _ prep
    refine ⟨fun _ => rfl,?_⟩
    simp only [script,List.foldl_append,List.foldl_cons,List.foldl_nil] at next
    exact ih _ next

/-- The parity at the receiving site after the contacts actually carried
out. Count physical receptions, not scheduled lines. -/
def oddHere (t : Nat) (L : Script M) :=
  (read (((performed origin L).take t).foldl write origin) f).parity

private theorem untouchedByChanges (s : Net) (L : List Change) :
    read ((L.map Change.call).foldl write s) f = read s f := by
  induction L generalizing s with
  | nil => rfl
  | cons j L ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    cases j <;> rw [Change.call,remote _ f (by decide) (by decide) (by decide)]

private theorem pairParity (s : Net) (n : Nat) (live : Live s.scene.stock (copies n)) :
    (read ((copies n).foldl write s) f).parity = (read s f).parity ∧
    (read (((copies n).take (1+2*n)).foldl write s) f).parity = !(read s f).parity := by
  induction n generalizing s with
  | zero =>
    have on : enabled s.scene.stock a f := live.1
    change (read (double s a) f).parity = _ ∧ (read (write s (a,f)) f).parity = _
    rw [twiceRight on,atRight on]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have on : enabled s.scene.stock a f := live.1
    have rest := ih (double s a) live.2.2
    rw [twiceRight on] at rest
    rw [show 1+2*(n+1) = (1+2*n)+1+1 by omega]
    exact rest

theorem beforeRequest (r : Round) (R : List Round) :
    oddHere (Receipt.finish r - 2) (fromStart r R) = false ∧
    oddHere (Receipt.finish r - 3) (fromStart r R) = true := by
  obtain ⟨off,ok,_⟩ := originalOrder r R
  obtain ⟨_,silent,live,prep,_⟩ := ok
  let A := Shared.prior ++ r.1.map Change.call
  let s := A.foldl write origin
  have ready : Live s.scene.stock (copies r.2) := by
    unfold s A
    rw [List.foldl_append,← withoutReply off,← withoutReply silent]
    exact live
  have halves := pairParity s r.2 ready
  have initialBit : (read s f).parity = false := by
    unfold s A
    rw [List.foldl_append,untouchedByChanges]
    decide
  rw [initialBit] at halves
  have tape : ∃ K, performed origin (fromStart r R) = A ++ (copies r.2 ++ K) := by
    unfold fromStart
    simp only [List.flatMap_cons,script,List.append_assoc]
    rw [passQuiet _ _ _ off,passQuiet _ _ _ silent,passQuiet _ _ _ prep]
    simp only [A,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨K,tape⟩ := tape
  have length : (copies r.2).length = 2+2*r.2 := by
    suffices h : ∀ n, (copies n).length = 2+2*n from h _
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [copies,List.length_cons,ih];omega
  have total : Receipt.finish r = A.length + (copies r.2).length + 2 := by
    simp only [Receipt.finish,A,List.length_append,List.length_map,
      show Shared.prior.length = 17 by decide,length]
    omega
  have take (m : Nat) (b : m ≤ (copies r.2).length) :
      oddHere (A.length + m) (fromStart r R) = (read (((copies r.2).take m).foldl write s) f).parity := by
    rw [oddHere,tape,List.take_append,List.take_of_length_le (by omega : A.length ≤ A.length+m),
      Nat.add_sub_cancel_left,List.take_append_of_le_length b,List.foldl_append]
  rw [total,Nat.add_sub_cancel,take _ le_rfl,List.take_length,
    show A.length + (copies r.2).length + 2 - 3 = A.length+(1+2*r.2) by omega,
    take _ (by omega)]
  exact halves

/-- Looking beyond the current beat cannot change the actual old
prefix, the outstanding request, or whether a marked request occurred.
Each immediate repeat consumes time without advancing the schedule. -/
private theorem cutTape (s : Net) (μ : Shared.Field M) (L : Script M) (t n : Nat) (le : t ≤ n) :
    (performed s (L.take n)).take t = (performed s L).take t ∧
    owed s t (L.take n) = owed s t L ∧
    requested s μ t (L.take n) = requested s μ t L := by
  induction L generalizing s μ t n with
  | nil => simp only [List.take_nil,and_self]
  | cons p L ih =>
    cases t with
    | zero => simp [requested,owed]
    | succ t =>
      cases n with
      | zero => omega
      | succ n =>
        let z := act s p
        let ν := recordedAt s μ [p]
        rw [List.take_succ_cons]
        cases h : answer s p
        · obtain ⟨A,B,C⟩ := ih z ν t n (by omega)
          simp only [performed,owed,requested,h,Bool.false_eq_true,if_false,List.cons_append,
            List.nil_append,List.take_succ_cons]
          exact ⟨congrArg (p :: ·) A,B,C⟩
        cases t with
        | zero =>
          simp only [performed,owed,requested,h,if_true,List.cons_append,
            List.take_succ_cons,List.take_zero,Nat.zero_sub, and_self]
        | succ t =>
          obtain ⟨A,B,C⟩ := ih z ν t n (by omega)
          simp only [performed,owed,requested,h,if_true,List.cons_append,List.nil_append,
            List.take_succ_cons,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
          rw [A,B,C]
          exact ⟨rfl,rfl,rfl⟩

theorem onlyPast (s : Net) (μ : Shared.Field M) (L : Script M) (t : Nat) :
    (performed s (L.take t)).take t = (performed s L).take t ∧
    owed s t (L.take t) = owed s t L ∧
    requested s μ t (L.take t) = requested s μ t L :=
  cutTape s μ L _ _ le_rfl

/-- Decide between two neighboring opening beats at the earlier one.
This requires opening authority at f, a known deadline and delays.
The waiting voter still cannot use an uncompleted request. -/
def chooseTime (i : Voter) (delay back due : Nat) (asked odd : Bool) :=
  let t := due-back-4
  if i.lastSlot ≤ delay+back then t
  else if asked then t
  else if back = 1 ∧ odd = false then t else t+1

def opening (i : Voter) (delay back due : Nat) (L : Script M) :=
  let t := due-back-4
  let past := L.take t
  chooseTime i delay back due
    (requested origin (fun _ => Shared.fresh) t past) (oddHere t past)

private theorem decideEarly (r : Round) (R : List Round) (i : Voter)
    (delay back due : Nat) (no : Change.second ∉ r.1)
    (room : Receipt.finish r + delay + back + (3-i.lastSlot) +
        (if i.lastSlot ≤ delay + back then 1 else 0) ≤ due) :
    let t := due-back-4
    let k := opening i delay back due (fromStart r R)
    k = if Receipt.finish r ≤ due-3 then t else t+1 := by
  have small : 1 ≤ i.lastSlot ∧ i.lastSlot ≤ 2 := by cases i <;> decide
  have large : 21 ≤ Receipt.finish r := by unfold Receipt.finish;omega
  let t := due-back-4
  have kept := onlyPast origin (fun _ => Shared.fresh) (fromStart r R) t
  have same : oddHere t ((fromStart r R).take t) = oddHere t (fromStart r R) := by
    rw [oddHere,kept.1];rfl
  dsimp only [opening,chooseTime]
  rw [kept.2.2,same]
  rw [if_congr ((requestTime r R t).trans (and_iff_right no)) rfl rfl]
  by_cases long : i.lastSlot ≤ delay+back
  · rw [if_pos long] at room ⊢
    rw [if_pos (show Receipt.finish r ≤ due-3 by omega)]
  rw [if_neg long] at room ⊢
  by_cases sent : Receipt.finish r ≤ t+1
  · rw [if_pos sent,if_pos (show Receipt.finish r ≤ due-3 by omega)]
  rw [if_neg sent]
  by_cases instant : back = 0
  · rw [if_neg (show ¬(back = 1 ∧ _) from fun h => by omega),
      if_neg (show ¬ Receipt.finish r ≤ due-3 by omega)]
  have one : back = 1 := by omega
  have either : t = Receipt.finish r - 2 ∨ t = Receipt.finish r - 3 := by omega
  have bit := beforeRequest r R
  rcases either with even|odd
  · have h : oddHere t (fromStart r R) = false := even.symm ▸ bit.1
    rw [if_pos (And.intro one h),if_pos (show Receipt.finish r ≤ due-3 by omega)]
  have h : oddHere t (fromStart r R) = true := odd.symm ▸ bit.2
  rw [if_neg (show ¬(back = 1 ∧ oddHere t (fromStart r R) = false) from
    fun bad => Bool.noConfusion (h.symm.trans bad.2)),if_neg (show ¬ Receipt.finish r ≤ due-3 by omega)]

/-- One rule, with no access to the future: every feasible guarantee
against all continuations can be achieved this way. The observation on
any one continuation is sufficient for the opening on every other. -/
theorem whenToOpen (r : Round) (readHere : List Round) (i : Voter) (C : Team Nat)
    (delay back due : Nat) :
    (∃ k, ∀ R, withoutDropping r R i C k delay back due) ↔
      ∀ R, withoutDropping r R i C (opening i delay back due (fromStart r readHere))
        delay back due := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  intro possible
  obtain ⟨no,one,three,room⟩ := (earliest ..).mp possible
  have small : 1 ≤ i.lastSlot ∧ i.lastSlot ≤ 2 := by cases i <;> decide
  have large : 21 ≤ Receipt.finish r := by unfold Receipt.finish;omega
  refine (allContinuations ..).mpr ⟨no,one,three,?_⟩
  rw [decideEarly r readHere i delay back due no room]
  split_ifs at * <;> omega

/-- The opening obstruction at a fixed deadline. One outward beat or
one return beat. The opening must be different on two actual histories. -/
private theorem narrow (back : Nat) (h : back ≤ 1) (k : Nat) :
    let same := fun r => ∀ R, withoutDropping r R .one JointPoll.all k (1-back) back 24
    (same ([],0) ↔ k = 20-back) ∧ (same ([Change.first],0) ↔ k = 21-back) := by
  dsimp only
  rw [allContinuations,allContinuations]
  simp [Receipt.finish,Voter.lastSlot,JointPoll.all]
  split_ifs <;> omega

/-- Even the immediate completion mark at f can come too late. With a
return delay of one, even the annotated request arrives too late.
A policy restricted to these observations may keep their entire past. -/
def signal (back : Nat) (r : Round) (t : Nat) :=
  let L := fromStart r []
  if back = 0 then Receipt.emitted origin (fun _ => Shared.fresh) t L
  else requested origin (fun _ => Shared.fresh) t L

theorem tooLateToOpen (back : Nat) (h : back ≤ 1) :
    ¬ ∃ rule : Round → Nat,
      (∀ r s t, (∀ q ≤ t, signal back r q = signal back s q) → (rule r ≤ t ↔ rule s ≤ t)) ∧
      ∀ r, (∃ k, ∀ R, withoutDropping r R .one JointPoll.all k (1-back) back 24) →
        ∀ R, withoutDropping r R .one JointPoll.all (rule r) (1-back) back 24 := by
  rintro ⟨rule,causal,works⟩
  let r : Round := ([],0)
  let s : Round := ([Change.first],0)
  have early : rule r = 20-back :=
    (narrow back h _).1.mp (works r ⟨_,(narrow back h _).1.mpr rfl⟩)
  have late : rule s = 21-back :=
    (narrow back h _).2.mp (works s ⟨_,(narrow back h _).2.mpr rfl⟩)
  have quiet (x : Round) (t : Nat) (le : t ≤ 20-back) : signal back x t = false := by
    have large : 21 ≤ Receipt.finish x := by unfold Receipt.finish;omega
    unfold signal
    dsimp only
    split
    · change Receipt.heard origin (fun _ => Shared.fresh) 0 t _ = false
      rw [← Bool.not_eq_true,fromStart,Receipt.heardAt]
      exact fun h => by omega
    rw [← Bool.not_eq_true,requestTime]
    exact fun h => by omega
  have same := causal r s (20-back) (fun t le => (quiet r t le).trans (quiet s t le).symm)
  omega


/-- Success whenever possible does not amount to predicting success.
Both inputs are identical through beat 19, including the list of
executed contacts. One forces opening then. The other's extra pair
makes the deadline unattainable. -/
theorem openingRisk :
    let r : Round := ([],0)
    let s : Round := ([],1)
    let can := fun x k => ∀ R, withoutDropping x R .one JointPoll.all k 0 1 24
    (∀ R S, (fromStart r R).take 19 = (fromStart s S).take 19 ∧
      (performed origin (fromStart r R)).take 19 = (performed origin (fromStart s S)).take 19) ∧
    (∀ k, can r k ↔ k = 19) ∧ ¬ ∃ k, can s k := by
  dsimp only
  refine ⟨?_,fun k => (narrow 1 le_rfl k).1,?_⟩
  · intro R S
    have same : (fromStart ([],0) R).take 19 = (fromStart ([],1) S).take 19 := by
      simp only [fromStart,List.take_append,show Shared.prior.length = 17 by decide,
        List.flatMap_cons,script,List.map_nil,List.nil_append,copies]
      rfl
    have cut (L : Script M) := (onlyPast origin (fun _ => Shared.fresh) L 19).1
    exact ⟨same,by rw [← cut (fromStart ([],0) R),same,cut]⟩
  rw [earliest]
  simp [Receipt.finish,Voter.lastSlot]
end ContinuationChoice.Encounter.Field.Renew.Together.During
